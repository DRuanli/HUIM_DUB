"""P1 RE-MEASURED against TRUE B* (= val(IP), validated by brute-force), not the
engine's su-pruned submax. Computes per node: su, DUB1, rank-k (k=1,2,4,8), DUB2,
and true B* via exact subtree optimization. Reports the fraction of the su->B* gap
each bound closes, using the CORRECT B*.

Provably-valid rank-k (same as before): max over ALL anchors; survival-restricted
co-occurrence gains only for the top-k highest-K anchors, DUB1-style for the rest.
Guarantees B* <= DUB2 <= rank-k <= DUB1 <= su.

True B* per node: solve max over W subset of extension items of
    f(W) = sum_{T: W subset T} ( a_T + sum_{w in W} u(w,T) ).
For small d (<=18) brute-force; otherwise exact IP via scipy.milp; otherwise skip.

Run:  python3 analysis/p1_rankk_trueBstar.py [dataset]
"""
import sys, os, time
from collections import defaultdict
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from efim_dub import load_spmf, Miner
try:
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import csr_matrix
    HAVE_MILP = True
except Exception:
    HAVE_MILP = False

KS = [1, 2, 4, 8]
BF_MAX = 18          # brute-force when d <= this
IP_CAP = 6000        # else IP when m*d <= this

def all_bounds(proj):
    A = 0; U = defaultdict(int); sumA = defaultdict(int)
    for putil, row in proj:
        A += putil
        for it, u in row: U[it] += u; sumA[it] += putil
    items = list(U.keys())
    if not items:
        return {'su': A, 'dub1': A, 'dub2': A, **{f'rank{k}': A for k in KS}}, A, items
    K = {w: A - sumA[w] for w in items}
    su = A + sum(U.values())
    Korder = sorted(items, key=lambda w: K[w])
    pref = 0; prefixU = []
    for w in Korder: pref += U[w]; prefixU.append(pref)
    dub1 = A + max(0, max(prefixU[i] - K[Korder[i]] for i in range(len(Korder))))
    top8 = Korder[-8:]
    def corow(w0):
        r = defaultdict(int)
        for putil, row in proj:
            if any(it == w0 for it, _ in row):
                for it, u in row: r[it] += u
        return r
    rows = {w0: corow(w0) for w0 in top8}
    out = {'su': su, 'dub1': dub1}
    posOf = {w: i for i, w in enumerate(Korder)}
    for k in KS:
        topk = set(Korder[-k:]) if k <= len(Korder) else set(Korder)
        best = 0
        for i, w0 in enumerate(Korder):
            if w0 in topk:
                CU = rows[w0]; g = sum(CU[Korder[j]] for j in range(i + 1))
            else:
                g = prefixU[i]
            best = max(best, g - K[w0])
        out[f'rank{k}'] = A + max(0, best)
    allrows = {w0: (rows[w0] if w0 in rows else corow(w0)) for w0 in items}
    best2 = 0
    for i, w0 in enumerate(Korder):
        CU = allrows[w0]; g = sum(CU[Korder[j]] for j in range(i + 1)); best2 = max(best2, g - K[w0])
    out['dub2'] = A + max(0, best2)
    return out, A, items

def true_bstar(proj):
    items = sorted({it for _, row in proj for it, _ in row})
    d = len(items)
    if d == 0:
        return sum(p for p, _ in proj)
    idx = {it: j for j, it in enumerate(items)}
    rows = []
    for p, row in proj:
        mask = 0; uu = [0] * d
        for it, u in row: j = idx[it]; mask |= (1 << j); uu[j] = u
        rows.append((float(p), mask, uu))
    if d <= BF_MAX:
        best = 0.0
        for W in range(1 << d):
            tot = 0.0
            for p, mask, uu in rows:
                if (mask & W) == W:
                    s = p; m2 = W; j = 0
                    while m2:
                        if m2 & 1: s += uu[j]
                        m2 >>= 1; j += 1
                    tot += s
            if tot > best: best = tot
        return best
    # IP fallback
    if not HAVE_MILP:
        return None
    m = len(proj)
    if m * d > IP_CAP:
        return None
    a = np.array([p for p, _ in proj], float)
    zent = []
    for t, (p, row) in enumerate(proj):
        for it, u in row: zent.append((t, idx[it], float(u)))
    E = len(zent); nvars = m + d + E
    c = np.zeros(nvars); c[:m] = a
    for e, (t, j, u) in enumerate(zent): c[m + d + e] = u
    R = []; C = []; V = []; rhs = []; rc = 0
    for e, (t, j, u) in enumerate(zent):
        zc = m + d + e
        R += [rc, rc]; C += [zc, t]; V += [1.0, -1.0]; rhs.append(0.0); rc += 1
        R += [rc, rc]; C += [zc, m + j]; V += [1.0, -1.0]; rhs.append(0.0); rc += 1
    present = [set(idx[it] for it, _ in row) for _, row in proj]
    for t in range(m):
        for j in range(d):
            if j not in present[t]:
                R += [rc, rc]; C += [t, m + j]; V += [1.0, 1.0]; rhs.append(1.0); rc += 1
    A_ub = csr_matrix((V, (R, C)), shape=(rc, nvars))
    integ = np.zeros(nvars); integ[:m + d] = 1
    res = milp(c=-c, constraints=[LinearConstraint(A_ub, -np.inf, np.array(rhs))],
               integrality=integ, bounds=Bounds(0, 1))
    return None if not res.success else -res.fun

class P1True(Miner):
    def __init__(self, *a, **k): super().__init__(*a, **k); self.rows = []; self.skipped = 0
    def _search(self, alpha, proj, secondary):
        self.n_search += 1
        util = defaultdict(int); lu = defaultdict(int); su = defaultdict(int)
        for putil, row in proj:
            tot = sum(u for _, u in row); suf = 0
            for k in range(len(row) - 1, -1, -1):
                it, u = row[k]; util[it] += putil + u; lu[it] += putil + tot; su[it] += putil + u + suf; suf += u
        submax = 0
        for z in secondary:
            if util[z] >= self.minutil: self.huis[tuple(sorted(alpha + [z]))] = util[z]
            submax = max(submax, util[z])
        for z in [z for z in secondary if su[z] >= self.minutil]:
            beta = alpha + [z]; r_z = self.rank[z]
            sec = [w for w in secondary if self.rank[w] > r_z and lu[w] >= self.minutil]; ss = set(sec); pb = []
            for putil, row in proj:
                uz = None; nr = []
                for it, u in row:
                    if it == z: uz = u
                    elif it in ss: nr.append((it, u))
                if uz is not None: pb.append((putil + uz, nr))
            if not pb: continue
            pb = self._merge(pb); self.n_proj += 1
            child = self._search(beta, pb, sec); submax = max(submax, child)
            b, A, items = all_bounds(pb)
            bs = true_bstar(pb)
            if bs is None: self.skipped += 1; continue
            b['bstar'] = bs; self.rows.append(b)
        return submax

def report(name, path, mu):
    m = P1True(load_spmf(path), mu, use_dub=False)
    t0 = time.time(); m.run(); dt = time.time() - t0
    R = [r for r in m.rows if r['su'] > 0]
    su = np.array([r['su'] for r in R], float); bs = np.array([r['bstar'] for r in R], float)
    # validity: every bound between B* and su
    for key in ['dub1', 'rank1', 'rank2', 'rank4', 'rank8', 'dub2']:
        x = np.array([r[key] for r in R], float)
        assert (x >= bs - 1e-6).all(), f"INVALID {key} < B* on {name}"
        assert (x <= su + 1e-6).all(), f"INVALID {key} > su on {name}"
    msk = su > bs + 1e-9
    def cl(key):
        x = np.array([r[key] for r in R], float)
        return float(np.mean((su[msk] - x[msk]) / (su[msk] - bs[msk]))) * 100 if msk.any() else 0.0
    print(f"{name} mu={mu}: nodes={len(R)} skipped={m.skipped} time={dt:.1f}s  [B*=true IP/brute-force; validity OK]", flush=True)
    print(f"   B*/su={np.mean(bs/su)*100:.1f}%   gap su->B* closed:  "
          f"DUB1={cl('dub1'):.1f}%  rank1={cl('rank1'):.1f}%  rank2={cl('rank2'):.1f}%  "
          f"rank4={cl('rank4'):.1f}%  rank8={cl('rank8'):.1f}%  DUB2={cl('dub2'):.1f}%", flush=True)

if __name__ == '__main__':
    D = 'data/'
    jobs = [('foodmart', D + 'foodmart.txt', 20000), ('retail', D + 'retail_utility_spmf.txt', 119287),
            ('mushroom', D + 'mushroom_utility_SPMF.txt', 420000), ('chess', D + 'chess_utility_spmf.txt', 620000)]
    only = sys.argv[1] if len(sys.argv) > 1 else None
    for name, path, mu in jobs:
        if only and name != only: continue
        report(name, path, mu)
