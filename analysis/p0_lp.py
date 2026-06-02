"""
P0 — measure the in-class optimum LP-opt per node, against su, DUB1, DUB2, and the
true sub-tree optimum B*. Quantifies:
  - how loose su is vs LP-opt (the tightest in-class bound)
  - how much of (su - LP-opt) DUB1/DUB2 close
  - the integrality gap LP-opt - B* (what cutting planes, not class C, could still close)
"""
import sys, time
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
import sys, os; sys.path.insert(0, os.path.dirname(__file__))
from efim_dub import load_spmf, Miner

LP_CAP = 30000   # skip LP on nodes whose (m*d) exceeds this (kept tractable)

def lp_opt(proj):
    """Exact LP relaxation of the faithful IP (Stage A) over a node's projected DB.
       proj: list of (putil=a_T, [(item,util)...]). Returns (lpval or None if skipped)."""
    # collect items
    items = sorted({it for _, row in proj for it, _ in row})
    d = len(items)
    m = len(proj)
    if d == 0:
        return sum(p for p, _ in proj)
    if m * d > LP_CAP:
        return None
    idx = {it: j for j, it in enumerate(items)}
    a = np.array([p for p, _ in proj], dtype=float)
    # variables: s (m), y (d), zeta entries (E)
    zentries = []  # (t, witem)
    for t, (_, row) in enumerate(proj):
        for it, u in row:
            zentries.append((t, idx[it], u))
    E = len(zentries)
    nvars = m + d + E
    # objective (maximize): a_T s_T + Σ c ζ  ;  linprog minimizes -> negate
    c = np.zeros(nvars)
    c[:m] = -a
    for e, (t, j, u) in enumerate(zentries):
        c[m + d + e] = -u
    rows = []
    cols = []
    vals = []
    rhs = []
    rcount = 0
    # zeta <= s_T ; zeta <= y_w
    for e, (t, j, u) in enumerate(zentries):
        zc = m + d + e
        rows += [rcount, rcount]; cols += [zc, t]; vals += [1.0, -1.0]; rhs.append(0.0); rcount += 1
        rows += [rcount, rcount]; cols += [zc, m + j]; vals += [1.0, -1.0]; rhs.append(0.0); rcount += 1
    # (star): s_T + y_w <= 1 for w not in T
    present_per_t = []
    for t, (_, row) in enumerate(proj):
        present_per_t.append({idx[it] for it, _ in row})
    for t in range(m):
        pres = present_per_t[t]
        for j in range(d):
            if j not in pres:
                rows += [rcount, rcount]; cols += [t, m + j]; vals += [1.0, 1.0]; rhs.append(1.0); rcount += 1
    A_ub = lil_matrix((rcount, nvars))
    for r, cc, v in zip(rows, cols, vals):
        A_ub[r, cc] = v
    res = linprog(c, A_ub=A_ub.tocsr(), b_ub=np.array(rhs), bounds=[(0, 1)] * nvars, method='highs')
    if not res.success:
        return None
    return -res.fun

class P0Miner(Miner):
    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.rows = []   # per node: (su, dub1, dub2, lpopt, bstar)
        self.skipped = 0
    def _bounds(self, projbeta):
        A = 0; U = defaultdict(int); sumA = defaultdict(int)
        CU = defaultdict(lambda: defaultdict(int))
        for putil, row in projbeta:
            A += putil
            uu = {it: u for it, u in row}; its = list(uu)
            for it in its: U[it] += uu[it]; sumA[it] += putil
            for w0 in its:
                for w in its: CU[w0][w] += uu[w]
        items = list(U.keys())
        if not items: return A, A, A
        K = {w: A - sumA[w] for w in items}
        su = A + sum(U.values())
        order = sorted(items, key=lambda w: K[w]); best = 0; pref = 0
        for w in order: pref += U[w]; best = max(best, pref - K[w])
        dub1 = A + max(0, best)
        best2 = 0
        for w0 in items:
            g = sum(CU[w0][w] for w in items if K[w] <= K[w0]); best2 = max(best2, g - K[w0])
        dub2 = A + max(0, best2)
        return su, dub1, dub2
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
        primary = [z for z in secondary if su[z] >= self.minutil]
        for z in primary:
            beta = alpha + [z]; r_z = self.rank[z]
            sec_beta = [w for w in secondary if self.rank[w] > r_z and lu[w] >= self.minutil]
            ssb = set(sec_beta); projbeta = []
            for putil, row in proj:
                uz = None; nr = []
                for it, u in row:
                    if it == z: uz = u
                    elif it in ssb: nr.append((it, u))
                if uz is not None: projbeta.append((putil + uz, nr))
            if not projbeta: continue
            projbeta = self._merge(projbeta); self.n_proj += 1
            su_z, dub1, dub2 = self._bounds(projbeta)
            lp = lp_opt(projbeta)
            child = self._search(beta, projbeta, sec_beta)
            submax = max(submax, child)
            if lp is None: self.skipped += 1
            else: self.rows.append((su_z, dub1, dub2, lp, child))
        return submax

def report(name, path, mu):
    txs = load_spmf(path)
    m = P0Miner(txs, mu, use_dub=False); t0 = time.time(); m.run(); dt = time.time() - t0
    R = [r for r in m.rows if r[0] > 0]
    n = len(R)
    if n == 0:
        print(f"{name} mu={mu}: no measurable nodes"); return
    su = np.array([r[0] for r in R], float); d1 = np.array([r[1] for r in R], float)
    d2 = np.array([r[2] for r in R], float); lp = np.array([r[3] for r in R], float)
    bs = np.array([r[4] for r in R], float)
    # gap of su->LP-opt closed by dub1/dub2 (only where su>lp)
    msk = su > lp + 1e-9
    def closed(x): return float(np.mean((su[msk] - x[msk]) / (su[msk] - lp[msk]))) * 100 if msk.any() else 0.0
    integ = float(np.mean(lp / np.maximum(bs, 1))) * 100   # LP-opt / B*  (>=100; integrality looseness)
    print(f"{name} mu={mu}: nodes_measured={n} skipped(too big)={m.skipped} time={dt:.1f}s", flush=True)
    print(f"   mean ratios to su :  LP-opt/su={np.mean(lp/su)*100:.1f}%  DUB2/su={np.mean(d2/su)*100:.1f}%  DUB1/su={np.mean(d1/su)*100:.1f}%  B*/su={np.mean(bs/su)*100:.1f}%", flush=True)
    print(f"   su->LP-opt gap closed:  DUB1={closed(d1):.1f}%   DUB2={closed(d2):.1f}%   (LP-opt closes 100% by def.)", flush=True)
    print(f"   integrality looseness LP-opt/B* = {integ:.1f}%   (gap LP-opt - B* is what cutting planes, not class C, could close)", flush=True)

if __name__ == '__main__':
    D = 'data/'
    jobs = [('chess', D+'chess_utility_spmf.txt', 620000),
            ('mushroom', D+'mushroom_utility_SPMF.txt', 420000),
            ('foodmart', D+'foodmart.txt', 20000),
            ('retail', D+'retail_utility_spmf.txt', 119287)]
    only = sys.argv[1] if len(sys.argv) > 1 else None
    for name, path, mu in jobs:
        if only and name != only: continue
        report(name, path, mu)
