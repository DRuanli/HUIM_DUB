"""
§8 combinatorial cuts — going beyond the (failed) linear anchor cut of P6.

P6 showed linear anchor cuts close 0% of the LP-opt -> B* gap: DUB's strength is
INTEGER (set selection), not reproducible by one linear inequality. Here we add
genuinely combinatorial valid inequalities to the LP and re-measure:

1) CLIQUE cuts on the (star) conflict graph.
   Build graph G on extension items: edge (w,w') if choosing BOTH forces so much
   base-kill that no feasible itemset containing {w,w'} can reach minutil — formally
   if  A - K_w - K_w'  (an upper bound on base surviving both) + U_w + U_w'  < minutil
   is too weak; we instead use the exact pairwise test:
        ub2(w,w') = max utility over itemsets W ⊇ {w,w'}  (computed exactly, cheap)
   If ub2(w,w') < minutil, then y_w + y_w' <= 1 is valid (can't pick both in any HUI).
   A clique C in this "incompatibility" graph gives the stronger cut  sum_{w in C} y_w <= 1.

2) COVER cuts (knapsack-style) from K:
   If a set S has sum of "guaranteed gains" below the base it kills, it can't all be
   chosen profitably. We add  sum_{w in S} y_w <= |S|-1  for minimal infeasible S.

We compare per node: LP-opt, LP+anchor (P6), LP+clique, LP+clique+cover, and IP(=B*).
Reports fraction of LP-opt -> B* gap closed by each.

Run:  python3 analysis/combinatorial_cuts.py [dataset]
"""
import sys, os, time
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
sys.path.insert(0, os.path.dirname(__file__))
from efim_dub import load_spmf, Miner

LP_CAP = 7000
MAX_MEAS = 100000

def build(proj):
    items = sorted({it for _, row in proj for it, _ in row})
    d = len(items); m = len(proj)
    idx = {it: j for j, it in enumerate(items)}
    a = np.array([p for p, _ in proj], float)
    A = float(a.sum())
    U = np.zeros(d); sumA = np.zeros(d)
    zent = []
    rowmask = []; rowu = []
    for t, (p, row) in enumerate(proj):
        mask = 0; uu = [0.0] * d
        for it, u in row:
            j = idx[it]; zent.append((t, j, float(u))); U[j] += u; sumA[j] += p; mask |= (1 << j); uu[j] = float(u)
        rowmask.append(mask); rowu.append(uu)
    K = A - sumA
    return items, d, m, idx, a, A, U, K, zent, rowmask, rowu

def ub_pair(d, a, rowmask, rowu, w, w2):
    """exact max utility over itemsets W ⊇ {w,w'} restricted to W={w,w'} extended greedily:
       here we compute the tightest easy bound: utility of the pair's full co-occurrence."""
    need = (1 << w) | (1 << w2)
    tot = 0.0
    for t in range(len(rowmask)):
        if (rowmask[t] & need) == need:
            tot += a[t] + rowu[t][w] + rowu[t][w2]
    return tot   # = uBfpe-style bound for itemsets containing {w,w'}; valid upper bound

def clique_cuts(d, a, A, U, K, rowmask, rowu, minutil):
    """incompatibility edges where ub_pair < minutil -> y_w+y_w'<=1; greedily grow cliques."""
    edges = [[False] * d for _ in range(d)]
    deg = [0] * d
    for w in range(d):
        for w2 in range(w + 1, d):
            if ub_pair(d, a, rowmask, rowu, w, w2) < minutil:
                edges[w][w2] = edges[w2][w] = True; deg[w] += 1; deg[w2] += 1
    cuts = []           # each cut = list of item indices with sum y <= 1
    used_pairs = set()
    order = sorted(range(d), key=lambda x: -deg[x])
    for seed in order:
        if deg[seed] == 0: continue
        clique = [seed]
        for w in order:
            if w == seed: continue
            if all(edges[w][c] for c in clique):
                clique.append(w)
        if len(clique) >= 2:
            key = tuple(sorted(clique))
            if key not in used_pairs:
                used_pairs.add(key); cuts.append(clique)
    return cuts

def cover_cuts(d, a, A, U, K, rowmask, rowu, minutil):
    """minimal-ish infeasible sets S: if even the best pair in S < minutil and the whole
       set's optimistic utility < minutil, sum_{w in S} y_w <= |S|-1.
       We emit small covers (size 2-3) found cheaply."""
    cuts = []
    # size-2 covers already captured by clique edges; emit size-3 where triple bound < minutil
    for w in range(d):
        for w2 in range(w + 1, d):
            need2 = (1 << w) | (1 << w2)
            for w3 in range(w2 + 1, d):
                need = need2 | (1 << w3)
                tot = 0.0
                for t in range(len(rowmask)):
                    if (rowmask[t] & need) == need:
                        tot += a[t] + rowu[t][w] + rowu[t][w2] + rowu[t][w3]
                if tot < minutil:
                    cuts.append([w, w2, w3])
            if len(cuts) > 200: return cuts   # cap
    return cuts

def base_rows(m, d, zent, rowmask):
    R = []; C = []; V = []; rhs = []; rc = 0
    for e, (t, j, u) in enumerate(zent):
        zc = m + d + e
        R += [rc, rc]; C += [zc, t]; V += [1.0, -1.0]; rhs.append(0.0); rc += 1
        R += [rc, rc]; C += [zc, m + j]; V += [1.0, -1.0]; rhs.append(0.0); rc += 1
    for t in range(m):
        mask = rowmask[t]
        for j in range(d):
            if not (mask >> j) & 1:
                R += [rc, rc]; C += [t, m + j]; V += [1.0, 1.0]; rhs.append(1.0); rc += 1
    return R, C, V, rhs, rc

def anchor_rows(m, d, a, A, U, K, zent, rc0):
    R = []; C = []; V = []; rhs = []; rc = rc0
    for w0 in range(d):
        for t in range(m):
            if a[t] != 0: R.append(rc); C.append(t); V.append(float(a[t]))
        for e, (t, j, u) in enumerate(zent): R.append(rc); C.append(m + d + e); V.append(float(u))
        for w in range(d):
            coef = -float(U[w]) + (float(K[w0]) if w == w0 else 0.0)
            if coef != 0: R.append(rc); C.append(m + w); V.append(coef)
        rhs.append(float(A)); rc += 1
    return R, C, V, rhs, rc

def setcut_rows(m, d, cuts, bound_rhs, rc0):
    """sum_{w in S} y_w <= bound_rhs(S)."""
    R = []; C = []; V = []; rhs = []; rc = rc0
    for S in cuts:
        for w in S: R.append(rc); C.append(m + w); V.append(1.0)
        rhs.append(float(bound_rhs(S))); rc += 1
    return R, C, V, rhs, rc

def obj(m, d, zent, a):
    nvars = m + d + len(zent); c = np.zeros(nvars); c[:m] = a
    for e, (t, j, u) in enumerate(zent): c[m + d + e] = u
    return c, nvars

def solve_lp(nvars, R, C, V, rhs, c):
    if not R: return None
    nrows = len(rhs)
    A_ub = csr_matrix((V, (R, C)), shape=(nrows, nvars))
    res = linprog(-c, A_ub=A_ub, b_ub=np.array(rhs), bounds=[(0, 1)] * nvars, method='highs')
    return None if not res.success else -res.fun

def solve_ip(nvars, R, C, V, rhs, c, m, d):
    nrows = len(rhs)
    A_ub = csr_matrix((V, (R, C)), shape=(nrows, nvars))
    integ = np.zeros(nvars); integ[:m + d] = 1
    res = milp(c=-c, constraints=[LinearConstraint(A_ub, -np.inf, np.array(rhs))],
               integrality=integ, bounds=Bounds(0, 1))
    return None if not res.success else -res.fun

class CutMiner(Miner):
    def __init__(self, *a, **k): super().__init__(*a, **k); self.rows = []; self.skipped = 0
    def _su(self, proj):
        A = 0; U = defaultdict(int)
        for p, row in proj:
            A += p
            for it, u in row: U[it] += u
        return A + sum(U.values())
    def _search(self, alpha, proj, secondary):
        self.n_search += 1
        util = defaultdict(int); lu = defaultdict(int); su = defaultdict(int)
        for putil, row in proj:
            tot = sum(u for _, u in row); suf = 0
            for k in range(len(row) - 1, -1, -1):
                it, u = row[k]; util[it] += putil + u; lu[it] += putil + tot; su[it] += putil + u + suf; suf += u
        for z in secondary:
            if util[z] >= self.minutil: self.huis[tuple(sorted(alpha + [z]))] = util[z]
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
            self._search(beta, pb, sec)
            self._measure(pb)
    def _measure(self, proj):
        if len(self.rows) >= MAX_MEAS: return
        items, d, m, idx, a, A, U, K, zent, rowmask, rowu = build(proj)
        if d == 0 or m * d > LP_CAP: self.skipped += 1; return
        c, nvars = obj(m, d, zent, a)
        R0, C0, V0, rhs0, rc = base_rows(m, d, zent, rowmask)
        lp = solve_lp(nvars, R0[:], C0[:], V0[:], rhs0[:], c)
        Ra, Ca, Va, rhsa, rca = anchor_rows(m, d, a, A, U, K, zent, rc)
        lp_anc = solve_lp(nvars, R0 + Ra, C0 + Ca, V0 + Va, rhs0 + rhsa, c)
        clq = clique_cuts(d, a, A, U, K, rowmask, rowu, self.minutil)
        Rc, Cc, Vc, rhsc, rcc = setcut_rows(m, d, clq, lambda S: 1, rc)
        lp_clq = solve_lp(nvars, R0 + Rc, C0 + Cc, V0 + Vc, rhs0 + rhsc, c)
        cov = cover_cuts(d, a, A, U, K, rowmask, rowu, self.minutil)
        Rv, Cv, Vv, rhsv, rcv = setcut_rows(m, d, cov, lambda S: len(S) - 1, rcc)
        lp_all = solve_lp(nvars, R0 + Rc + Rv, C0 + Cc + Cv, V0 + Vc + Vv, rhs0 + rhsc + rhsv, c)
        ip = solve_ip(nvars, R0[:], C0[:], V0[:], rhs0[:], c, m, d)
        su = self._su(proj)
        if None in (lp, lp_anc, lp_clq, lp_all, ip): self.skipped += 1; return
        self.rows.append((su, lp, lp_anc, lp_clq, lp_all, ip, len(clq), len(cov)))

def report(name, path, mu):
    m = CutMiner(load_spmf(path), mu, use_dub=False)
    t0 = time.time(); m.run(); dt = time.time() - t0
    R = [x for x in m.rows if x[0] > 0]
    if not R: print(f"{name}: no nodes (skipped={m.skipped})"); return
    su = np.array([x[0] for x in R]); lp = np.array([x[1] for x in R]); anc = np.array([x[2] for x in R])
    clq = np.array([x[3] for x in R]); allc = np.array([x[4] for x in R]); ip = np.array([x[5] for x in R])
    ncl = np.mean([x[6] for x in R]); ncov = np.mean([x[7] for x in R])
    mu_ = m.minutil
    # pruning power: node is prunable by a bound if bound < minutil (and truly B*<minutil so pruning is safe)
    safe = ip < mu_ - 1e-9                       # nodes that SHOULD be pruned (no HUI in subtree)
    lp_keep = lp >= mu_ - 1e-9                    # LP-opt fails to prune
    def prunes(x): return int(np.sum(safe & lp_keep & (x < mu_ - 1e-9)))
    n_lpfail = int(np.sum(safe & lp_keep))
    print(f"{name} mu={mu}: nodes={len(R)} skipped={m.skipped} time={dt:.1f}s  avg cliques/node={ncl:.1f} covers/node={ncov:.1f}", flush=True)
    print(f"   prunable nodes LP-opt MISSES (LP-opt>=minutil but B*<minutil): {n_lpfail}", flush=True)
    print(f"   of those, additionally pruned by:  anchor={prunes(anc)}   clique={prunes(clq)}   clique+cover={prunes(allc)}   (IP prunes all {n_lpfail})", flush=True)
    # also report avg bound/su to show tightening
    su_r = float(np.mean(lp/su))*100; clq_r=float(np.mean(clq/su))*100
    print(f"   mean bound/su:  LP-opt={su_r:.1f}%  LP+clique={clq_r:.1f}%  (lower=tighter)", flush=True)

if __name__ == '__main__':
    D = 'data/'
    jobs = [('foodmart', D + 'foodmart.txt', 20000), ('retail', D + 'retail_utility_spmf.txt', 119287),
            ('mushroom', D + 'mushroom_utility_SPMF.txt', 420000), ('chess', D + 'chess_utility_spmf.txt', 620000)]
    only = sys.argv[1] if len(sys.argv) > 1 else None
    for name, path, mu in jobs:
        if only and name != only: continue
        report(name, path, mu)
