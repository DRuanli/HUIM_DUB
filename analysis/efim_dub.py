"""
EFIM baseline + DUB-Miner (EFIM with the DUB_1 subtree gate from Stage B).
Includes a brute-force verifier to PROVE correctness on small data.

SPMF utility format per line:  items : TU : utils
"""
import sys, time, itertools
from collections import defaultdict

# ----------------------------- loading -----------------------------
def load_spmf(path, max_tx=None):
    txs = []
    with open(path, 'r', errors='ignore') as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            parts = line.split(':')
            items = list(map(int, parts[0].split()))
            utils = list(map(int, parts[2].split()))
            d = {}
            for it, u in zip(items, utils):
                d[it] = d.get(it, 0) + u
            txs.append(d)
            if max_tx and len(txs) >= max_tx:
                break
    return txs

# ----------------------------- brute force -----------------------------
def brute_force_hui(txs, minutil):
    """Exact HUIs by enumerating all itemsets over the universe (small data only)."""
    universe = sorted({it for t in txs for it in t})
    res = {}
    for r in range(1, len(universe) + 1):
        for comb in itertools.combinations(universe, r):
            cs = set(comb)
            u = 0
            for t in txs:
                if cs.issubset(t.keys()):
                    u += sum(t[i] for i in comb)
            if u >= minutil:
                res[comb] = u
    return res

# ----------------------------- EFIM / DUB core -----------------------------
class Miner:
    def __init__(self, txs, minutil, use_dub=False):
        self.minutil = minutil
        self.use_dub = use_dub
        self.huis = {}                 # frozenset/tuple -> utility
        self.n_search = 0              # number of Search() entries
        self.n_proj = 0                # number of projected DBs built
        self.dub_pruned = 0            # subtrees cut by the DUB gate (beyond EFIM)
        self.tighten_sum = 0.0         # sum of (1 - DUB/su) over nodes where su>0
        self.tighten_cnt = 0
        self.maxK_pos = 0              # nodes with max_w K_w > 0 (support-coupling slack)

        # order items by TWU ascending
        twu = defaultdict(int)
        for t in txs:
            tu = sum(t.values())
            for it in t:
                twu[it] += tu
        self.twu = twu
        # Secondary(emptyset): items with TWU >= minutil
        self.secondary0 = {it for it in twu if twu[it] >= minutil}
        self.rank = {}
        for r, it in enumerate(sorted(self.secondary0, key=lambda x: (twu[x], x))):
            self.rank[it] = r
        # initial projected DB: keep only secondary0 items, store (putil, [(item,util)...] sorted by rank)
        proj = []
        for t in txs:
            row = [(it, t[it]) for it in t if it in self.secondary0]
            if row:
                row.sort(key=lambda x: self.rank[x[0]])
                proj.append((0, row))
        self.proj0 = self._merge(proj)

    def _merge(self, proj):
        """Merge projected transactions with identical item-sequences: sum putil and utils."""
        buckets = {}
        for putil, row in proj:
            key = tuple(it for it, _ in row)
            if key not in buckets:
                buckets[key] = [putil, list(row)]
            else:
                b = buckets[key]
                b[0] += putil
                for idx in range(len(row)):
                    b[1][idx] = (row[idx][0], b[1][idx][1] + row[idx][1])
        return [(p, r) for p, r in buckets.values()]

    def run(self, alpha=()):
        self._search(list(alpha), self.proj0, sorted(self.secondary0, key=lambda x: self.rank[x]))
        return self.huis

    def _search(self, alpha, proj, secondary):
        """alpha: current itemset (list). proj: list of (putil=u(alpha,T), row=[(item,util) for item in secondary, item>alpha]).
           secondary: extension realm (items, ranked)."""
        self.n_search += 1

        # ---- one scan: utility bins for u(alpha U z), lu, su, and DUB aggregates ----
        # su(alpha,z) bounds subtree of alpha U {z}; equals A_z + sum_{w in R_z} U_w
        # We compute per-z:  util[z]=u(alphaUz); lu[z]; su[z]
        util = defaultdict(int)
        lu = defaultdict(int)
        su = defaultdict(int)
        for putil, row in proj:
            tot = 0
            for _, u in row:
                tot += u                      # re(alpha,T) over secondary realm
            suffix = 0
            # iterate right-to-left to accumulate suffix utility (items > z in realm)
            for k in range(len(row) - 1, -1, -1):
                it, u = row[k]
                util[it] += putil + u
                lu[it]   += putil + tot
                su[it]   += putil + u + suffix
                suffix   += u
        # output HUIs of the form alpha U {z}
        for z in secondary:
            if util[z] >= self.minutil:
                self.huis[tuple(sorted(alpha + [z]))] = util[z]

        # Secondary(child) and Primary(child) decided per branch z below.
        primary = [z for z in secondary if su[z] >= self.minutil]

        for z in primary:
            beta = alpha + [z]
            r_z = self.rank[z]
            # project: keep items in secondary with rank > r_z and lu>=minutil (Secondary(beta))
            sec_beta = [w for w in secondary if self.rank[w] > r_z and lu[w] >= self.minutil]
            sec_beta_set = set(sec_beta)
            projbeta = []
            for putil, row in proj:
                # does this transaction contain z?
                uz = None
                newrow = []
                for it, u in row:
                    if it == z:
                        uz = u
                    elif it in sec_beta_set and self.rank[it] > r_z:
                        newrow.append((it, u))
                if uz is not None:
                    projbeta.append((putil + uz, newrow))
            if not projbeta:
                continue
            projbeta = self._merge(projbeta)
            self.n_proj += 1

            # ---- DUB gate at node beta (Stage B, §8-§9) ----
            if self.use_dub:
                A = 0
                U = defaultdict(int)   # U_w = sum_{T in g(beta), w in T} u(w,T)
                sumA = defaultdict(int)  # sum_{T in g(beta), w in T} a_T
                for putil, row in projbeta:
                    A += putil                       # a_T = u(beta,T) = putil here
                    for it, u in row:
                        U[it] += u
                        sumA[it] += putil
                # su_here = A + sum U  (== su[z] computed by parent; recomputed for the tightening stat)
                su_here = A + sum(U.values())
                # DUB_1 = A + max(0, max_j (P_j - K_(j)))  with items sorted by K ascending
                items = list(U.keys())
                Kvals = {w: A - sumA[w] for w in items}
                maxK = max(Kvals.values()) if items else 0
                if maxK > 0:
                    self.maxK_pos += 1
                items.sort(key=lambda w: Kvals[w])
                best = 0
                pref = 0
                for w in items:
                    pref += U[w]
                    val = pref - Kvals[w]
                    if val > best:
                        best = val
                dub1 = A + best
                # tightening statistic
                if su_here > 0:
                    self.tighten_sum += (1.0 - dub1 / su_here)
                    self.tighten_cnt += 1
                # gate: DUB_1 bounds the whole subtree of beta (incl. beta itself)
                if dub1 < self.minutil:
                    self.dub_pruned += 1
                    continue   # prune entire subtree at beta

            self._search(beta, projbeta, sec_beta)


def run_one(path, minutil, max_tx=None, label=""):
    txs = load_spmf(path, max_tx=max_tx)
    out = {}
    for use_dub in (False, True):
        m = Miner(txs, minutil, use_dub=use_dub)
        t0 = time.time()
        huis = m.run()
        dt = time.time() - t0
        out['DUB' if use_dub else 'EFIM'] = dict(
            n_hui=len(huis), n_search=m.n_search, n_proj=m.n_proj,
            dub_pruned=m.dub_pruned, time=dt,
            avg_tighten=(m.tighten_sum / m.tighten_cnt if m.tighten_cnt else 0.0),
            frac_maxK_pos=(m.maxK_pos / m.tighten_cnt if m.tighten_cnt else 0.0),
            huis=huis,
        )
    e, d = out['EFIM'], out['DUB']
    assert e['huis'] == d['huis'], f"MISMATCH on {label}: EFIM {e['n_hui']} vs DUB {d['n_hui']}"
    return txs, out


if __name__ == '__main__':
    # quick self-test against brute force on tiny data
    tiny = [
        {1: 5, 2: 3, 3: 1},
        {1: 2, 3: 6, 4: 2},
        {2: 4, 3: 2, 5: 1},
        {1: 1, 2: 2, 4: 3, 5: 2},
        {3: 3, 4: 1},
    ]
    for mu in (3, 5, 8, 12):
        bf = brute_force_hui(tiny, mu)
        m = Miner(tiny, mu, use_dub=True)
        got = m.run()
        bf_set = {tuple(sorted(k)): v for k, v in bf.items()}
        assert got == bf_set, f"BRUTE-FORCE MISMATCH mu={mu}: {sorted(got.items())} vs {sorted(bf_set.items())}"
    print("brute-force verification PASSED (tiny synthetic, mu in {3,5,8,12})")
