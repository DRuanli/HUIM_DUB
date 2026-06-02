"""
§8 cutting-plane experiment.

For each measured node we compute, on the faithful IP/LP of Stage A:
  (0) LP-opt        : pure LP relaxation (= min of class C, Thm 6)
  (1) LP + anchor cuts : add the theory-derived valid inequalities (Bo de 8.1)
        obj <= A + sum_w U_w y_w - K_{w0} y_{w0}    (one per anchor w0)
      and re-solve the LP.  These cut off fractional points the plain LP allows.
  (2) IP-opt        : solve the faithful IP exactly (HiGHS milp); must equal B*
      (the enumerated sub-tree optimum) -> empirical validation of Thm 1.

We report, averaged over nodes: LP-opt/su, LPcut/su, B*/su, and the fraction of the
LP-opt -> B* gap that the anchor cuts close.  This is the §8 thesis: structured
cutting planes (the same inequalities behind DUB) tighten the LP toward B*, and the
exact IP confirms the model is correct (val(IP)=B*).

Run:  python3 analysis/cutplanes.py [dataset]
"""
import sys, os, time
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix, csr_matrix
sys.path.insert(0, os.path.dirname(__file__))
from efim_dub import load_spmf, Miner

LP_CAP = 9000        # skip IP/LP on nodes with m*d above this (milp is heavier than linprog)
MAX_MEAS = 100000    # cap number of measured nodes (dense data: keep tractable)

def build(proj):
    """Return components of the faithful IP/LP for a node's projected DB."""
    items = sorted({it for _, row in proj for it, _ in row})
    d = len(items); m = len(proj)
    idx = {it: j for j, it in enumerate(items)}
    a = np.array([p for p, _ in proj], dtype=float)
    A = float(a.sum())
    U = np.zeros(d); 
    sumA_item = np.zeros(d)
    zentries = []
    for t, (p, row) in enumerate(proj):
        for it, u in row:
            j = idx[it]; zentries.append((t, j, float(u))); U[j] += u; sumA_item[j] += p
    K = A - sumA_item            # K_w = A - sum_{T∋w} a_T
    E = len(zentries)
    nvars = m + d + E            # s(m), y(d), zeta(E)
    return items, d, m, idx, a, A, U, K, zentries, E, nvars

def obj_vector(m, d, E, a, zentries):
    c = np.zeros(m + d + E)
    c[:m] = a
    for e, (t, j, u) in enumerate(zentries): c[m + d + e] = u
    return c   # maximize c·x

def base_rows(m, d, zentries, proj, idx):
    """McCormick (zeta<=s, zeta<=y) and (star) s_T+y_w<=1 for w∉T."""
    rows = []; cols = []; vals = []; rhs = []; rc = 0
    for e, (t, j, u) in enumerate(zentries):
        zc = m + d + e
        rows += [rc, rc]; cols += [zc, t]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
        rows += [rc, rc]; cols += [zc, m + j]; vals += [1.0, -1.0]; rhs.append(0.0); rc += 1
    present = [set(idx[it] for it, _ in row) for _, row in proj]
    for t in range(m):
        for j in range(d):
            if j not in present[t]:
                rows += [rc, rc]; cols += [t, m + j]; vals += [1.0, 1.0]; rhs.append(1.0); rc += 1
    return rows, cols, vals, rhs, rc

def anchor_rows(m, d, E, a, A, U, K, zentries, rc0):
    """obj - sum_w U_w y_w + K_{w0} y_{w0} <= A, one row per anchor w0."""
    rows=[];cols=[];vals=[];rhs=[];rc=rc0
    for w0 in range(d):
        # s_T: a_T ; zeta_e: u_e ; y_w: -U_w ; y_{w0}: -U_{w0}+K_{w0}
        for t in range(m):
            if a[t]!=0: rows.append(rc);cols.append(t);vals.append(float(a[t]))
        for e,(t,j,u) in enumerate(zentries):
            rows.append(rc);cols.append(m+d+e);vals.append(float(u))
        for w in range(d):
            coef = -float(U[w]) + (float(K[w0]) if w==w0 else 0.0)
            if coef!=0: rows.append(rc);cols.append(m+w);vals.append(coef)
        rhs.append(float(A)); rc+=1
    return rows,cols,vals,rhs,rc

def solve_lp(nvars, rows, cols, vals, rhs, c):
    A_ub = csr_matrix((vals, (rows, cols)), shape=(max(rows)+1 if rows else 1, nvars))
    res = linprog(-c, A_ub=A_ub, b_ub=np.array(rhs), bounds=[(0,1)]*nvars, method='highs')
    return None if not res.success else -res.fun

def solve_ip(nvars, rows, cols, vals, rhs, c, m, d):
    A_ub = csr_matrix((vals, (rows, cols)), shape=(max(rows)+1 if rows else 1, nvars))
    lc = LinearConstraint(A_ub, -np.inf, np.array(rhs))
    integ = np.zeros(nvars); integ[:m+d] = 1     # s,y binary; zeta continuous
    res = milp(c=-c, constraints=[lc], integrality=integ, bounds=Bounds(0,1))
    return None if not res.success else -res.fun

class CutMiner(Miner):
    def __init__(self,*a,**k): super().__init__(*a,**k); self.rows=[]; self.skipped=0; self.ipok=0; self.ipbad=0
    def _bounds_su(self, proj):
        A=0;U=defaultdict(int)
        for p,row in proj:
            A+=p
            for it,u in row: U[it]+=u
        return A+sum(U.values())
    def _search(self, alpha, proj, secondary):
        self.n_search+=1
        util=defaultdict(int);lu=defaultdict(int);su=defaultdict(int)
        for putil,row in proj:
            tot=sum(u for _,u in row);suf=0
            for k in range(len(row)-1,-1,-1):
                it,u=row[k];util[it]+=putil+u;lu[it]+=putil+tot;su[it]+=putil+u+suf;suf+=u
        submax=0
        for z in secondary:
            if util[z]>=self.minutil: self.huis[tuple(sorted(alpha+[z]))]=util[z]
            submax=max(submax,util[z])
        for z in [z for z in secondary if su[z]>=self.minutil]:
            beta=alpha+[z];r_z=self.rank[z]
            sec=[w for w in secondary if self.rank[w]>r_z and lu[w]>=self.minutil];ss=set(sec);pb=[]
            for putil,row in proj:
                uz=None;nr=[]
                for it,u in row:
                    if it==z: uz=u
                    elif it in ss: nr.append((it,u))
                if uz is not None: pb.append((putil+uz,nr))
            if not pb: continue
            pb=self._merge(pb);self.n_proj+=1
            child=self._search(beta,pb,sec);submax=max(submax,child)
            self._measure(pb, child)
        return submax
    def _measure(self, proj, engine_submax):
        if len(self.rows)>=MAX_MEAS: return
        items,d,m,idx,a,A,U,K,zentries,E,nvars=build(proj)
        if d==0 or m*d>LP_CAP: self.skipped+=1; return
        c=obj_vector(m,d,E,a,zentries)
        r,co,v,rhs,rc=base_rows(m,d,zentries,proj,idx)
        lp=solve_lp(nvars,r[:],co[:],v[:],rhs[:],c)
        r2,co2,v2,rhs2,rc2=anchor_rows(m,d,E,a,A,U,K,zentries,rc)
        lpcut=solve_lp(nvars,r+r2,co+co2,v+v2,rhs+rhs2,c)
        ip=solve_ip(nvars,r[:],co[:],v[:],rhs[:],c,m,d)
        su=self._bounds_su(proj)
        if lp is None or lpcut is None or ip is None: self.skipped+=1; return
        # validate IP == true B* by brute force over all W (only when d small)
        if d<=16:
            bf=self._bruteforce(proj, idx, d, a)
            if abs(ip-bf)<=1e-6*max(1,abs(bf)): self.ipok+=1
            else: self.ipbad+=1
        # true B* = IP (exact subtree optimum, Thm 1); engine_submax is a pruned under-estimate
        self.rows.append((su,lp,lpcut,ip))
    def _bruteforce(self, proj, idx, d, a):
        # max over W subset of items of sum_{T superset W} (a_T + sum_{w in W} u(w,T))
        rows=[]
        for p,row in proj:
            mask=0; uu=[0]*d
            for it,u in row: j=idx[it]; mask|=(1<<j); uu[j]=u
            rows.append((float(p),mask,uu))
        best=0.0
        for W in range(1<<d):
            tot=0.0
            for p,mask,uu in rows:
                if (mask & W)==W:           # T contains all of W
                    s=p
                    ww=W; 
                    j=0
                    m2=W
                    while m2:
                        if m2&1: s+=uu[j]
                        m2>>=1; j+=1
                    tot+=s
            if tot>best: best=tot
        return best

def report(name, path, mu, cap_nodes=None):
    m=CutMiner(load_spmf(path),mu,use_dub=False)
    t0=time.time(); m.run(); dt=time.time()-t0
    R=[x for x in m.rows if x[0]>0]
    if not R: print(f"{name}: no measurable nodes (skipped={m.skipped})"); return
    su=np.array([x[0] for x in R]);lp=np.array([x[1] for x in R]);lpc=np.array([x[2] for x in R])
    ip=np.array([x[3] for x in R])
    msk=lp>ip+1e-9
    gap_cut=float(np.mean((lp[msk]-lpc[msk])/(lp[msk]-ip[msk])))*100 if msk.any() else 0.0
    print(f"{name} mu={mu}: nodes={len(R)} skipped={m.skipped} time={dt:.1f}s  [IP==bruteforce-B*: {m.ipok} ok / {m.ipbad} bad]",flush=True)
    print(f"   LP-opt/su={np.mean(lp/su)*100:.1f}%   LP+anchorcuts/su={np.mean(lpc/su)*100:.1f}%   B*(=IP)/su={np.mean(ip/su)*100:.1f}%",flush=True)
    print(f"   exact IP (branch&cut) closes 100% of LP-opt->B* gap; anchor-cut alone closes {gap_cut:.1f}%",flush=True)

if __name__=='__main__':
    D='data/'
    jobs=[('foodmart',D+'foodmart.txt',20000),('retail',D+'retail_utility_spmf.txt',119287),
          ('mushroom',D+'mushroom_utility_SPMF.txt',420000),('chess',D+'chess_utility_spmf.txt',620000)]
    only=sys.argv[1] if len(sys.argv)>1 else None
    for name,path,mu in jobs:
        if only and name!=only: continue
        report(name,path,mu)
