"""P1 (corrected, provably valid) rank-k bound: max over ALL anchors; restricted
co-occurrence gains only for the top-k highest-K anchors, DUB1-style for the rest.
Guarantees: B* <= DUB2 <= rank-k <= DUB1 ; rank-d == DUB2.  Cost O(k|proj| + d log d)."""
import sys, time
from collections import defaultdict
import numpy as np
import sys, os; sys.path.insert(0, os.path.dirname(__file__))
from efim_dub import load_spmf, Miner
KS=[1,2,4,8]
def all_bounds(proj):
    A=0;U=defaultdict(int);sumA=defaultdict(int)
    for putil,row in proj:
        A+=putil
        for it,u in row: U[it]+=u; sumA[it]+=putil
    items=list(U.keys())
    if not items: return {'su':A,'dub1':A,'dub2':A,**{f'rank{k}':A for k in KS}}
    K={w:A-sumA[w] for w in items}
    su=A+sum(U.values())
    Korder=sorted(items,key=lambda w:K[w])           # ascending K
    pref=0; prefixU=[]
    for w in Korder: pref+=U[w]; prefixU.append(pref)
    dub1=A+max(0,max(prefixU[i]-K[Korder[i]] for i in range(len(Korder))))
    # co-occurrence rows only for the (up to) 8 highest-K anchors
    top8=Korder[-8:]
    def corow(w0):
        r=defaultdict(int)
        for putil,row in proj:
            if any(it==w0 for it,_ in row):
                for it,u in row: r[it]+=u
        return r
    rows={w0:corow(w0) for w0 in top8}
    out={'su':su,'dub1':dub1}
    for k in KS:
        topk=set(Korder[-k:]) if k<=len(Korder) else set(Korder)
        best=0
        for i,w0 in enumerate(Korder):
            if w0 in topk:
                CU=rows[w0]; g=sum(CU[Korder[j]] for j in range(i+1))   # restricted gains, eligible K<=K[w0]
            else:
                g=prefixU[i]                                            # DUB1-style (unrestricted)
            best=max(best,g-K[w0])
        out[f'rank{k}']=A+max(0,best)
    # full DUB2 = restrict ALL anchors
    allrows={w0:(rows[w0] if w0 in rows else corow(w0)) for w0 in items}
    best2=0
    for i,w0 in enumerate(Korder):
        CU=allrows[w0]; g=sum(CU[Korder[j]] for j in range(i+1)); best2=max(best2,g-K[w0])
    out['dub2']=A+max(0,best2)
    return out
class P1(Miner):
    def __init__(self,*a,**k): super().__init__(*a,**k); self.rows=[]
    def _search(self,alpha,proj,secondary):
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
            pb=self._merge(pb);self.n_proj+=1;b=all_bounds(pb)
            child=self._search(beta,pb,sec);submax=max(submax,child);b['bstar']=child;self.rows.append(b)
        return submax
def report(name,path,mu):
    txs=load_spmf(path);m=P1(txs,mu,use_dub=False);t0=time.time();m.run();dt=time.time()-t0
    R=[r for r in m.rows if r['su']>0]
    su=np.array([r['su'] for r in R],float);bs=np.array([r['bstar'] for r in R],float);msk=su>bs+1e-9
    # validity check: no bound below B*
    for key in ['dub1','rank1','rank2','rank4','rank8','dub2']:
        x=np.array([r[key] for r in R],float)
        assert (x>=bs-1e-6).all(), f"INVALID: {key} < B* on {name}"
    def cl(key):
        x=np.array([r[key] for r in R],float)
        return float(np.mean((su[msk]-x[msk])/(su[msk]-bs[msk])))*100 if msk.any() else 0.0
    print(f"{name} mu={mu}: nodes={len(R)} time={dt:.1f}s  [validity OK: all bounds >= B*]",flush=True)
    print(f"   gap su->B* closed:  DUB1={cl('dub1'):5.1f}%  rank1={cl('rank1'):5.1f}%  rank2={cl('rank2'):5.1f}%  rank4={cl('rank4'):5.1f}%  rank8={cl('rank8'):5.1f}%  DUB2={cl('dub2'):5.1f}%",flush=True)
if __name__=='__main__':
    D='data/'
    jobs=[('foodmart',D+'foodmart.txt',20000),('retail',D+'retail_utility_spmf.txt',119287),
          ('chess',D+'chess_utility_spmf.txt',620000),('mushroom',D+'mushroom_utility_SPMF.txt',420000)]
    only=sys.argv[1] if len(sys.argv)>1 else None
    for name,path,mu in jobs:
        if only and name!=only: continue
        report(name,path,mu)
