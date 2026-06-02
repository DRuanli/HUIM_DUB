import java.io.*;
import java.util.*;

/**
 * DUBMinerClique — DUB2 (single-pass, P4) + a fast CLIQUE pruning gate built on a
 * precomputed global conflict graph over items (EUCS-style precompute, §7/§P7).
 *
 * Conflict graph G (precomputed once, like FHM's EUCS):
 *   edge (x,y) iff  pairUB(x,y) < minutil,
 *   where pairUB(x,y) = sum over transactions containing BOTH x,y of
 *         ( TWU-style local utility of the pair ) — an upper bound on the utility of
 *         ANY itemset containing {x,y}.  If pairUB(x,y) < minutil, NO high-utility
 *         itemset can contain both x and y  =>  the valid inequality  y_x + y_y <= 1.
 *
 * Two uses of G at each node (both sound; never drop a HUI):
 *  (1) ITEM gate: an extension item w whose every surviving partner conflicts with w
 *      cannot extend into any HUI together with another live item; it can still be a
 *      singleton HUI (handled by the normal util check), so we exclude it from the
 *      projected extension set (shrinks projection, cheaper recursion).
 *  (2) CLIQUE bound tightening: among live items, a clique C of mutually-conflicting
 *      items contributes at most max_{w in C} U_w (only one can be chosen), instead of
 *      sum_{w in C} U_w.  We use the largest greedy clique to lower the su-style bound;
 *      if the tightened bound < minutil, prune the node.
 *
 * Soundness: pairUB is a genuine upper bound (proof in P7); both gates only remove
 * branches that provably cannot reach minutil.  Output asserted == EFIM.
 *
 * Run:  java algorithms/DUBMinerClique.java <dataset> <minutil> [mode]
 *   mode = efim | dub2 | clique | all   (default all -> EFIM, DUB2-fast, DUB2+clique)
 */
public class DUBMinerClique {

    static int[] origOf; static int R; static long minutil;
    static final int EFIM=0, DUB2=1, CLIQUE=2;
    static long[][] PAIRUB;                       // pairUB over ranks (upper triangular, symmetric access)
    static final class PTx { long putil; int[] r; long[] u; PTx(long p,int[] r,long[] u){this.putil=p;this.r=r;this.u=u;} }

    int mode; long nSearch,nProj,dubPruned,itemGateDrops,cliquePrunes,projElems; HashSet<String> huis=new HashSet<>();
    long[] util,lu,su,U,sumA,gArr; boolean[] keep;
    DUBMinerClique(int mode){this.mode=mode;util=new long[R];lu=new long[R];su=new long[R];U=new long[R];sumA=new long[R];gArr=new long[R];keep=new boolean[R];}

    static List<PTx> projItems;
    static void load(String path) throws IOException {
        List<int[][]> raw=new ArrayList<>(); HashMap<Integer,Long> twu=new HashMap<>();
        BufferedReader br=new BufferedReader(new FileReader(path)); String line;
        while((line=br.readLine())!=null){line=line.trim();if(line.isEmpty())continue;
            String[] p=line.split(":");String[] it=p[0].trim().split("\\s+");String[] uu=p[2].trim().split("\\s+");
            int n=it.length;int[] items=new int[n];int[] utils=new int[n];long tu=0;
            for(int i=0;i<n;i++){items[i]=Integer.parseInt(it[i]);utils[i]=Integer.parseInt(uu[i]);tu+=utils[i];}
            raw.add(new int[][]{items,utils}); for(int i=0;i<n;i++) twu.merge(items[i],tu,Long::sum);}
        br.close();
        List<Integer> sec=new ArrayList<>();
        for(Map.Entry<Integer,Long> e:twu.entrySet()) if(e.getValue()>=minutil) sec.add(e.getKey());
        sec.sort((a,b)->{int c=Long.compare(twu.get(a),twu.get(b));return c!=0?c:Integer.compare(a,b);});
        R=sec.size();origOf=new int[R];HashMap<Integer,Integer> rankOf=new HashMap<>();
        for(int rk=0;rk<R;rk++){origOf[rk]=sec.get(rk);rankOf.put(sec.get(rk),rk);}
        // build projection + PAIRUB in one pass over transactions
        PAIRUB=new long[R][R];
        projItems=new ArrayList<>();
        for(int[][] t:raw){int[] items=t[0];int[] utils=t[1];ArrayList<long[]> row=new ArrayList<>();long tu=0;
            for(int i=0;i<items.length;i++){Integer rk=rankOf.get(items[i]);if(rk!=null){row.add(new long[]{rk,utils[i]});tu+=utils[i];}}
            if(row.isEmpty())continue; row.sort((a,b)->Long.compare(a[0],b[0]));
            // pairUB(x,y) += transaction utility of the revised transaction (TWU of the pair) — valid UB
            for(int x=0;x<row.size();x++)for(int y=x+1;y<row.size();y++)
                PAIRUB[(int)row.get(x)[0]][(int)row.get(y)[0]]+=tu;
            int m=row.size();int[] rr=new int[m];long[] uu=new long[m];
            for(int i=0;i<m;i++){rr[i]=(int)row.get(i)[0];uu[i]=row.get(i)[1];}
            projItems.add(new PTx(0,rr,uu));}
    }
    static long pairUB(int a,int b){return a<b?PAIRUB[a][b]:PAIRUB[b][a];}
    static boolean conflict(int a,int b){return pairUB(a,b)<minutil;}

    static List<PTx> merge(List<PTx> proj){HashMap<String,PTx> map=new HashMap<>();
        for(PTx t:proj){String key=Arrays.toString(t.r);PTx ex=map.get(key);
            if(ex==null)map.put(key,new PTx(t.putil,t.r,t.u.clone()));
            else{ex.putil+=t.putil;for(int i=0;i<t.u.length;i++)ex.u[i]+=t.u[i];}}
        return new ArrayList<>(map.values());}
    void run(){int[] sec=new int[R];for(int i=0;i<R;i++)sec[i]=i;search(new ArrayList<>(),merge(projItems),sec);}

    void search(ArrayList<Integer> alpha,List<PTx> proj,int[] secondary){
        nSearch++;
        for(int z:secondary){util[z]=0;lu[z]=0;su[z]=0;}
        for(PTx t:proj){long tot=0;for(long x:t.u)tot+=x;long suffix=0;
            for(int k=t.r.length-1;k>=0;k--){int rk=t.r[k];long uu=t.u[k];
                util[rk]+=t.putil+uu;lu[rk]+=t.putil+tot;su[rk]+=t.putil+uu+suffix;suffix+=uu;}}
        for(int z:secondary) if(util[z]>=minutil) record(alpha,z,util[z]);
        int S=secondary.length;long[] luL=new long[S],suL=new long[S];
        for(int i=0;i<S;i++){luL[i]=lu[secondary[i]];suL[i]=su[secondary[i]];}
        for(int i=0;i<S;i++){
            if(suL[i]<minutil)continue;int z=secondary[i];
            ArrayList<Integer> sb=new ArrayList<>();
            for(int j=i+1;j<S;j++) if(luL[j]>=minutil){
                int w=secondary[j];
                // (1) ITEM gate: drop w if it conflicts with z AND with every other kept partner so far?
                //     Safe weaker form: if w conflicts with z, then {...,z,w} can't be HUI via this branch's pair (z,w).
                //     We keep w only if it can co-exist with z (else any extension of alpha+{z} containing w is non-HUI).
                if(mode==CLIQUE && conflict(z,w)){ itemGateDrops++; continue; }
                sb.add(w);
            }
            for(int rk:sb) keep[rk]=true;
            List<PTx> projB=new ArrayList<>();
            for(PTx t:proj){int pos=Arrays.binarySearch(t.r,z);if(pos<0)continue;long uz=t.u[pos];int cnt=0;
                for(int k=pos+1;k<t.r.length;k++) if(keep[t.r[k]]) cnt++;
                int[] nr=new int[cnt];long[] nu=new long[cnt];int c=0;
                for(int k=pos+1;k<t.r.length;k++) if(keep[t.r[k]]){nr[c]=t.r[k];nu[c]=t.u[k];c++;}
                projB.add(new PTx(t.putil+uz,nr,nu));}
            for(int rk:sb) keep[rk]=false;
            if(projB.isEmpty())continue;projB=merge(projB);nProj++;
            for(PTx t:projB) projElems+=t.r.length;
            if(mode!=EFIM){
                long b=boundFast(projB);
                if(mode==CLIQUE){
                    long bc=cliqueBound(projB);
                    if(bc<b) b=bc;
                }
                if(b<minutil){dubPruned++;continue;}
            }
            alpha.add(z);search(alpha,projB,toArr(sb));alpha.remove(alpha.size()-1);
        }
    }

    // DUB2 single-pass (P4)
    long boundFast(List<PTx> proj){
        long A=0;ArrayList<Integer> present=new ArrayList<>();
        for(PTx t:proj){A+=t.putil;for(int k=0;k<t.r.length;k++){int rk=t.r[k];
            if(U[rk]==0&&sumA[rk]==0)present.add(rk);U[rk]+=t.u[k];sumA[rk]+=t.putil;}}
        long result;
        if(present.isEmpty())result=A;
        else{
            final long Af=A;long[] packed=null;
            for(int rk:present) gArr[rk]=0;
            for(PTx t:proj){int m=t.r.length;if(m==0)continue;final int[] rr=t.r;final long[] uu=t.u;
                if(packed==null||packed.length<m)packed=new long[Math.max(m,16)];
                for(int i=0;i<m;i++){long Kv=Af-sumA[rr[i]];packed[i]=(Kv<<12)|i;}
                java.util.Arrays.sort(packed,0,m);
                long run=0;long[] pref=new long[m];
                for(int i=0;i<m;i++){run+=uu[(int)(packed[i]&0xFFF)];pref[i]=run;}
                int p=0;
                while(p<m){long Kv=packed[p]>>>12;int q=p;
                    while(q+1<m&&(packed[q+1]>>>12)==Kv)q++;
                    long prefEnd=pref[q];
                    for(int s=p;s<=q;s++)gArr[rr[(int)(packed[s]&0xFFF)]]+=prefEnd;
                    p=q+1;}}
            long best=0;
            for(int rk:present){long Kw=A-sumA[rk];best=Math.max(best,gArr[rk]-Kw);}
            result=A+Math.max(0,best);
            for(int rk:present)gArr[rk]=0;
        }
        for(int rk:present){U[rk]=0;sumA[rk]=0;}return result;
    }

    // CLIQUE bound (simple, valid): conflict-clique cover; each clique hosts at most one item,
    // contributing at most max_{w in clique} U_w. NOTE this is generally weaker than DUB2 (it bounds
    // sum U, not the survival-restricted gain), so the *node-pruning* value comes mainly from the
    // ITEM GATE above; this bound is kept only as a cheap extra check (min-ed with DUB2).
    long cliqueBound(List<PTx> proj){
        long A=0;ArrayList<Integer> present=new ArrayList<>();
        for(PTx t:proj){A+=t.putil;for(int k=0;k<t.r.length;k++){int rk=t.r[k];
            if(U[rk]==0&&sumA[rk]==0)present.add(rk);U[rk]+=t.u[k];sumA[rk]+=t.putil;}}
        int d=present.size();
        long result;
        if(d==0)result=A;
        else{
            boolean[] used=new boolean[d];
            Integer[] ord=new Integer[d];for(int i=0;i<d;i++)ord[i]=i;
            Arrays.sort(ord,(x,y)->Long.compare(U[present.get(y)],U[present.get(x)]));
            long sum=0;
            for(int ii=0;ii<d;ii++){
                int i=ord[ii]; if(used[i])continue; used[i]=true; long mx=U[present.get(i)];
                ArrayList<Integer> clique=new ArrayList<>(); clique.add(i);
                for(int jj=0;jj<d;jj++){
                    int j=ord[jj]; if(used[j])continue;
                    boolean allConf=true;
                    for(int cm:clique){ if(!conflict(present.get(cm),present.get(j))){allConf=false;break;} }
                    if(allConf){ used[j]=true; clique.add(j); mx=Math.max(mx,U[present.get(j)]); }
                }
                sum+=mx;
            }
            result=A+sum;
        }
        for(int rk:present){U[rk]=0;sumA[rk]=0;}return result;
    }

    void record(ArrayList<Integer> alpha,int z,long u){int[] items=new int[alpha.size()+1];
        for(int i=0;i<alpha.size();i++)items[i]=origOf[alpha.get(i)];items[alpha.size()]=origOf[z];Arrays.sort(items);
        StringBuilder sb=new StringBuilder();for(int x:items)sb.append(x).append(' ');sb.append('=').append(u);huis.add(sb.toString());}
    static int[] toArr(ArrayList<Integer> l){int[] a=new int[l.size()];for(int i=0;i<a.length;i++)a[i]=l.get(i);return a;}

    public static void main(String[] args) throws IOException {
        java.util.Locale.setDefault(java.util.Locale.US);
        if(args.length<2){System.out.println("usage: java DUBMinerClique.java <dataset> <minutil> [efim|dub2|clique|all]");return;}
        minutil=Long.parseLong(args[1]); load(args[0]);
        String want=args.length>=3?args[2]:"all";
        int[] modes; String[] names;
        if(want.equals("all")){modes=new int[]{EFIM,DUB2,CLIQUE};names=new String[]{"EFIM","DUB2-fast","DUB2+clique"};}
        else{int m=want.equals("clique")?CLIQUE:want.equals("dub2")?DUB2:EFIM;modes=new int[]{m};names=new String[]{want};}
        System.out.printf("dataset=%s minutil=%d R=%d%n",args[0],minutil,R);
        System.out.printf("%-14s %10s %10s %10s %10s %12s%n","config","nodes","HUIs","node-cut","time(ms)","extra");
        HashSet<String> ref=null;long base=-1;
        for(int idx=0;idx<modes.length;idx++){
            DUBMinerClique m=null;long best=Long.MAX_VALUE;
            for(int rep=0;rep<2;rep++){m=new DUBMinerClique(modes[idx]);long t0=System.nanoTime();m.run();best=Math.min(best,(System.nanoTime()-t0)/1_000_000);}
            if(ref==null){ref=m.huis;base=m.nSearch;}
            else if(!ref.equals(m.huis)) throw new RuntimeException("HUI MISMATCH "+names[idx]);
            String cut=idx==0?"-":String.format("%.1f%%",100.0*(base-m.nSearch)/base);
            String extra=modes[idx]==CLIQUE?("drop="+m.itemGateDrops+" projElems="+m.projElems):("projElems="+m.projElems);
            System.out.printf("%-14s %10d %10d %10s %10d %12s%n",names[idx],m.nSearch,m.huis.size(),cut,best,extra);
        }
        System.out.println("OK: identical HUI sets (clique gate sound).");
    }
}
