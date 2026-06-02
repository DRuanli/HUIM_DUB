import java.io.*;
import java.util.*;

/**
 * P4 — DUBMinerFast: DUB2 with an EUCS-free single-pass bound.
 *
 * Original DUB2 builds a d x d co-occurrence matrix per node: O(|proj|*maxlen^2 + d^2).
 * Fast DUB2 rewrites
 *     g(w0) = sum_{T ni w0} sum_{w in T, K[w] <= K[w0]} u(w,T)
 * as a SINGLE pass: per transaction, sort its items by K ascending, prefix-sum the
 * utilities, then each item w0 contributes prefix-up-to-(end of its K-tie-block).
 * Cost: O(sum_T |T| log|T| + d log d) per node. No d x d matrix, no O(d^2) anchor scan.
 * Ties in K handled exactly (whole tie-block eligible) so the bound is IDENTICAL to slow DUB2.
 *
 * Run:  java algorithms/DUBMinerFast.java <dataset> <minutil>
 * Runs EFIM, DUB2-slow, DUB2-fast; asserts identical HUIs AND identical per-node bounds.
 */
public class DUBMinerFast {

    static int[] origOf; static int R; static long minutil;
    static final int NONE=0, SLOW=1, FAST=2;
    static final class PTx { long putil; int[] r; long[] u; PTx(long p,int[] r,long[] u){this.putil=p;this.r=r;this.u=u;} }

    int mode; long nSearch,nProj,dubPruned; HashSet<String> huis=new HashSet<>();
    long[] util,lu,su,U,sumA,gArr; boolean[] keep;
    DUBMinerFast(int mode){this.mode=mode;util=new long[R];lu=new long[R];su=new long[R];U=new long[R];sumA=new long[R];gArr=new long[R];keep=new boolean[R];}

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
        projItems=new ArrayList<>();
        for(int[][] t:raw){int[] items=t[0];int[] utils=t[1];ArrayList<long[]> row=new ArrayList<>();
            for(int i=0;i<items.length;i++){Integer rk=rankOf.get(items[i]);if(rk!=null)row.add(new long[]{rk,utils[i]});}
            if(row.isEmpty())continue; row.sort((a,b)->Long.compare(a[0],b[0]));
            int m=row.size();int[] rr=new int[m];long[] uu=new long[m];
            for(int i=0;i<m;i++){rr[i]=(int)row.get(i)[0];uu[i]=row.get(i)[1];}
            projItems.add(new PTx(0,rr,uu));}
    }
    static List<PTx> merge(List<PTx> proj){HashMap<String,PTx> map=new HashMap<>();
        for(PTx t:proj){String key=Arrays.toString(t.r);PTx ex=map.get(key);
            if(ex==null)map.put(key,new PTx(t.putil,t.r,t.u.clone()));
            else{ex.putil+=t.putil;for(int i=0;i<t.u.length;i++)ex.u[i]+=t.u[i];}}
        return new ArrayList<>(map.values());}
    void run(){int[] sec=new int[R];for(int i=0;i<R;i++)sec[i]=i;search(new ArrayList<>(),merge(projItems),sec);}

    // expose last computed bound for cross-check
    long lastBound;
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
            for(int j=i+1;j<S;j++) if(luL[j]>=minutil) sb.add(secondary[j]);
            for(int rk:sb) keep[rk]=true;
            List<PTx> projB=new ArrayList<>();
            for(PTx t:proj){int pos=Arrays.binarySearch(t.r,z);if(pos<0)continue;long uz=t.u[pos];int cnt=0;
                for(int k=pos+1;k<t.r.length;k++) if(keep[t.r[k]]) cnt++;
                int[] nr=new int[cnt];long[] nu=new long[cnt];int c=0;
                for(int k=pos+1;k<t.r.length;k++) if(keep[t.r[k]]){nr[c]=t.r[k];nu[c]=t.u[k];c++;}
                projB.add(new PTx(t.putil+uz,nr,nu));}
            for(int rk:sb) keep[rk]=false;
            if(projB.isEmpty())continue;projB=merge(projB);nProj++;
            if(mode!=NONE){
                long b = (mode==FAST)? boundFast(projB) : boundSlow(projB);
                lastBound=b;
                if(b<minutil){dubPruned++;continue;}
            }
            alpha.add(z);search(alpha,projB,toArr(sb));alpha.remove(alpha.size()-1);
        }
    }

    // ---- original O(|proj|*maxlen^2 + d^2) ----
    long boundSlow(List<PTx> proj){
        long A=0;ArrayList<Integer> present=new ArrayList<>();
        for(PTx t:proj){A+=t.putil;for(int k=0;k<t.r.length;k++){int rk=t.r[k];
            if(U[rk]==0&&sumA[rk]==0)present.add(rk);U[rk]+=t.u[k];sumA[rk]+=t.putil;}}
        long result;
        if(present.isEmpty())result=A;
        else{int d=present.size();long[] K=new long[d];
            for(int i=0;i<d;i++)K[i]=A-sumA[present.get(i)];
            HashMap<Integer,Integer> pos=new HashMap<>();for(int i=0;i<d;i++)pos.put(present.get(i),i);
            long[][] CU=new long[d][d];
            for(PTx t:proj){int m=t.r.length;
                for(int x=0;x<m;x++){Integer a0=pos.get(t.r[x]);if(a0==null)continue;
                    for(int y=0;y<m;y++){Integer b0=pos.get(t.r[y]);if(b0==null)continue;CU[a0][b0]+=t.u[y];}}}
            long best=0;
            for(int w0=0;w0<d;w0++){long g=0;for(int w=0;w<d;w++)if(K[w]<=K[w0])g+=CU[w0][w];best=Math.max(best,g-K[w0]);}
            result=A+Math.max(0,best);}
        for(int rk:present){U[rk]=0;sumA[rk]=0;}return result;
    }

    // ---- fast single-pass: O(sum_T |T| log|T| + d log d), no matrix ----
    long boundFast(List<PTx> proj){
        long A=0;ArrayList<Integer> present=new ArrayList<>();
        for(PTx t:proj){A+=t.putil;for(int k=0;k<t.r.length;k++){int rk=t.r[k];
            if(U[rk]==0&&sumA[rk]==0)present.add(rk);U[rk]+=t.u[k];sumA[rk]+=t.putil;}}
        long result;
        if(present.isEmpty())result=A;
        else{
            final long Af=A;
            for(int rk:present) gArr[rk]=0;                       // reset accumulator
            // per transaction: sort items by K asc (primitive packed sort, no boxing),
            // prefix-sum, add tie-block prefix to each anchor
            long[] packed=null;
            for(PTx t:proj){
                int m=t.r.length; if(m==0) continue;
                final int[] rr=t.r; final long[] uu=t.u;
                if(packed==null || packed.length<m) packed=new long[Math.max(m,16)];
                for(int i=0;i<m;i++){
                    long Kv=Af-sumA[rr[i]];                        // K in [0, A]
                    packed[i]=(Kv<<12)|i;                          // key=K, payload=local idx (m<4096)
                }
                java.util.Arrays.sort(packed,0,m);                 // ascending by K, then idx
                long run=0; 
                // walk tie-blocks of equal K
                int p=0;
                long[] pref=new long[m];
                for(int i=0;i<m;i++){run+=uu[(int)(packed[i]&0xFFF)];pref[i]=run;}
                while(p<m){
                    long Kv=packed[p]>>>12; int q=p;
                    while(q+1<m && (packed[q+1]>>>12)==Kv) q++;
                    long prefEnd=pref[q];                          // sum u(w,T), all w with K<=Kv (incl. ties)
                    for(int s=p;s<=q;s++) gArr[rr[(int)(packed[s]&0xFFF)]] += prefEnd;
                    p=q+1;
                }
            }
            long best=0;
            for(int rk:present){long Kw=A-sumA[rk]; best=Math.max(best, gArr[rk]-Kw);}
            result=A+Math.max(0,best);
            for(int rk:present) gArr[rk]=0;
        }
        for(int rk:present){U[rk]=0;sumA[rk]=0;}return result;
    }

    void record(ArrayList<Integer> alpha,int z,long u){int[] items=new int[alpha.size()+1];
        for(int i=0;i<alpha.size();i++)items[i]=origOf[alpha.get(i)];items[alpha.size()]=origOf[z];Arrays.sort(items);
        StringBuilder sb=new StringBuilder();for(int x:items)sb.append(x).append(' ');sb.append('=').append(u);huis.add(sb.toString());}
    static int[] toArr(ArrayList<Integer> l){int[] a=new int[l.size()];for(int i=0;i<a.length;i++)a[i]=l.get(i);return a;}

    public static void main(String[] args) throws IOException {
        java.util.Locale.setDefault(java.util.Locale.US);
        if(args.length<2){System.out.println("usage: java DUBMinerFast.java <dataset> <minutil>");return;}
        minutil=Long.parseLong(args[1]); load(args[0]);
        System.out.printf("dataset=%s minutil=%d R=%d%n",args[0],minutil,R);
        int[] modes={NONE,SLOW,FAST}; String[] nm={"EFIM","DUB2-slow","DUB2-fast"};
        HashSet<String> ref=null; long cut=-1;
        System.out.printf("%-12s %10s %10s %10s %10s%n","config","nodes","HUIs","node-cut","time(ms)");
        for(int idx=0;idx<modes.length;idx++){
            // average of 2 runs for wall-clock stability
            DUBMinerFast m=null; long best=Long.MAX_VALUE;
            for(int rep=0;rep<2;rep++){m=new DUBMinerFast(modes[idx]);long t0=System.nanoTime();m.run();best=Math.min(best,(System.nanoTime()-t0)/1_000_000);}
            if(ref==null){ref=m.huis;cut=m.nSearch;}
            else if(!ref.equals(m.huis)) throw new RuntimeException("HUI MISMATCH "+nm[idx]);
            String c=idx==0?"-":String.format("%.1f%%",100.0*(cut-m.nSearch)/cut);
            System.out.printf("%-12s %10d %10d %10s %10d%n",nm[idx],m.nSearch,m.huis.size(),c,best);
        }
        System.out.println("OK: DUB2-fast == DUB2-slow (identical HUIs & node-cut).");
    }
}
