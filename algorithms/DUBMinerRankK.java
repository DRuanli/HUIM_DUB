import java.io.*;
import java.util.*;

/**
 * DUBMinerRankK — DUB-Miner with the provably-valid RANK-K bound (Stage P1).
 *
 * rank-k = A + max(0, max over ALL anchors w0 of [ g(w0) - K[w0] ]),
 *   where g(w0) uses survival-restricted gains (co-occurrence row of w0) for the
 *   k highest-K anchors, and unrestricted U_w (DUB1-style) for the rest.
 * Guarantees: B* <= DUB2 <= rank-k <= DUB1  (valid; tighter than DUB1; -> DUB2 as k->d).
 * Cost: O(k*|proj| + d log d) per node  (only k co-occurrence rows, not the full d x d).
 *
 * STANDALONE. Run:  java algorithms/DUBMinerRankK.java <dataset> <minutil> <k> [compareDub2]
 * Runs EFIM and rank-k (and full DUB2 if 'compareDub2'), asserts identical HUI output,
 * prints candidates / time / node-cut.
 */
public class DUBMinerRankK {

    static int[] origOf; static int R; static long minutil; static int K_ANCHORS;
    static final int NONE=0, RANKK=1, DUB2=2;
    static final class PTx { long putil; int[] r; long[] u; PTx(long p,int[] r,long[] u){this.putil=p;this.r=r;this.u=u;} }

    int mode; long nSearch,nProj; HashSet<String> huis=new HashSet<>();
    long[] util,lu,su,U,sumA; boolean[] keep;
    DUBMinerRankK(int mode){this.mode=mode;util=new long[R];lu=new long[R];su=new long[R];U=new long[R];sumA=new long[R];keep=new boolean[R];}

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
            if(suL[i]<minutil)continue; int z=secondary[i]; ArrayList<Integer> sb=new ArrayList<>();
            for(int j=i+1;j<S;j++) if(luL[j]>=minutil) sb.add(secondary[j]);
            for(int rk:sb) keep[rk]=true;
            List<PTx> projB=new ArrayList<>();
            for(PTx t:proj){int pos=Arrays.binarySearch(t.r,z);if(pos<0)continue;long uz=t.u[pos];int cnt=0;
                for(int k=pos+1;k<t.r.length;k++) if(keep[t.r[k]]) cnt++;
                int[] nr=new int[cnt];long[] nu=new long[cnt];int c=0;
                for(int k=pos+1;k<t.r.length;k++) if(keep[t.r[k]]){nr[c]=t.r[k];nu[c]=t.u[k];c++;}
                projB.add(new PTx(t.putil+uz,nr,nu));}
            for(int rk:sb) keep[rk]=false;
            if(projB.isEmpty())continue; projB=merge(projB); nProj++;
            if(mode!=NONE && bound(projB)<minutil) continue;
            alpha.add(z); search(alpha,projB,toArr(sb)); alpha.remove(alpha.size()-1);
        }
    }
    long bound(List<PTx> proj){
        long A=0; ArrayList<Integer> present=new ArrayList<>();
        for(PTx t:proj){A+=t.putil;for(int k=0;k<t.r.length;k++){int rk=t.r[k];
            if(U[rk]==0&&sumA[rk]==0)present.add(rk);U[rk]+=t.u[k];sumA[rk]+=t.putil;}}
        long res;
        if(present.isEmpty()){res=A;}
        else{
            int d=present.size();
            Integer[] ord=new Integer[d]; for(int i=0;i<d;i++) ord[i]=present.get(i);
            final long[] Kmap=new long[R];                       // K by rank (reuse via present only)
            for(int rk:present) Kmap[rk]=A-sumA[rk];
            Arrays.sort(ord,(a,b)->Long.compare(Kmap[a],Kmap[b]));  // ascending K
            long[] prefixU=new long[d]; long pr=0;
            for(int i=0;i<d;i++){pr+=U[ord[i]];prefixU[i]=pr;}
            int kk = (mode==DUB2)? d : Math.min(K_ANCHORS,d);
            // co-occurrence rows for the kk highest-K anchors = last kk of ord
            HashMap<Integer,long[]> CUrows=new HashMap<>();      // rank -> row indexed by position in ord
            HashMap<Integer,Integer> posOf=new HashMap<>(); for(int i=0;i<d;i++) posOf.put(ord[i],i);
            for(int a=Math.max(0,d-kk); a<d; a++){
                int w0=ord[a]; long[] rowsum=new long[d];
                for(PTx t:proj){
                    boolean has=false; for(int x:t.r) if(x==w0){has=true;break;}
                    if(!has) continue;
                    for(int x=0;x<t.r.length;x++){Integer pp=posOf.get(t.r[x]); if(pp!=null) rowsum[pp]+=t.u[x];}
                }
                CUrows.put(w0,rowsum);
            }
            long best=0;
            for(int i=0;i<d;i++){
                int w0=ord[i]; long g;
                long[] row=CUrows.get(w0);
                if(row!=null){ g=0; for(int j=0;j<=i;j++) g+=row[j]; }   // restricted gains, eligible K<=K[w0]
                else g=prefixU[i];                                       // DUB1-style
                best=Math.max(best,g-Kmap[w0]);
            }
            res=A+Math.max(0,best);
        }
        for(int rk:present){U[rk]=0;sumA[rk]=0;} return res;
    }
    void record(ArrayList<Integer> alpha,int z,long u){int[] items=new int[alpha.size()+1];
        for(int i=0;i<alpha.size();i++)items[i]=origOf[alpha.get(i)];items[alpha.size()]=origOf[z];Arrays.sort(items);
        StringBuilder sb=new StringBuilder();for(int x:items)sb.append(x).append(' ');sb.append('=').append(u);huis.add(sb.toString());}
    static int[] toArr(ArrayList<Integer> l){int[] a=new int[l.size()];for(int i=0;i<a.length;i++)a[i]=l.get(i);return a;}

    public static void main(String[] args) throws IOException {
        java.util.Locale.setDefault(java.util.Locale.US);
        if(args.length<3){System.out.println("usage: java DUBMinerRankK.java <dataset> <minutil> <k> [compareDub2]");return;}
        minutil=Long.parseLong(args[1]); K_ANCHORS=Integer.parseInt(args[2]);
        boolean cmp=args.length>=4 && args[3].equals("compareDub2");
        load(args[0]);
        System.out.printf("dataset=%s minutil=%d k=%d R=%d%n",args[0],minutil,K_ANCHORS,R);
        int[] modes = cmp? new int[]{NONE,RANKK,DUB2} : new int[]{NONE,RANKK};
        String[] names = cmp? new String[]{"EFIM","rank"+K_ANCHORS,"DUB2"} : new String[]{"EFIM","rank"+K_ANCHORS};
        HashSet<String> ref=null; long base=-1;
        System.out.printf("%-8s %12s %10s %12s %10s%n","algo","candidates","HUIs","time(ms)","node-cut");
        for(int idx=0;idx<modes.length;idx++){
            DUBMinerRankK m=new DUBMinerRankK(modes[idx]);
            long t0=System.nanoTime(); m.run(); long ms=(System.nanoTime()-t0)/1_000_000;
            if(ref==null){ref=m.huis;base=m.nSearch;}
            else if(!ref.equals(m.huis)) throw new RuntimeException("OUTPUT MISMATCH "+names[idx]);
            String cut=base>0?String.format("%.1f%%",100.0*(base-m.nSearch)/base):"-";
            System.out.printf("%-8s %12d %10d %12d %10s%n",names[idx],m.nSearch,m.huis.size(),ms,cut);
        }
        System.out.println("OK: identical HUI sets (rank-k is sound).");
    }
}
