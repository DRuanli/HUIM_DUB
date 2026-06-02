import java.io.*;
import java.util.*;

/**
 * CompareAlgorithms — benchmark EFIM vs DUB1 vs DUB2 over several minutil thresholds.
 *
 * STANDALONE: depends on no other file. Run directly:
 *     java experiments/CompareAlgorithms.java <dataset.txt> <minutil1,minutil2,...>
 *   If thresholds are omitted, sensible defaults are picked per known dataset name.
 *
 * Writes: results/compare_<dataset>.csv  and  log/compare_<dataset>.log
 * Asserts that all three modes return identical HUI sets at every threshold.
 */
public class CompareAlgorithms {

    static int[] origOf; static int R; static long minutil;
    static final int NONE=0, DUB1=1, DUB2=2;
    static final class PTx { long putil; int[] r; long[] u; PTx(long p,int[] r,long[] u){this.putil=p;this.r=r;this.u=u;} }

    int mode; long nSearch,nProj; HashSet<String> huis=new HashSet<>();
    long[] util,lu,su,U,sumA; boolean[] keep;
    CompareAlgorithms(int mode){this.mode=mode;util=new long[R];lu=new long[R];su=new long[R];U=new long[R];sumA=new long[R];keep=new boolean[R];}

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
            if(U[rk]==0&&sumA[rk]==0)present.add(rk); U[rk]+=t.u[k];sumA[rk]+=t.putil;}}
        long result;
        if(present.isEmpty()) result=A;
        else if(mode==DUB1){
            int d=present.size();long[] K=new long[d];Integer[] idx=new Integer[d];
            for(int i=0;i<d;i++){K[i]=A-sumA[present.get(i)];idx[i]=i;}
            Arrays.sort(idx,(a,b)->Long.compare(K[a],K[b]));
            long best=0,pref=0; for(int t=0;t<d;t++){pref+=U[present.get(idx[t])];best=Math.max(best,pref-K[idx[t]]);}
            result=A+Math.max(0,best);
        } else {
            int d=present.size();long[] K=new long[d];
            for(int i=0;i<d;i++)K[i]=A-sumA[present.get(i)];
            HashMap<Integer,Integer> pos=new HashMap<>();for(int i=0;i<d;i++)pos.put(present.get(i),i);
            long[][] CU=new long[d][d];
            for(PTx t:proj){int m=t.r.length;for(int x=0;x<m;x++){Integer a0=pos.get(t.r[x]);if(a0==null)continue;
                for(int y=0;y<m;y++){Integer b0=pos.get(t.r[y]);if(b0==null)continue;CU[a0][b0]+=t.u[y];}}}
            long best=0; for(int w0=0;w0<d;w0++){long g=0;for(int w=0;w<d;w++) if(K[w]<=K[w0]) g+=CU[w0][w]; best=Math.max(best,g-K[w0]);}
            result=A+Math.max(0,best);
        }
        for(int rk:present){U[rk]=0;sumA[rk]=0;} return result;
    }
    void record(ArrayList<Integer> alpha,int z,long u){int[] items=new int[alpha.size()+1];
        for(int i=0;i<alpha.size();i++)items[i]=origOf[alpha.get(i)];items[alpha.size()]=origOf[z];Arrays.sort(items);
        StringBuilder sb=new StringBuilder();for(int x:items)sb.append(x).append(' ');sb.append('=').append(u);huis.add(sb.toString());}
    static int[] toArr(ArrayList<Integer> l){int[] a=new int[l.size()];for(int i=0;i<a.length;i++)a[i]=l.get(i);return a;}

    static long[] defaults(String base){
        if(base.contains("chess"))    return new long[]{620000,580000,540000};
        if(base.contains("mushroom")) return new long[]{420000,380000,345000};
        if(base.contains("retail"))   return new long[]{150000,119287,85000};
        if(base.contains("foodmart")) return new long[]{20000,10000,6000};
        return new long[]{};
    }

    public static void main(String[] args) throws IOException {
        java.util.Locale.setDefault(java.util.Locale.US);
        if(args.length<1){System.out.println("usage: java CompareAlgorithms.java <dataset> [mu1,mu2,...]");return;}
        String path=args[0]; String base=new File(path).getName().replaceAll("\\.[^.]*$","");
        long[] mus; if(args.length>=2){String[] s=args[1].split(",");mus=new long[s.length];for(int i=0;i<s.length;i++)mus[i]=Long.parseLong(s[i].trim());}
                    else mus=defaults(base);
        if(mus.length==0){System.out.println("no thresholds; pass mu1,mu2,...");return;}
        new File("results").mkdirs(); new File("log").mkdirs();
        PrintWriter csv=new PrintWriter(new FileWriter("results/compare_"+base+".csv"));
        PrintWriter log=new PrintWriter(new FileWriter("log/compare_"+base+".log"));
        csv.println("dataset,minutil,HUIs,efim_cand,dub1_cand,dub2_cand,efim_proj,dub1_proj,dub2_proj,efim_ms,dub1_ms,dub2_ms,dub1_cut%,dub2_cut%");
        System.out.printf("%-10s %10s %8s | %8s %8s %8s | %7s %7s %7s | cut1   cut2%n","dataset","minutil","HUIs","efimC","dub1C","dub2C","efimMs","dub1Ms","dub2Ms");
        for(long mu:mus){
            minutil=mu; load(path);
            long[] cand=new long[3], proj=new long[3], ms=new long[3]; HashSet<String> ref=null;
            for(int idx=0; idx<3; idx++){
                CompareAlgorithms m=new CompareAlgorithms(idx);
                long t0=System.nanoTime(); m.run(); ms[idx]=(System.nanoTime()-t0)/1_000_000;
                cand[idx]=m.nSearch; proj[idx]=m.nProj;
                if(ref==null) ref=m.huis;
                else if(!ref.equals(m.huis)){log.println("MISMATCH mu="+mu+" mode="+idx);log.flush();throw new RuntimeException("OUTPUT MISMATCH mu="+mu);}
            }
            double cut1=cand[0]>0?100.0*(cand[0]-cand[1])/cand[0]:0, cut2=cand[0]>0?100.0*(cand[0]-cand[2])/cand[0]:0;
            csv.printf("%s,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%.1f,%.1f%n",base,mu,ref.size(),
                    cand[0],cand[1],cand[2],proj[0],proj[1],proj[2],ms[0],ms[1],ms[2],cut1,cut2);
            log.printf("mu=%d HUIs=%d  EFIM(c=%d,%dms) DUB1(c=%d,%dms,cut=%.1f%%) DUB2(c=%d,%dms,cut=%.1f%%)  [output identical]%n",
                    mu,ref.size(),cand[0],ms[0],cand[1],ms[1],cut1,cand[2],ms[2],cut2); log.flush();
            System.out.printf("%-10s %10d %8d | %8d %8d %8d | %7d %7d %7d | %4.1f%% %4.1f%%%n",
                    base,mu,ref.size(),cand[0],cand[1],cand[2],ms[0],ms[1],ms[2],cut1,cut2);
        }
        csv.close(); log.close();
        System.out.println("wrote results/compare_"+base+".csv and log/compare_"+base+".log");
    }
}
