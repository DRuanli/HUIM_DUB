import java.io.*;
import java.util.*;

/**
 * BoundQuality — measures how loose the sub-tree utility (su) bound is versus the
 * TRUE sub-tree optimum B* (max utility itemset actually enumerated in the sub-tree),
 * and how much of that looseness the proposed bounds DUB1 / DUB2 remove.
 *
 * STANDALONE: depends on no other file. Run directly:
 *     java experiments/BoundQuality.java <dataset.txt> <minutil>
 *
 * Reports per dataset/threshold:
 *   - mean B* over su            (lower => su looser; this is the pain point quantified)
 *   - mean looseness su-B*, dub1-B*, dub2-B*
 *   - gap closed by DUB1, DUB2 = mean over nodes (su-DUB)/(su-B*)
 * Note: B* is the realized sub-tree max; it is exact when the sub-tree holds an HUI,
 *       otherwise a lower bound, making the reported "gap closed" CONSERVATIVE.
 * Writes results/bound_quality_<dataset>.csv
 */
public class BoundQuality {

    static int[] origOf; static int R; static long minutil;
    static final class PTx { long putil; int[] r; long[] u; PTx(long p,int[] r,long[] u){this.putil=p;this.r=r;this.u=u;} }

    long[] util,lu,su,U,sumA; boolean[] keep; long nodes;
    HashSet<String> huis=new HashSet<>();
    // accumulators
    long cntGt=0; double looseSu=0,looseD1=0,looseD2=0,closed1=0,closed2=0,tightSu=0; long n=0;

    BoundQuality(){util=new long[R];lu=new long[R];su=new long[R];U=new long[R];sumA=new long[R];keep=new boolean[R];}

    static List<PTx> projItems;
    static void load(String path) throws IOException {
        List<int[][]> raw=new ArrayList<>(); HashMap<Integer,Long> twu=new HashMap<>();
        BufferedReader br=new BufferedReader(new FileReader(path)); String line;
        while((line=br.readLine())!=null){line=line.trim();if(line.isEmpty())continue;
            String[] p=line.split(":");String[] it=p[0].trim().split("\\s+");String[] uu=p[2].trim().split("\\s+");
            int nn=it.length;int[] items=new int[nn];int[] utils=new int[nn];long tu=0;
            for(int i=0;i<nn;i++){items[i]=Integer.parseInt(it[i]);utils[i]=Integer.parseInt(uu[i]);tu+=utils[i];}
            raw.add(new int[][]{items,utils}); for(int i=0;i<nn;i++) twu.merge(items[i],tu,Long::sum);}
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

    long run(){int[] sec=new int[R];for(int i=0;i<R;i++)sec[i]=i;return search(new ArrayList<>(),merge(projItems),sec);}

    /** returns max utility over the sub-tree rooted at alpha (= B*(alpha)) */
    long search(ArrayList<Integer> alpha,List<PTx> proj,int[] secondary){
        nodes++;
        for(int z:secondary){util[z]=0;lu[z]=0;su[z]=0;}
        for(PTx t:proj){long tot=0;for(long x:t.u)tot+=x;long suffix=0;
            for(int k=t.r.length-1;k>=0;k--){int rk=t.r[k];long uu=t.u[k];
                util[rk]+=t.putil+uu;lu[rk]+=t.putil+tot;su[rk]+=t.putil+uu+suffix;suffix+=uu;}}
        long submax=0;
        for(int z:secondary){ if(util[z]>=minutil) record(alpha,z,util[z]); submax=Math.max(submax,util[z]); }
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
            if(projB.isEmpty())continue; projB=merge(projB);
            long[] b=bounds(projB);              // {su, dub1, dub2}
            alpha.add(z); long child=search(alpha,projB,toArr(sb)); alpha.remove(alpha.size()-1);
            submax=Math.max(submax,child);
            long suZ=b[0],d1=b[1],d2=b[2],bstar=child;
            n++; looseSu+=suZ-bstar; looseD1+=d1-bstar; looseD2+=d2-bstar;
            if(suZ>bstar){cntGt++; closed1+=(double)(suZ-d1)/(suZ-bstar); closed2+=(double)(suZ-d2)/(suZ-bstar);}
            if(suZ>0) tightSu+=(double)bstar/suZ;
        }
        return submax;
    }
    /** compute su, DUB1, DUB2 for the sub-tree of the node whose projection is 'proj' */
    long[] bounds(List<PTx> proj){
        long A=0; ArrayList<Integer> present=new ArrayList<>();
        for(PTx t:proj){A+=t.putil;for(int k=0;k<t.r.length;k++){int rk=t.r[k];
            if(U[rk]==0&&sumA[rk]==0)present.add(rk);U[rk]+=t.u[k];sumA[rk]+=t.putil;}}
        long sumU=0; for(int rk:present) sumU+=U[rk];
        long suV=A+sumU;
        long d1,d2;
        if(present.isEmpty()){d1=A;d2=A;}
        else{
            int d=present.size();long[] K=new long[d];
            for(int i=0;i<d;i++)K[i]=A-sumA[present.get(i)];
            Integer[] idx=new Integer[d];for(int i=0;i<d;i++)idx[i]=i;
            Arrays.sort(idx,(a,b)->Long.compare(K[a],K[b]));
            long best=0,pref=0;for(int t=0;t<d;t++){pref+=U[present.get(idx[t])];best=Math.max(best,pref-K[idx[t]]);}
            d1=A+Math.max(0,best);
            HashMap<Integer,Integer> pos=new HashMap<>();for(int i=0;i<d;i++)pos.put(present.get(i),i);
            long[][] CU=new long[d][d];
            for(PTx t:proj){int m=t.r.length;for(int x=0;x<m;x++){Integer a0=pos.get(t.r[x]);if(a0==null)continue;
                for(int y=0;y<m;y++){Integer b0=pos.get(t.r[y]);if(b0==null)continue;CU[a0][b0]+=t.u[y];}}}
            long best2=0;for(int w0=0;w0<d;w0++){long g=0;for(int w=0;w<d;w++) if(K[w]<=K[w0]) g+=CU[w0][w]; best2=Math.max(best2,g-K[w0]);}
            d2=A+Math.max(0,best2);
        }
        for(int rk:present){U[rk]=0;sumA[rk]=0;}
        return new long[]{suV,d1,d2};
    }
    void record(ArrayList<Integer> alpha,int z,long u){int[] items=new int[alpha.size()+1];
        for(int i=0;i<alpha.size();i++)items[i]=origOf[alpha.get(i)];items[alpha.size()]=origOf[z];Arrays.sort(items);
        StringBuilder sb=new StringBuilder();for(int x:items)sb.append(x).append(' ');sb.append('=').append(u);huis.add(sb.toString());}
    static int[] toArr(ArrayList<Integer> l){int[] a=new int[l.size()];for(int i=0;i<a.length;i++)a[i]=l.get(i);return a;}

    public static void main(String[] args) throws IOException {
        java.util.Locale.setDefault(java.util.Locale.US);
        if(args.length<2){System.out.println("usage: java BoundQuality.java <dataset> <minutil>");return;}
        minutil=Long.parseLong(args[1]); String base=new File(args[0]).getName().replaceAll("\\.[^.]*$","");
        load(args[0]);
        BoundQuality m=new BoundQuality(); long t0=System.nanoTime(); m.run(); long ms=(System.nanoTime()-t0)/1_000_000;
        long nn=Math.max(1,m.n), g=Math.max(1,m.cntGt);
        double bOverSu=m.tightSu/nn*100, c1=m.closed1/g*100, c2=m.closed2/g*100;
        System.out.printf("BoundQuality | %s minutil=%d nodes=%d time=%dms%n",base,minutil,m.n,ms);
        System.out.printf("  mean B* over su          = %.1f%%   (lower => su looser)%n",bOverSu);
        System.out.printf("  mean looseness  su-B*=%.0f  dub1-B*=%.0f  dub2-B*=%.0f%n",m.looseSu/nn,m.looseD1/nn,m.looseD2/nn);
        System.out.printf("  gap closed: DUB1=%.1f%%  DUB2=%.1f%%  (nodes su>B*: %d/%d)%n",c1,c2,m.cntGt,m.n);
        new File("results").mkdirs();
        try(PrintWriter pw=new PrintWriter(new FileWriter("results/bound_quality_"+base+".csv",true))){
            File f=new File("results/bound_quality_"+base+".csv");
            if(f.length()==0) pw.println("dataset,minutil,nodes,meanBstarOverSu%,meanLooseSu,meanLooseDub1,meanLooseDub2,gapClosedDub1%,gapClosedDub2%");
            pw.printf("%s,%d,%d,%.1f,%.0f,%.0f,%.0f,%.1f,%.1f%n",base,minutil,m.n,bOverSu,m.looseSu/nn,m.looseD1/nn,m.looseD2/nn,c1,c2);
        }
        System.out.println("appended -> results/bound_quality_"+base+".csv");
    }
}
