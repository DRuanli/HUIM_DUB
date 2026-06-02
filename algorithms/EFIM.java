import java.io.*;
import java.util.*;

/**
 * EFIM — baseline High-Utility Itemset Miner (Zida et al., KAIS 2017).
 * Bounds used for pruning: local utility (lu) for Secondary, sub-tree utility (su) for Primary.
 *
 * STANDALONE: depends on no other file. Run directly:
 *     java algorithms/EFIM.java <dataset.txt> <minutil>
 *
 * Prints: number of HUIs, candidates (search calls), projections, time(ms).
 * Optionally writes the HUI list to results/efim_<file>.txt when 3rd arg = save.
 */
public class EFIM {

    static int[] origOf; static int R; static long minutil;

    static final class PTx { long putil; int[] r; long[] u; PTx(long p, int[] r, long[] u){this.putil=p;this.r=r;this.u=u;} }

    long nSearch, nProj;
    HashSet<String> huis = new HashSet<>();
    long[] util, lu, su; boolean[] keep;

    EFIM(){ util=new long[R]; lu=new long[R]; su=new long[R]; keep=new boolean[R]; }

    static List<PTx> projItems;
    static void load(String path) throws IOException {
        List<int[][]> raw = new ArrayList<>();
        HashMap<Integer,Long> twu = new HashMap<>();
        BufferedReader br = new BufferedReader(new FileReader(path)); String line;
        while((line=br.readLine())!=null){
            line=line.trim(); if(line.isEmpty()) continue;
            String[] p=line.split(":"); String[] it=p[0].trim().split("\\s+"); String[] uu=p[2].trim().split("\\s+");
            int n=it.length; int[] items=new int[n]; int[] utils=new int[n]; long tu=0;
            for(int i=0;i<n;i++){items[i]=Integer.parseInt(it[i]);utils[i]=Integer.parseInt(uu[i]);tu+=utils[i];}
            raw.add(new int[][]{items,utils});
            for(int i=0;i<n;i++) twu.merge(items[i],tu,Long::sum);
        }
        br.close();
        List<Integer> sec=new ArrayList<>();
        for(Map.Entry<Integer,Long> e:twu.entrySet()) if(e.getValue()>=minutil) sec.add(e.getKey());
        sec.sort((a,b)->{int c=Long.compare(twu.get(a),twu.get(b));return c!=0?c:Integer.compare(a,b);});
        R=sec.size(); origOf=new int[R]; HashMap<Integer,Integer> rankOf=new HashMap<>();
        for(int rk=0;rk<R;rk++){origOf[rk]=sec.get(rk);rankOf.put(sec.get(rk),rk);}
        projItems=new ArrayList<>();
        for(int[][] t:raw){
            int[] items=t[0]; int[] utils=t[1]; ArrayList<long[]> row=new ArrayList<>();
            for(int i=0;i<items.length;i++){Integer rk=rankOf.get(items[i]); if(rk!=null) row.add(new long[]{rk,utils[i]});}
            if(row.isEmpty()) continue;
            row.sort((a,b)->Long.compare(a[0],b[0]));
            int m=row.size(); int[] rr=new int[m]; long[] uu=new long[m];
            for(int i=0;i<m;i++){rr[i]=(int)row.get(i)[0];uu[i]=row.get(i)[1];}
            projItems.add(new PTx(0,rr,uu));
        }
    }
    static List<PTx> merge(List<PTx> proj){
        HashMap<String,PTx> map=new HashMap<>();
        for(PTx t:proj){ String key=Arrays.toString(t.r); PTx ex=map.get(key);
            if(ex==null) map.put(key,new PTx(t.putil,t.r,t.u.clone()));
            else { ex.putil+=t.putil; for(int i=0;i<t.u.length;i++) ex.u[i]+=t.u[i]; } }
        return new ArrayList<>(map.values());
    }
    void run(){ int[] sec=new int[R]; for(int i=0;i<R;i++) sec[i]=i; search(new ArrayList<>(),merge(projItems),sec); }

    void search(ArrayList<Integer> alpha, List<PTx> proj, int[] secondary){
        nSearch++;
        for(int z:secondary){util[z]=0;lu[z]=0;su[z]=0;}
        for(PTx t:proj){
            long tot=0; for(long x:t.u) tot+=x; long suffix=0;
            for(int k=t.r.length-1;k>=0;k--){int rk=t.r[k];long uu=t.u[k];
                util[rk]+=t.putil+uu; lu[rk]+=t.putil+tot; su[rk]+=t.putil+uu+suffix; suffix+=uu;}
        }
        for(int z:secondary) if(util[z]>=minutil) record(alpha,z,util[z]);
        int S=secondary.length; long[] luL=new long[S],suL=new long[S];
        for(int i=0;i<S;i++){luL[i]=lu[secondary[i]];suL[i]=su[secondary[i]];}
        for(int i=0;i<S;i++){
            if(suL[i]<minutil) continue;
            int z=secondary[i]; ArrayList<Integer> sb=new ArrayList<>();
            for(int j=i+1;j<S;j++) if(luL[j]>=minutil) sb.add(secondary[j]);
            for(int rk:sb) keep[rk]=true;
            List<PTx> projB=new ArrayList<>();
            for(PTx t:proj){
                int pos=Arrays.binarySearch(t.r,z); if(pos<0) continue;
                long uz=t.u[pos]; int cnt=0;
                for(int k=pos+1;k<t.r.length;k++) if(keep[t.r[k]]) cnt++;
                int[] nr=new int[cnt]; long[] nu=new long[cnt]; int c=0;
                for(int k=pos+1;k<t.r.length;k++) if(keep[t.r[k]]){nr[c]=t.r[k];nu[c]=t.u[k];c++;}
                projB.add(new PTx(t.putil+uz,nr,nu));
            }
            for(int rk:sb) keep[rk]=false;
            if(projB.isEmpty()) continue;
            projB=merge(projB); nProj++;
            alpha.add(z); search(alpha,projB,toArr(sb)); alpha.remove(alpha.size()-1);
        }
    }
    void record(ArrayList<Integer> alpha,int z,long u){
        int[] items=new int[alpha.size()+1];
        for(int i=0;i<alpha.size();i++) items[i]=origOf[alpha.get(i)];
        items[alpha.size()]=origOf[z]; Arrays.sort(items);
        StringBuilder sb=new StringBuilder(); for(int x:items) sb.append(x).append(' ');
        sb.append('=').append(u); huis.add(sb.toString());
    }
    static int[] toArr(ArrayList<Integer> l){int[] a=new int[l.size()];for(int i=0;i<a.length;i++)a[i]=l.get(i);return a;}

    public static void main(String[] args) throws IOException {
        java.util.Locale.setDefault(java.util.Locale.US);
        if(args.length<2){System.out.println("usage: java EFIM.java <dataset> <minutil> [save]");return;}
        minutil=Long.parseLong(args[1]); load(args[0]);
        EFIM m=new EFIM(); long t0=System.nanoTime(); m.run(); long ms=(System.nanoTime()-t0)/1_000_000;
        System.out.printf("EFIM | dataset=%s minutil=%d | HUIs=%d candidates=%d projections=%d time=%dms%n",
                args[0], minutil, m.huis.size(), m.nSearch, m.nProj, ms);
        if(args.length>=3 && args[2].equals("save")){
            new File("results").mkdirs();
            String base=new File(args[0]).getName().replaceAll("\\.[^.]*$","");
            try(PrintWriter pw=new PrintWriter("results/efim_"+base+"_"+minutil+".txt")){
                List<String> out=new ArrayList<>(m.huis); Collections.sort(out);
                for(String s:out) pw.println(s);
            }
            System.out.println("saved -> results/efim_"+base+"_"+minutil+".txt");
        }
    }
}
