import java.io.*;
import java.util.*;

/**
 * RunAll — UNIFIED experiment runner. For each (dataset, minutil) it runs the engine
 * in several gate modes and emits ONE master CSV row with every Java-side metric:
 *
 *   - EFIM / DUB1 / DUB2 / DUB2+clique :  nodes, projections, projElems, time(ms), node-cut%
 *   - bound quality (computed during the EFIM run, on the same projections):
 *       engineBstar/su%, mean loose(su,dub1,dub2), gap-closed(dub1,dub2)%
 *       NB: "engineBstar" = max utility over su-explored branches (an UNDER-estimate of
 *       the true sub-tree optimum; the exact B*=val(IP) is measured separately by the
 *       Python analysis/ scripts). It is the implementation-independent looseness proxy.
 *   - EUCP vs DUB2 distinctness (P3): eucp_nodecut%, dub2_nodecut%, both_nodecut%,
 *       dub2_only_vs_eucp (nodes DUB2 prunes that EUCP cannot reach along the whole path)
 *
 * All modes assert IDENTICAL HUI sets. Everything shares the same projection engine, so
 * this replaces CompareAlgorithms + BoundQuality + GateComparison + the self-compare in
 * DUBMinerFast/Clique with a single run (much less recomputation).
 *
 * Does NOT cover the LP/IP/cut measurements (analysis/*.py) — those need an LP solver
 * and are intentionally separate.
 *
 * Usage:
 *   java experiments/RunAll.java <dataset> <minutil1[,minutil2,...]>
 *   java experiments/RunAll.java <dataset>            # uses built-in default thresholds
 * Output: results/master_<dataset>.csv   (header written once; rows appended)
 *         log/master_<dataset>.log       (human-readable summary per threshold)
 */
public class RunAll {

    static int[] origOf; static int R; static long minutil;
    static final int EFIM=0, DUB1=1, DUB2=2, CLIQUE=3;
    static long[][] PAIRUB;
    static final class PTx { long putil; int[] r; long[] u; PTx(long p,int[] r,long[] u){this.putil=p;this.r=r;this.u=u;} }

    // per-run state
    int mode; long nSearch,nProj,projElems,itemGateDrops;
    long eucpDrop, dub2OnlyVsEucp;     // only used in special EUCP run
    HashSet<String> huis=new HashSet<>();
    long[] util,lu,su,U,sumA,gArr; boolean[] keep;
    // bound-quality accumulators (filled during EFIM run)
    long bqN, bqCntGt; double bqTightSu, bqLooseSu, bqLooseD1, bqLooseD2, bqClosed1, bqClosed2;

    RunAll(int mode){this.mode=mode;util=new long[R];lu=new long[R];su=new long[R];U=new long[R];sumA=new long[R];gArr=new long[R];keep=new boolean[R];}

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
        PAIRUB=new long[R][R]; projItems=new ArrayList<>();
        for(int[][] t:raw){int[] items=t[0];int[] utils=t[1];ArrayList<long[]> row=new ArrayList<>();long tu=0;
            for(int i=0;i<items.length;i++){Integer rk=rankOf.get(items[i]);if(rk!=null){row.add(new long[]{rk,utils[i]});tu+=utils[i];}}
            if(row.isEmpty())continue; row.sort((a,b)->Long.compare(a[0],b[0]));
            for(int x=0;x<row.size();x++)for(int y=x+1;y<row.size();y++)PAIRUB[(int)row.get(x)[0]][(int)row.get(y)[0]]+=tu;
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

    boolean eucpMode=false;     // toggle for the dedicated EUCP-vs-DUB2 run

    long bound(List<PTx> proj){    // DUB2 single-pass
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
                int p=0;while(p<m){long Kv=packed[p]>>>12;int q=p;
                    while(q+1<m&&(packed[q+1]>>>12)==Kv)q++;long prefEnd=pref[q];
                    for(int s=p;s<=q;s++)gArr[rr[(int)(packed[s]&0xFFF)]]+=prefEnd;p=q+1;}}
            long best=0;for(int rk:present){long Kw=A-sumA[rk];best=Math.max(best,gArr[rk]-Kw);}
            result=A+Math.max(0,best);for(int rk:present)gArr[rk]=0;
        }
        for(int rk:present){U[rk]=0;sumA[rk]=0;}return result;
    }
    long boundDUB1(List<PTx> proj){
        long A=0;ArrayList<Integer> present=new ArrayList<>();
        for(PTx t:proj){A+=t.putil;for(int k=0;k<t.r.length;k++){int rk=t.r[k];
            if(U[rk]==0&&sumA[rk]==0)present.add(rk);U[rk]+=t.u[k];sumA[rk]+=t.putil;}}
        long result;
        if(present.isEmpty())result=A;
        else{int d=present.size();long[] K=new long[d];Integer[] idx=new Integer[d];
            for(int i=0;i<d;i++){K[i]=A-sumA[present.get(i)];idx[i]=i;}
            Arrays.sort(idx,(a,b)->Long.compare(K[a],K[b]));
            long best=0,pref=0;for(int t=0;t<d;t++){pref+=U[present.get(idx[t])];best=Math.max(best,pref-K[idx[t]]);}
            result=A+Math.max(0,best);}
        for(int rk:present){U[rk]=0;sumA[rk]=0;}return result;
    }
    long[] boundsSuDub(List<PTx> proj){
        long A=0;ArrayList<Integer> present=new ArrayList<>();
        for(PTx t:proj){A+=t.putil;for(int k=0;k<t.r.length;k++){int rk=t.r[k];
            if(U[rk]==0&&sumA[rk]==0)present.add(rk);U[rk]+=t.u[k];sumA[rk]+=t.putil;}}
        long sumU=0;for(int rk:present)sumU+=U[rk];long suV=A+sumU;
        long d1,d2;
        if(present.isEmpty()){d1=A;d2=A;}
        else{int d=present.size();long[] K=new long[d];Integer[] idx=new Integer[d];
            for(int i=0;i<d;i++){K[i]=A-sumA[present.get(i)];idx[i]=i;}
            Arrays.sort(idx,(a,b)->Long.compare(K[a],K[b]));
            long best=0,pref=0;for(int t=0;t<d;t++){pref+=U[present.get(idx[t])];best=Math.max(best,pref-K[idx[t]]);}
            d1=A+Math.max(0,best);
            HashMap<Integer,Integer> pos=new HashMap<>();for(int i=0;i<d;i++)pos.put(present.get(i),i);
            long[][] CU=new long[d][d];
            for(PTx t:proj){int m=t.r.length;for(int x=0;x<m;x++){Integer a0=pos.get(t.r[x]);if(a0==null)continue;
                for(int y=0;y<m;y++){Integer b0=pos.get(t.r[y]);if(b0==null)continue;CU[a0][b0]+=t.u[y];}}}
            long best2=0;for(int w0=0;w0<d;w0++){long g=0;for(int w=0;w<d;w++)if(K[w]<=K[w0])g+=CU[w0][w];best2=Math.max(best2,g-K[w0]);}
            d2=A+Math.max(0,best2);}
        for(int rk:present){U[rk]=0;sumA[rk]=0;}return new long[]{suV,d1,d2};
    }
    long cliqueBound(List<PTx> proj){
        long A=0;ArrayList<Integer> present=new ArrayList<>();
        for(PTx t:proj){A+=t.putil;for(int k=0;k<t.r.length;k++){int rk=t.r[k];
            if(U[rk]==0&&sumA[rk]==0)present.add(rk);U[rk]+=t.u[k];sumA[rk]+=t.putil;}}
        int d=present.size();long result;
        if(d==0)result=A;
        else{boolean[] used=new boolean[d];Integer[] ord=new Integer[d];for(int i=0;i<d;i++)ord[i]=i;
            Arrays.sort(ord,(x,y)->Long.compare(U[present.get(y)],U[present.get(x)]));
            long sum=0;
            for(int ii=0;ii<d;ii++){int i=ord[ii];if(used[i])continue;used[i]=true;long mx=U[present.get(i)];
                ArrayList<Integer> cl=new ArrayList<>();cl.add(i);
                for(int jj=0;jj<d;jj++){int j=ord[jj];if(used[j])continue;boolean ac=true;
                    for(int cm:cl){if(!conflict(present.get(cm),present.get(j))){ac=false;break;}}
                    if(ac){used[j]=true;cl.add(j);mx=Math.max(mx,U[present.get(j)]);}}
                sum+=mx;}
            result=A+sum;}
        for(int rk:present){U[rk]=0;sumA[rk]=0;}return result;
    }
    void record(ArrayList<Integer> alpha,int z,long u){int[] items=new int[alpha.size()+1];
        for(int i=0;i<alpha.size();i++)items[i]=origOf[alpha.get(i)];items[alpha.size()]=origOf[z];Arrays.sort(items);
        StringBuilder sb=new StringBuilder();for(int x:items)sb.append(x).append(' ');sb.append('=').append(u);huis.add(sb.toString());}
    static int[] toArr(ArrayList<Integer> l){int[] a=new int[l.size()];for(int i=0;i<a.length;i++)a[i]=l.get(i);return a;}

    // clean recursion (push/pop alpha correctly)
    void run2(){int[] sec=new int[R];for(int i=0;i<R;i++)sec[i]=i;search2(new ArrayList<>(),merge(projItems),sec,-1,true);}
    long search2(ArrayList<Integer> alpha,List<PTx> proj,int[] secondary,int parentLast,boolean pathClean){
        nSearch++;
        for(int z:secondary){util[z]=0;lu[z]=0;su[z]=0;}
        for(PTx t:proj){long tot=0;for(long x:t.u)tot+=x;long suffix=0;
            for(int k=t.r.length-1;k>=0;k--){int rk=t.r[k];long uu=t.u[k];
                util[rk]+=t.putil+uu;lu[rk]+=t.putil+tot;su[rk]+=t.putil+uu+suffix;suffix+=uu;}}
        long submax=0;
        for(int z:secondary){ if(util[z]>=minutil) record(alpha,z,util[z]); submax=Math.max(submax,util[z]); }
        int S=secondary.length;long[] luL=new long[S],suL=new long[S];
        for(int i=0;i<S;i++){luL[i]=lu[secondary[i]];suL[i]=su[secondary[i]];}
        for(int i=0;i<S;i++){
            if(suL[i]<minutil)continue;int z=secondary[i];
            ArrayList<Integer> sb=new ArrayList<>();
            for(int j=i+1;j<S;j++) if(luL[j]>=minutil){
                int w=secondary[j];
                if((mode==CLIQUE||eucpMode)&&conflict(z,w)){ if(eucpMode)eucpDrop++; else itemGateDrops++; continue; }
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
            if(projB.isEmpty())continue; projB=merge(projB); nProj++;
            for(PTx t:projB) projElems+=t.r.length;
            boolean childClean = pathClean && (parentLast<0 || pairUB(parentLast,z)>=minutil);
            if(mode==EFIM){
                long[] q=boundsSuDub(projB);
                alpha.add(z); long child=search2(alpha,projB,toArr(sb),z,childClean); alpha.remove(alpha.size()-1);
                submax=Math.max(submax,child);
                long suZ=q[0],d1=q[1],d2=q[2],bstar=child;
                bqN++; bqLooseSu+=suZ-bstar; bqLooseD1+=d1-bstar; bqLooseD2+=d2-bstar;
                if(suZ>bstar){bqCntGt++; bqClosed1+=(double)(suZ-d1)/(suZ-bstar); bqClosed2+=(double)(suZ-d2)/(suZ-bstar);}
                if(suZ>0) bqTightSu+=(double)bstar/suZ;
                continue;
            }
            long b;
            if(mode==DUB1) b=boundDUB1(projB);
            else { b=bound(projB); if(mode==CLIQUE){ long bc=cliqueBound(projB); if(bc<b)b=bc; } }
            if(eucpMode){ if(b<minutil){ if(childClean) dub2OnlyVsEucp++; continue; } }
            else { if(b<minutil) continue; }
            alpha.add(z); long child=search2(alpha,projB,toArr(sb),z,childClean); alpha.remove(alpha.size()-1);
            submax=Math.max(submax,child);
        }
        return submax;
    }

    static final long[] defThresh(String base){
        if(base.startsWith("chess")) return new long[]{620000,580000,540000};
        if(base.startsWith("mushroom")) return new long[]{420000,380000,345000};
        if(base.startsWith("retail")) return new long[]{150000,119287,85000};
        if(base.startsWith("foodmart")) return new long[]{20000,10000,6000};
        if(base.startsWith("BMS")) return new long[]{2169148};
        return new long[]{0};
    }

    public static void main(String[] args) throws IOException {
        java.util.Locale.setDefault(java.util.Locale.US);
        if(args.length<1){System.out.println("usage: java RunAll.java <dataset> [mu1,mu2,...]");return;}
        String path=args[0]; String base=new File(path).getName().replaceAll("\\.[^.]*$","");
        long[] mus;
        if(args.length>=2){String[] s=args[1].split(",");mus=new long[s.length];for(int i=0;i<s.length;i++)mus[i]=Long.parseLong(s[i].trim());}
        else mus=defThresh(base);
        new File("results").mkdirs(); new File("log").mkdirs();
        String csvPath="results/master_"+base+".csv";
        boolean headerNeeded=!new File(csvPath).exists() || new File(csvPath).length()==0;
        PrintWriter csv=new PrintWriter(new FileWriter(csvPath,true));
        PrintWriter log=new PrintWriter(new FileWriter("log/master_"+base+".log",true));
        if(headerNeeded) csv.println("dataset,minutil,HUIs,"
            +"efim_nodes,dub1_nodes,dub2_nodes,clique_nodes,"
            +"dub1_cut%,dub2_cut%,clique_cut%,"
            +"efim_projElems,dub2_projElems,clique_projElems,"
            +"efim_ms,dub1_ms,dub2_ms,clique_ms,"
            +"engineBstarOverSu%,meanLooseSu,meanLooseDub1,meanLooseDub2,gapClosedDub1%,gapClosedDub2%,"
            +"eucp_drops,dub2_only_vs_eucp");
        for(long mu:mus){
            minutil=mu; load(path);
            // EFIM (also fills bound-quality)
            RunAll[] box=new RunAll[1];
            long efimMs=timedRun2(EFIM,false,box); RunAll efim=box[0];
            long dub1Ms=timedRun2(DUB1,false,box); RunAll dub1=box[0];
            long dub2Ms=timedRun2(DUB2,false,box); RunAll dub2=box[0];
            long clqMs =timedRun2(CLIQUE,false,box); RunAll clq=box[0];
            RunAll eucp=new RunAll(DUB2); eucp.eucpMode=true; eucp.run2();
            // validate identical HUIs
            if(!efim.huis.equals(dub1.huis)||!efim.huis.equals(dub2.huis)||!efim.huis.equals(clq.huis))
                throw new RuntimeException("HUI MISMATCH at mu="+mu);
            long base0=efim.nSearch;
            double d1cut=100.0*(base0-dub1.nSearch)/base0, d2cut=100.0*(base0-dub2.nSearch)/base0, clcut=100.0*(base0-clq.nSearch)/base0;
            double bOverSu = efim.bqN>0? efim.bqTightSu/efim.bqN*100:0;
            double nn=Math.max(1,efim.bqN);
            double c1= efim.bqCntGt>0? efim.bqClosed1/efim.bqCntGt*100:0;
            double c2= efim.bqCntGt>0? efim.bqClosed2/efim.bqCntGt*100:0;
            csv.printf("%s,%d,%d,%d,%d,%d,%d,%.1f,%.1f,%.1f,%d,%d,%d,%d,%d,%d,%d,%.1f,%.0f,%.0f,%.0f,%.1f,%.1f,%d,%d%n",
                base,mu,efim.huis.size(),
                efim.nSearch,dub1.nSearch,dub2.nSearch,clq.nSearch,
                d1cut,d2cut,clcut,
                efim.projElems,dub2.projElems,clq.projElems,
                efimMs,dub1Ms,dub2Ms,clqMs,
                bOverSu, efim.bqLooseSu/nn, efim.bqLooseD1/nn, efim.bqLooseD2/nn, c1, c2,
                eucp.eucpDrop, eucp.dub2OnlyVsEucp);
            csv.flush();
            String line=String.format("mu=%d HUIs=%d | cut%% dub1=%.1f dub2=%.1f clique=%.1f | ms efim=%d dub2=%d clique=%d | B*/su=%.1f%% gapClosed dub2=%.1f%% | projElems efim=%d clique=%d | dub2_only_vs_eucp=%d",
                mu,efim.huis.size(),d1cut,d2cut,clcut,efimMs,dub2Ms,clqMs,bOverSu,c2,efim.projElems,clq.projElems,eucp.dub2OnlyVsEucp);
            log.println(line); log.flush(); System.out.println(line);
        }
        csv.close(); log.close();
        System.out.println("wrote "+csvPath+" and log/master_"+base+".log");
    }
    static long timedRun2(int mode, boolean eucp, RunAll[] out){
        RunAll m=new RunAll(mode); m.eucpMode=eucp;
        long t0=System.nanoTime(); m.run2(); long ms=(System.nanoTime()-t0)/1_000_000;
        out[0]=m; return ms;
    }
}
