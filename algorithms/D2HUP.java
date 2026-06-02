import java.io.*;
import java.util.*;

/**
 * d2HUP — Direct Discovery of High Utility Patterns (Liu, Wang, Fung, ICDM 2012;
 * TKDE 2016 "Mining High Utility Patterns in One Phase without Generating Candidates").
 *
 * Faithful to the paper's CORE:
 *  - Prefix-extension tree: itemset Y is a prefix extension of suffix X if Y=W∪X, W≺X (Def 6).
 *    Children of a node prepend items listed BEFORE the node's item in the ordering Ω.
 *  - Imposed ordering Ω = items in DESCENDING TWU  (paper: descending uBitem; uBitem(i,{})=TWU(i)).
 *  - Upper bound uBfpe(X) = Σ_{t∈TS(X)} u(fpe(X,t),t) ≥ u(Y) ∀ prefix-ext Y of X   (Theorem 1),
 *    where fpe(X,t)=X ∪ {items of t listed before X}.  Prune subtree if uBfpe < minUtil.
 *  - Relevance / recursive irrelevant-item filtering: item i≺X is irrelevant if
 *    uBitem(i,X)=Σ_{t∈TS({i}∪X)} u(fpe(X,t),t) < minUtil (Cor 2); excluding it tightens the
 *    bound, applied recursively to a fixpoint (Cor 3).
 *  - CAUL = per-transaction utility lists + summary table (s,u,uBitem,uBfpe), realized here
 *    by pseudo-projection.
 *
 * NOT implemented (efficiency enhancements, not part of the defining bound; output is
 * unaffected): the lookahead closure/singleton early-output (Thm 4/5) and the materialized-
 * vs-pseudo CAUL space-time tradeoff. The HUI set returned is exact (asserted == EFIM).
 *
 * Run:  java algorithms/D2HUP.java <dataset> <minutil>
 * "candidates" = prefix-extension tree nodes explored (children created), comparable in spirit
 * to EFIM's projection nodes (both are pattern-growth nodes).
 */
public class D2HUP {

    static int[] origOf; static int R; static long minutil;
    static int[] omegaPos;                       // rank by TWU descending; omegaPos[rank]=position
    static long nodes = 0;                        // prefix-extension nodes explored
    static HashSet<String> huis = new HashSet<>();

    // a projected transaction at suffix X: base = u(X,t); items eligible (omegaPos < mo) as (rank,util) asc by omegaPos
    static final class E { long base; int[] r; long[] u; E(long b,int[] r,long[] u){base=b;this.r=r;this.u=u;} }

    public static void main(String[] args) throws IOException {
        java.util.Locale.setDefault(java.util.Locale.US);
        if (args.length < 2) { System.out.println("usage: java D2HUP.java <dataset> <minutil>"); return; }
        minutil = Long.parseLong(args[1]);
        List<int[][]> raw = new ArrayList<>(); HashMap<Integer,Long> twu = new HashMap<>();
        BufferedReader br = new BufferedReader(new FileReader(args[0])); String line;
        while ((line = br.readLine()) != null) { line = line.trim(); if (line.isEmpty()) continue;
            String[] p = line.split(":"); String[] it = p[0].trim().split("\\s+"); String[] uu = p[2].trim().split("\\s+");
            int n = it.length; int[] items = new int[n]; int[] utils = new int[n]; long tu = 0;
            for (int i = 0; i < n; i++) { items[i] = Integer.parseInt(it[i]); utils[i] = Integer.parseInt(uu[i]); tu += utils[i]; }
            raw.add(new int[][]{items, utils}); for (int i = 0; i < n; i++) twu.merge(items[i], tu, Long::sum); }
        br.close();
        // keep items with TWU >= minutil; Ω = descending TWU
        List<Integer> keep = new ArrayList<>();
        for (Map.Entry<Integer,Long> e : twu.entrySet()) if (e.getValue() >= minutil) keep.add(e.getKey());
        keep.sort((a, b) -> { int c = Long.compare(twu.get(b), twu.get(a)); return c != 0 ? c : Integer.compare(a, b); }); // desc TWU
        R = keep.size(); origOf = new int[R]; omegaPos = new int[R]; HashMap<Integer,Integer> rankOf = new HashMap<>();
        for (int i = 0; i < R; i++) { origOf[i] = keep.get(i); rankOf.put(keep.get(i), i); omegaPos[i] = i; } // rank==omegaPos here

        // root projection: X={}, base=0, all kept items per transaction, sorted by omegaPos asc
        List<E> root = new ArrayList<>();
        for (int[][] t : raw) {
            int[] items = t[0]; int[] utils = t[1]; ArrayList<long[]> row = new ArrayList<>();
            for (int i = 0; i < items.length; i++) { Integer rk = rankOf.get(items[i]); if (rk != null) row.add(new long[]{rk, utils[i]}); }
            if (row.isEmpty()) continue;
            row.sort((a, b) -> Long.compare(a[0], b[0]));    // omegaPos asc
            int m = row.size(); int[] rr = new int[m]; long[] uu = new long[m];
            for (int i = 0; i < m; i++) { rr[i] = (int) row.get(i)[0]; uu[i] = row.get(i)[1]; }
            root.add(new E(0, rr, uu));
        }
        long t0 = System.nanoTime();
        // suffix X represented by its item ranks (for output); mo = omegaPos threshold (eligible < mo) = R at root
        search(new int[0], root, R);
        long ms = (System.nanoTime() - t0) / 1_000_000;
        System.out.printf("d2HUP | dataset=%s minutil=%d | HUIs=%d candidates(prefix-ext nodes)=%d time=%dms%n",
                args[0], minutil, huis.size(), nodes, ms);
    }

    // X = suffix item ranks (ascending omegaPos); proj = projected transactions; mo = eligibility threshold
    static void search(int[] X, List<E> proj, int mo) {
        // candidate items = those with omegaPos < mo appearing in proj
        // 1) recursive irrelevant-item filtering by uBitem (Cor 2/3)
        boolean[] relevant = new boolean[mo];
        boolean[] seen = new boolean[mo];
        for (E e : proj) for (int rk : e.r) if (rk < mo) { seen[rk] = true; relevant[rk] = true; }
        while (true) {
            long[] uBitem = new long[mo];
            for (E e : proj) {
                long fpe = e.base;                          // u(fpe(X,t),t) over currently-relevant eligible items
                for (int k = 0; k < e.r.length; k++) if (relevant[e.r[k]]) fpe += e.u[k];
                for (int k = 0; k < e.r.length; k++) { int rk = e.r[k]; if (relevant[rk]) uBitem[rk] += fpe; }
            }
            boolean changed = false;
            for (int rk = 0; rk < mo; rk++) if (relevant[rk] && uBitem[rk] < minutil) { relevant[rk] = false; changed = true; }
            if (!changed) break;
        }
        // 2) compute u({i}∪X) and uBfpe({i}∪X) with filtered lists
        long[] uIX = new long[mo]; long[] uBfpe = new long[mo];
        for (E e : proj) {
            long pref = e.base;                              // prefix-inclusive sum over relevant eligible items asc
            for (int k = 0; k < e.r.length; k++) {
                int rk = e.r[k]; if (!relevant[rk]) continue;
                pref += e.u[k];                              // now includes item rk
                uIX[rk]   += e.base + e.u[k];                // u({i}∪X): base + u(i,t)
                uBfpe[rk] += pref;                           // uBfpe({i}∪X): base + Σ_{j≼i} u(j,t)
            }
        }
        // 3) for each relevant item (process to preserve prefix-ext tree: any order yields full set)
        for (int i = 0; i < mo; i++) {
            if (!relevant[i]) continue;
            if (uIX[i] >= minutil) record(X, i, uIX[i]);     // output {i}∪X
            if (uBfpe[i] >= minutil) {                       // worth growing: create child node
                nodes++;
                // child projection: entries containing i; base'=base+u(i,t); list'=items with omegaPos<omegaPos[i] & relevant
                List<E> child = new ArrayList<>();
                for (E e : proj) {
                    int posI = -1; for (int k = 0; k < e.r.length; k++) if (e.r[k] == i) { posI = k; break; }
                    if (posI < 0) continue;
                    long base2 = e.base + e.u[posI];
                    int cnt = 0; for (int k = 0; k < e.r.length; k++) { int rk = e.r[k]; if (rk < i && relevant[rk]) cnt++; }
                    int[] rr = new int[cnt]; long[] uu = new long[cnt]; int c = 0;
                    for (int k = 0; k < e.r.length; k++) { int rk = e.r[k]; if (rk < i && relevant[rk]) { rr[c] = rk; uu[c] = e.u[k]; c++; } }
                    child.add(new E(base2, rr, uu));
                }
                int[] X2 = new int[X.length + 1]; X2[0] = i; System.arraycopy(X, 0, X2, 1, X.length); // prepend i (min omega)
                search(X2, child, i);                        // new threshold = omegaPos[i] = i
            }
        }
    }

    static void record(int[] X, int i, long util) {
        int[] items = new int[X.length + 1];
        for (int k = 0; k < X.length; k++) items[k] = origOf[X[k]];
        items[X.length] = origOf[i]; Arrays.sort(items);
        StringBuilder sb = new StringBuilder(); for (int x : items) sb.append(x).append(' ');
        sb.append('=').append(util); huis.add(sb.toString());
    }
}
