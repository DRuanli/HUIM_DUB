import java.io.*;
import java.util.*;

/**
 * FHM (Fournier-Viger et al., ISMIS 2014) — HUI-Miner + EUCS / EUCP co-occurrence pruning.
 * Same reu bound as HUI-Miner, PLUS: skip a utility-list join {x,y} when the pair's
 * estimated utility co-occurrence TWU(x,y) < minutil (EUCP), avoiding wasted joins.
 *
 * STANDALONE: depends on no other file. Run directly:
 *     java algorithms/FHM.java <dataset.txt> <minutil>
 *
 * Output (HUI set) is directly comparable to EFIM / HUI-Miner.
 * "candidates" = utility-lists constructed; "eucp_pruned" = joins skipped by EUCS.
 */
public class FHM {

    static int[] origOf; static int R; static long minutil;
    static long candidates = 0, eucpPruned = 0;
    static HashSet<String> huis = new HashSet<>();
    static long[][] EUCS;                         // pairwise TWU over ranks (dense triangular via 2D)

    static final class UL {
        int item; int[] tid; long[] iutil; long[] rutil; long sumI, sumR;
        UL(int item, int[] tid, long[] iutil, long[] rutil) {
            this.item = item; this.tid = tid; this.iutil = iutil; this.rutil = rutil;
            for (long x : iutil) sumI += x; for (long x : rutil) sumR += x;
        }
    }

    public static void main(String[] args) throws IOException {
        java.util.Locale.setDefault(java.util.Locale.US);
        if (args.length < 2) { System.out.println("usage: java FHM.java <dataset> <minutil>"); return; }
        minutil = Long.parseLong(args[1]);
        List<int[][]> raw = new ArrayList<>(); HashMap<Integer,Long> twu = new HashMap<>();
        BufferedReader br = new BufferedReader(new FileReader(args[0])); String line;
        while ((line = br.readLine()) != null) { line = line.trim(); if (line.isEmpty()) continue;
            String[] p = line.split(":"); String[] it = p[0].trim().split("\\s+"); String[] uu = p[2].trim().split("\\s+");
            int n = it.length; int[] items = new int[n]; int[] utils = new int[n]; long tu = 0;
            for (int i = 0; i < n; i++) { items[i] = Integer.parseInt(it[i]); utils[i] = Integer.parseInt(uu[i]); tu += utils[i]; }
            raw.add(new int[][]{items, utils}); for (int i = 0; i < n; i++) twu.merge(items[i], tu, Long::sum); }
        br.close();
        List<Integer> sec = new ArrayList<>();
        for (Map.Entry<Integer,Long> e : twu.entrySet()) if (e.getValue() >= minutil) sec.add(e.getKey());
        sec.sort((a, b) -> { int c = Long.compare(twu.get(a), twu.get(b)); return c != 0 ? c : Integer.compare(a, b); });
        R = sec.size(); origOf = new int[R]; HashMap<Integer,Integer> rankOf = new HashMap<>();
        for (int rk = 0; rk < R; rk++) { origOf[rk] = sec.get(rk); rankOf.put(sec.get(rk), rk); }

        // EUCS (pairwise TWU over kept items) + initial utility-lists, single scan
        EUCS = new long[R][R];
        ArrayList<ArrayList<int[]>> tmpT = new ArrayList<>(); for (int i = 0; i < R; i++) tmpT.add(new ArrayList<>());
        int tid = 0;
        for (int[][] t : raw) {
            int[] items = t[0]; int[] utils = t[1]; long tu = 0;
            ArrayList<long[]> row = new ArrayList<>();
            for (int i = 0; i < items.length; i++) { Integer rk = rankOf.get(items[i]); if (rk != null) { row.add(new long[]{rk, utils[i]}); tu += utils[i]; } }
            if (row.isEmpty()) { tid++; continue; }
            row.sort((a, b) -> Long.compare(a[0], b[0]));
            // EUCS: every pair in this (revised) transaction gets += TU(revised)
            // (FHM uses the transaction utility of the revised transaction)
            for (int x = 0; x < row.size(); x++)
                for (int y = x + 1; y < row.size(); y++)
                    EUCS[(int) row.get(x)[0]][(int) row.get(y)[0]] += tu;
            long suffix = 0; long[] ru = new long[row.size()];
            for (int k = row.size() - 1; k >= 0; k--) { ru[k] = suffix; suffix += row.get(k)[1]; }
            for (int k = 0; k < row.size(); k++) tmpT.get((int) row.get(k)[0]).add(new int[]{tid, (int) row.get(k)[1], (int) ru[k]});
            tid++;
        }
        long t0 = System.nanoTime();
        ArrayList<UL> singles = new ArrayList<>();
        for (int rk = 0; rk < R; rk++) {
            ArrayList<int[]> es = tmpT.get(rk); int m = es.size();
            int[] tids = new int[m]; long[] iu = new long[m]; long[] ru = new long[m];
            for (int i = 0; i < m; i++) { tids[i] = es.get(i)[0]; iu[i] = es.get(i)[1]; ru[i] = es.get(i)[2]; }
            singles.add(new UL(rk, tids, iu, ru));
        }
        search(new ArrayList<>(), null, singles);
        long ms = (System.nanoTime() - t0) / 1_000_000;
        System.out.printf("FHM | dataset=%s minutil=%d | HUIs=%d candidates(utility-lists)=%d eucp_pruned=%d time=%dms%n",
                args[0], minutil, huis.size(), candidates, eucpPruned, ms);
    }

    static void search(ArrayList<Integer> P, UL pUL, ArrayList<UL> exts) {
        for (int i = 0; i < exts.size(); i++) {
            UL X = exts.get(i);
            if (X.sumI >= minutil) record(P, X.item, X.sumI);
            if (X.sumI + X.sumR >= minutil) {
                ArrayList<UL> newExts = new ArrayList<>();
                for (int j = i + 1; j < exts.size(); j++) {
                    UL Y = exts.get(j);
                    int a = Math.min(X.item, Y.item), b = Math.max(X.item, Y.item);
                    if (EUCS[a][b] < minutil) { eucpPruned++; continue; }     // EUCP prune
                    UL xy = construct(pUL, X, Y); candidates++;
                    if (xy.tid.length > 0) newExts.add(xy);
                }
                P.add(X.item); search(P, X, newExts); P.remove(P.size() - 1);
            }
        }
    }
    static UL construct(UL pUL, UL X, UL Y) {
        ArrayList<int[]> elems = new ArrayList<>(); int a = 0, b = 0, c = 0;
        while (a < X.tid.length && b < Y.tid.length) {
            if (X.tid[a] == Y.tid[b]) {
                int t = X.tid[a]; long pIu = 0;
                if (pUL != null) { while (c < pUL.tid.length && pUL.tid[c] < t) c++;
                    if (c < pUL.tid.length && pUL.tid[c] == t) pIu = pUL.iutil[c]; }
                elems.add(new int[]{t, (int) (X.iutil[a] + Y.iutil[b] - pIu), (int) Y.rutil[b]});
                a++; b++;
            } else if (X.tid[a] < Y.tid[b]) a++; else b++;
        }
        int m = elems.size(); int[] tids = new int[m]; long[] iu = new long[m]; long[] ru = new long[m];
        for (int i = 0; i < m; i++) { tids[i] = elems.get(i)[0]; iu[i] = elems.get(i)[1]; ru[i] = elems.get(i)[2]; }
        return new UL(Y.item, tids, iu, ru);
    }
    static void record(ArrayList<Integer> P, int last, long u) {
        int[] items = new int[P.size() + 1];
        for (int i = 0; i < P.size(); i++) items[i] = origOf[P.get(i)];
        items[P.size()] = origOf[last]; Arrays.sort(items);
        StringBuilder sb = new StringBuilder(); for (int x : items) sb.append(x).append(' ');
        sb.append('=').append(u); huis.add(sb.toString());
    }
}
