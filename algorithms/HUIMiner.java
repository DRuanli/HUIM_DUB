import java.io.*;
import java.util.*;

/**
 * HUI-Miner (Liu & Qu, CIKM 2012) — utility-list baseline.
 * Pruning bound = remaining-utility (sum iutil + sum rutil) >= minutil  (the reu bound).
 *
 * STANDALONE: depends on no other file. Run directly:
 *     java algorithms/HUIMiner.java <dataset.txt> <minutil>
 *
 * Faithful to the paper: items in TWU-ascending order; per-item utility-lists of
 * (tid, iutil, rutil); recursive construction by utility-list joins; prune a prefix
 * when sum(iutil)+sum(rutil) < minutil. "candidates" = utility-lists constructed.
 * Output (HUI set) is directly comparable to EFIM.
 */
public class HUIMiner {

    static int[] origOf; static int R; static long minutil;
    static long candidates = 0;             // utility-lists constructed
    static HashSet<String> huis = new HashSet<>();

    static final class UL {
        int item;                            // rank of the (last) item this list represents
        int[] tid; long[] iutil; long[] rutil;
        long sumI, sumR;
        UL(int item, int[] tid, long[] iutil, long[] rutil) {
            this.item = item; this.tid = tid; this.iutil = iutil; this.rutil = rutil;
            for (long x : iutil) sumI += x; for (long x : rutil) sumR += x;
        }
    }

    public static void main(String[] args) throws IOException {
        java.util.Locale.setDefault(java.util.Locale.US);
        if (args.length < 2) { System.out.println("usage: java HUIMiner.java <dataset> <minutil>"); return; }
        minutil = Long.parseLong(args[1]);
        // ---- load ----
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

        // ---- build initial utility-lists (one per rank) ----
        ArrayList<ArrayList<int[]>> tmpT = new ArrayList<>();    // per rank: list of {tid, iutil, rutil}
        for (int i = 0; i < R; i++) tmpT.add(new ArrayList<>());
        int tid = 0;
        for (int[][] t : raw) {
            int[] items = t[0]; int[] utils = t[1];
            ArrayList<long[]> row = new ArrayList<>();
            for (int i = 0; i < items.length; i++) { Integer rk = rankOf.get(items[i]); if (rk != null) row.add(new long[]{rk, utils[i]}); }
            if (row.isEmpty()) { tid++; continue; }
            row.sort((a, b) -> Long.compare(a[0], b[0]));
            long suffix = 0; long[] ru = new long[row.size()];
            for (int k = row.size() - 1; k >= 0; k--) { ru[k] = suffix; suffix += row.get(k)[1]; }
            for (int k = 0; k < row.size(); k++) {
                int rk = (int) row.get(k)[0];
                tmpT.get(rk).add(new int[]{tid, (int) row.get(k)[1], (int) ru[k]});
            }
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
        System.out.printf("HUI-Miner | dataset=%s minutil=%d | HUIs=%d candidates(utility-lists)=%d time=%dms%n",
                args[0], minutil, huis.size(), candidates, ms);
    }

    // P = prefix ranks; pUL = utility-list of prefix (null if empty); exts = extension ULs (ascending item)
    static void search(ArrayList<Integer> P, UL pUL, ArrayList<UL> exts) {
        for (int i = 0; i < exts.size(); i++) {
            UL X = exts.get(i);
            if (X.sumI >= minutil) record(P, X.item, X.sumI);
            if (X.sumI + X.sumR >= minutil) {                      // reu bound: worth extending
                ArrayList<UL> newExts = new ArrayList<>();
                for (int j = i + 1; j < exts.size(); j++) {
                    UL Y = exts.get(j);
                    UL xy = construct(pUL, X, Y);
                    candidates++;
                    if (xy.tid.length > 0) newExts.add(xy);
                }
                P.add(X.item);
                search(P, X, newExts);
                P.remove(P.size() - 1);
            }
        }
    }

    // construct utility-list of P∪{X.item, Y.item}; pUL = UL of P (nullable)
    static UL construct(UL pUL, UL X, UL Y) {
        ArrayList<int[]> elems = new ArrayList<>();  // {tid, iutil, rutil}
        int a = 0, b = 0, c = 0;
        while (a < X.tid.length && b < Y.tid.length) {
            if (X.tid[a] == Y.tid[b]) {
                int t = X.tid[a]; long pIu = 0;
                if (pUL != null) {
                    while (c < pUL.tid.length && pUL.tid[c] < t) c++;
                    if (c < pUL.tid.length && pUL.tid[c] == t) pIu = pUL.iutil[c];
                }
                long iu = X.iutil[a] + Y.iutil[b] - pIu;
                long ru = Y.rutil[b];
                elems.add(new int[]{t, (int) iu, (int) ru});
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
