import java.io.*;
import java.util.*;

/**
 * DUBMiner — High-Utility Itemset Mining with the proposed DUB pruning bound.
 *
 * STANDALONE: depends on no other file. Compile/run directly:
 *     java algorithms/DUBMiner.java <dataset.txt> <minutil> [mode]
 *   mode = none | dub1 | dub2 | all   (default: all)
 *
 * "all" runs the three modes on the same data, asserts identical HUI output,
 * and prints a side-by-side comparison (candidates / projections / time / node-cut).
 *
 * Engine = EFIM (TWU order, transaction-merge projection, utility-bins for lu/su).
 * The ONLY addition is the DUB gate at child-node entry (Stage C, sections 14-15):
 *   - dub1: A + max(0, max_j (P_j - K_(j)))           [single base anchor, O(|proj|+d log d)]
 *   - dub2: A + max(0, max_w0 ( g(w0) - K[w0] ))      [anchor + survival-restricted gains]
 * Both satisfy B* <= DUB2 <= DUB1 <= su (proven in Stage A-B), so output is unchanged.
 */
public class DUBMiner {

    // ---------------- data ----------------
    static int[] origOf;                 // rank -> original item id
    static int R;                        // number of secondary(empty) items
    static long minutil;

    static final int NONE = 0, DUB1 = 1, DUB2 = 2;

    // projected transaction
    static final class PTx {
        long putil;
        int[] r;     // ranks ascending
        long[] u;    // utilities aligned with r
        PTx(long p, int[] r, long[] u) { this.putil = p; this.r = r; this.u = u; }
    }

    // per-run state
    int mode;
    long nSearch, nProj, dubPruned;
    HashSet<String> huis;

    // reusable bin arrays (indexed by rank)
    long[] util, lu, su, U, sumA;
    boolean[] keep;

    DUBMiner(int mode) {
        this.mode = mode;
        this.huis = new HashSet<>();
        util = new long[R]; lu = new long[R]; su = new long[R];
        U = new long[R]; sumA = new long[R]; keep = new boolean[R];
    }

    // ---------------- loading + ordering ----------------
    static List<int[][]> rawTx;   // each = {items[], utils[]}
    static void load(String path) throws IOException {
        rawTx = new ArrayList<>();
        HashMap<Integer, Long> twu = new HashMap<>();
        BufferedReader br = new BufferedReader(new FileReader(path));
        String line;
        while ((line = br.readLine()) != null) {
            line = line.trim();
            if (line.isEmpty()) continue;
            String[] p = line.split(":");
            String[] it = p[0].trim().split("\\s+");
            String[] uu = p[2].trim().split("\\s+");
            int n = it.length;
            int[] items = new int[n]; int[] utils = new int[n];
            long tu = 0;
            for (int i = 0; i < n; i++) { items[i] = Integer.parseInt(it[i]); utils[i] = Integer.parseInt(uu[i]); tu += utils[i]; }
            rawTx.add(new int[][]{items, utils});
            for (int i = 0; i < n; i++) twu.merge(items[i], tu, Long::sum);
        }
        br.close();
        // secondary(empty): twu >= minutil ; order by (twu asc, item asc)
        List<Integer> sec = new ArrayList<>();
        for (Map.Entry<Integer, Long> e : twu.entrySet()) if (e.getValue() >= minutil) sec.add(e.getKey());
        sec.sort((a, b) -> { int c = Long.compare(twu.get(a), twu.get(b)); return c != 0 ? c : Integer.compare(a, b); });
        R = sec.size();
        origOf = new int[R];
        HashMap<Integer, Integer> rankOf = new HashMap<>();
        for (int rk = 0; rk < R; rk++) { origOf[rk] = sec.get(rk); rankOf.put(sec.get(rk), rk); }
        // store ranks back onto raw transactions for fast projection
        projItems = new ArrayList<>();
        for (int[][] t : rawTx) {
            int[] items = t[0]; int[] utils = t[1];
            ArrayList<long[]> row = new ArrayList<>();   // {rank, util}
            for (int i = 0; i < items.length; i++) {
                Integer rk = rankOf.get(items[i]);
                if (rk != null) row.add(new long[]{rk, utils[i]});
            }
            if (row.isEmpty()) continue;
            row.sort((a, b) -> Long.compare(a[0], b[0]));
            int m = row.size();
            int[] rr = new int[m]; long[] uu = new long[m];
            for (int i = 0; i < m; i++) { rr[i] = (int) row.get(i)[0]; uu[i] = row.get(i)[1]; }
            projItems.add(new PTx(0, rr, uu));
        }
    }
    static List<PTx> projItems;  // initial projection (before merge)

    // ---------------- merge identical projected transactions ----------------
    static List<PTx> merge(List<PTx> proj) {
        HashMap<String, PTx> map = new HashMap<>();
        for (PTx t : proj) {
            String key = Arrays.toString(t.r);
            PTx ex = map.get(key);
            if (ex == null) { map.put(key, new PTx(t.putil, t.r, t.u.clone())); }
            else { ex.putil += t.putil; for (int i = 0; i < t.u.length; i++) ex.u[i] += t.u[i]; }
        }
        return new ArrayList<>(map.values());
    }

    // ---------------- main recursion ----------------
    void run() {
        int[] sec = new int[R]; for (int i = 0; i < R; i++) sec[i] = i;     // ranks ascending
        search(new ArrayList<>(), merge(projItems), sec);
    }

    void search(ArrayList<Integer> alpha, List<PTx> proj, int[] secondary) {
        nSearch++;
        for (int z : secondary) { util[z] = 0; lu[z] = 0; su[z] = 0; }
        for (PTx t : proj) {
            long tot = 0; for (long x : t.u) tot += x;
            long suffix = 0;
            for (int k = t.r.length - 1; k >= 0; k--) {
                int rk = t.r[k]; long uu = t.u[k];
                util[rk] += t.putil + uu;
                lu[rk]   += t.putil + tot;
                su[rk]   += t.putil + uu + suffix;
                suffix   += uu;
            }
        }
        // output HUIs alpha U {z}
        for (int z : secondary) if (util[z] >= minutil) record(alpha, z, util[z]);
        // snapshot lu/su aligned to secondary (children clobber globals)
        int S = secondary.length;
        long[] luL = new long[S], suL = new long[S];
        for (int i = 0; i < S; i++) { luL[i] = lu[secondary[i]]; suL[i] = su[secondary[i]]; }

        for (int i = 0; i < S; i++) {
            if (suL[i] < minutil) continue;                 // Primary (EFIM)
            int z = secondary[i];
            // Secondary(beta) = ranks after z with lu >= minutil  (secondary sorted asc)
            ArrayList<Integer> sbList = new ArrayList<>();
            for (int j = i + 1; j < S; j++) if (luL[j] >= minutil) sbList.add(secondary[j]);
            for (int rk : sbList) keep[rk] = true;
            // project on z
            List<PTx> projB = new ArrayList<>();
            for (PTx t : proj) {
                int pos = Arrays.binarySearch(t.r, z);
                if (pos < 0) continue;
                long uz = t.u[pos];
                int cnt = 0;
                for (int k = pos + 1; k < t.r.length; k++) if (keep[t.r[k]]) cnt++;
                int[] nr = new int[cnt]; long[] nu = new long[cnt]; int c = 0;
                for (int k = pos + 1; k < t.r.length; k++) if (keep[t.r[k]]) { nr[c] = t.r[k]; nu[c] = t.u[k]; c++; }
                projB.add(new PTx(t.putil + uz, nr, nu));
            }
            for (int rk : sbList) keep[rk] = false;
            if (projB.isEmpty()) continue;
            projB = merge(projB);
            nProj++;
            if (mode != NONE && bound(projB) < minutil) { dubPruned++; continue; }   // ---- DUB GATE ----
            alpha.add(z);
            search(alpha, projB, toArr(sbList));
            alpha.remove(alpha.size() - 1);
        }
    }

    // ---------------- DUB bound (Stage B) ----------------
    long bound(List<PTx> proj) {
        long A = 0;
        ArrayList<Integer> present = new ArrayList<>();
        for (PTx t : proj) {
            A += t.putil;
            for (int k = 0; k < t.r.length; k++) {
                int rk = t.r[k];
                if (U[rk] == 0 && sumA[rk] == 0) present.add(rk);
                U[rk] += t.u[k]; sumA[rk] += t.putil;
            }
        }
        long result;
        if (present.isEmpty()) { result = A; }
        else if (mode == DUB1) {
            long[] K = new long[present.size()];
            Integer[] idx = new Integer[present.size()];
            for (int i = 0; i < present.size(); i++) { K[i] = A - sumA[present.get(i)]; idx[i] = i; }
            Arrays.sort(idx, (a, b) -> Long.compare(K[a], K[b]));
            long best = 0, pref = 0;
            for (int t = 0; t < idx.length; t++) { pref += U[present.get(idx[t])]; best = Math.max(best, pref - K[idx[t]]); }
            result = A + Math.max(0, best);
        } else { // DUB2: anchor + survival-restricted gains via co-occurrence
            int d = present.size();
            long[] K = new long[d];
            for (int i = 0; i < d; i++) K[i] = A - sumA[present.get(i)];
            HashMap<Integer, Integer> pos = new HashMap<>();
            for (int i = 0; i < d; i++) pos.put(present.get(i), i);
            long[][] CU = new long[d][d];
            for (PTx t : proj) {
                int m = t.r.length;
                for (int x = 0; x < m; x++) {
                    Integer a0 = pos.get(t.r[x]); if (a0 == null) continue;
                    for (int y = 0; y < m; y++) {
                        Integer b0 = pos.get(t.r[y]); if (b0 == null) continue;
                        CU[a0][b0] += t.u[y];
                    }
                }
            }
            long best = 0;
            for (int w0 = 0; w0 < d; w0++) {
                long g = 0;
                for (int w = 0; w < d; w++) if (K[w] <= K[w0]) g += CU[w0][w];
                best = Math.max(best, g - K[w0]);
            }
            result = A + Math.max(0, best);
        }
        for (int rk : present) { U[rk] = 0; sumA[rk] = 0; }
        return result;
    }

    // ---------------- helpers ----------------
    void record(ArrayList<Integer> alpha, int z, long u) {
        int[] items = new int[alpha.size() + 1];
        for (int i = 0; i < alpha.size(); i++) items[i] = origOf[alpha.get(i)];
        items[alpha.size()] = origOf[z];
        Arrays.sort(items);
        StringBuilder sb = new StringBuilder();
        for (int x : items) sb.append(x).append(' ');
        sb.append('=').append(u);
        huis.add(sb.toString());
    }
    static int[] toArr(ArrayList<Integer> l) { int[] a = new int[l.size()]; for (int i = 0; i < a.length; i++) a[i] = l.get(i); return a; }

    // ---------------- driver ----------------
    public static void main(String[] args) throws IOException {
        java.util.Locale.setDefault(java.util.Locale.US);
        if (args.length < 2) { System.out.println("usage: java DUBMiner.java <dataset> <minutil> [none|dub1|dub2|all]"); return; }
        String path = args[0];
        minutil = Long.parseLong(args[1]);
        String want = args.length >= 3 ? args[2] : "all";
        load(path);
        System.out.printf("dataset=%s  minutil=%d  R(secondary items)=%d%n", path, minutil, R);

        int[] modes; String[] names;
        if (want.equals("all")) { modes = new int[]{NONE, DUB1, DUB2}; names = new String[]{"EFIM", "DUB1", "DUB2"}; }
        else { int m = want.equals("dub2") ? DUB2 : want.equals("dub1") ? DUB1 : NONE;
               modes = new int[]{m}; names = new String[]{want.toUpperCase()}; }

        HashSet<String> ref = null; long baseSearch = -1;
        System.out.printf("%-6s %12s %12s %10s %12s %10s%n", "algo", "candidates", "projections", "HUIs", "time(ms)", "node-cut");
        for (int idx = 0; idx < modes.length; idx++) {
            DUBMiner m = new DUBMiner(modes[idx]);
            long t0 = System.nanoTime();
            m.run();
            long ms = (System.nanoTime() - t0) / 1_000_000;
            if (ref == null) { ref = m.huis; baseSearch = m.nSearch; }
            else if (!ref.equals(m.huis))
                throw new RuntimeException("OUTPUT MISMATCH in " + names[idx] + ": " + m.huis.size() + " vs " + ref.size());
            String cut = (baseSearch > 0) ? String.format("%.1f%%", 100.0 * (baseSearch - m.nSearch) / baseSearch) : "-";
            System.out.printf("%-6s %12d %12d %10d %12d %10s%n", names[idx], m.nSearch, m.nProj, m.huis.size(), ms, cut);
        }
        System.out.println("OK: all modes produced identical HUI sets.");
    }
}
