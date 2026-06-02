#!/usr/bin/env python3
"""
Trustworthy wall-clock benchmark for the HUIM_DUB algorithms.

Why this exists: running several gate modes inside ONE JVM (as RunAll does) lets the
JIT compile shared code paths during earlier modes, so later modes look artificially
fast or slow and timings swing by 30-50% between runs. That is fine for the
implementation-independent metrics (node counts, projection elements) but not for
wall-clock. To get a defensible number we:

  1. run each (algorithm, dataset, minutil) in a FRESH JVM (subprocess), so no mode
     contaminates another's JIT state;
  2. discard the first `warmup` runs (class loading + JIT warm-up);
  3. take the MEDIAN of the remaining `repeats` runs, and report the inter-quartile
     range so the reader sees the spread;
  4. parse the algorithm's own printed "time=...ms" so we measure the mining loop,
     not JVM start-up.

Output: results/walltime.csv with columns
  dataset,minutil,algorithm,median_ms,min_ms,iqr_ms,n

Usage:
  python3 experiments/bench_walltime.py                 # default grid
  python3 experiments/bench_walltime.py --repeats 7 --warmup 2
  python3 experiments/bench_walltime.py --xmx 3g        # for BMS / low thresholds
"""
import argparse, csv, os, re, statistics, subprocess, sys

ALGOS = {
    "EFIM":         ("algorithms/EFIM.java", []),
    "HUI-Miner":    ("algorithms/HUIMiner.java", []),
    "FHM":          ("algorithms/FHM.java", []),
    "d2HUP":        ("algorithms/D2HUP.java", []),
    "DUB2-fast":    ("algorithms/DUBMinerFast.java", []),   # prints DUB2-fast line
    "DUB2+clique":  ("algorithms/DUBMinerClique.java", ["clique"]),
}

GRID = [
    ("data/chess_utility_spmf.txt",    [620000, 580000, 540000]),
    ("data/mushroom_utility_SPMF.txt", [420000, 380000, 345000]),
    ("data/retail_utility_spmf.txt",   [150000, 119287, 85000]),
    ("data/foodmart.txt",              [20000, 10000, 6000]),
    ("data/BMS_utility_spmf.txt",      [2169148]),
]

TIME_RE = re.compile(r"time[=:]\s*(\d+)\s*ms", re.IGNORECASE)
# DUBMinerFast / DUBMinerClique print a table; grab the relevant row's last int before "ms" is absent,
# so for those we parse the specific labelled line.
ROW_RE = {
    "DUB2-fast":   re.compile(r"DUB2-fast\s+\d+\s+\d+\s+[\d.%]+\s+(\d+)"),
    "DUB2+clique": re.compile(r"clique\s+\d+\s+\d+\s+[-\d.%]+\s+(\d+)"),
}

def run_once(java_file, args, dataset, minutil, xmx):
    cmd = ["java"]
    if xmx:
        cmd.append(f"-Xmx{xmx}")
    cmd += [java_file, dataset, str(minutil)] + args
    try:
        out = subprocess.run(cmd, capture_output=True, text=True, timeout=900).stdout
    except subprocess.TimeoutExpired:
        return None
    return out

def extract_ms(algo, out):
    if out is None:
        return None
    if algo in ROW_RE:
        m = ROW_RE[algo].search(out)
        return int(m.group(1)) if m else None
    m = TIME_RE.search(out)
    return int(m.group(1)) if m else None

def iqr(xs):
    if len(xs) < 2:
        return 0.0
    q = statistics.quantiles(xs, n=4)
    return q[2] - q[0]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repeats", type=int, default=5, help="measured runs after warm-up")
    ap.add_argument("--warmup",  type=int, default=2, help="discarded warm-up runs")
    ap.add_argument("--xmx", default="2g", help="JVM heap, e.g. 3g for BMS")
    ap.add_argument("--out", default="results/walltime.csv")
    args = ap.parse_args()

    os.makedirs("results", exist_ok=True)
    rows = []
    for dataset, mus in GRID:
        if not os.path.exists(dataset):
            print(f"skip missing {dataset}", file=sys.stderr); continue
        for mu in mus:
            for algo, (jf, extra) in ALGOS.items():
                samples = []
                for r in range(args.warmup + args.repeats):
                    out = run_once(jf, extra, dataset, mu, args.xmx)
                    ms = extract_ms(algo, out)
                    if ms is None:
                        continue
                    if r >= args.warmup:
                        samples.append(ms)
                if not samples:
                    print(f"{os.path.basename(dataset)} mu={mu} {algo}: no result (OOM/timeout)", flush=True)
                    rows.append([os.path.basename(dataset), mu, algo, "", "", "", 0])
                    continue
                med = statistics.median(samples)
                rows.append([os.path.basename(dataset), mu, algo,
                             f"{med:.0f}", f"{min(samples)}", f"{iqr(samples):.0f}", len(samples)])
                print(f"{os.path.basename(dataset)} mu={mu} {algo}: median={med:.0f}ms "
                      f"min={min(samples)}ms iqr={iqr(samples):.0f}ms n={len(samples)}", flush=True)

    with open(args.out, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["dataset", "minutil", "algorithm", "median_ms", "min_ms", "iqr_ms", "n"])
        w.writerows(rows)
    print(f"\nwrote {args.out}")

if __name__ == "__main__":
    main()
