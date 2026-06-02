Supplementary measurement scripts (Python + scipy) — NOT part of the Java mining toolkit.
These measure quantities that need an LP solver / fast prototyping:
  p0_lp.py     : per-node LP-opt vs su / DUB1 / DUB2 / B*   (needs: pip install scipy)
  p1_rankk.py  : rank-k bound tightening (validity-checked) vs DUB1 / DUB2
  efim_dub.py  : reference Python engine (brute-force validated) imported by the above
Run:  python3 analysis/p0_lp.py [chess|mushroom|foodmart|retail]
      python3 analysis/p1_rankk.py [dataset]
Data path inside the scripts points to /home/claude/data/data — edit DATA dir to ./data if needed.
