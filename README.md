# HUIM-DUB — Provably-Tighter Pruning for High-Utility Itemset Mining

Bộ mã thực nghiệm cho thuật toán **DUB-Miner** (đề xuất) so với **EFIM** (baseline).
Mọi file `.java` là **standalone** — biên dịch và chạy độc lập, **không phụ thuộc file khác**.
Yêu cầu: JDK/JRE 11+ (chạy trực tiếp `java File.java`, không cần `javac` riêng).

## Cấu trúc

```
HUIM_DUB_Project/
├── algorithms/
│   ├── EFIM.java              # baseline (Zida et al. 2017): bound lu (Secondary) + su (Primary)
│   ├── HUIMiner.java          # baseline (Liu & Qu 2012): utility-list + reu bound
│   ├── FHM.java               # baseline (Fournier-Viger 2014): HUI-Miner + EUCS/EUCP
│   ├── D2HUP.java             # baseline (Liu-Wang-Fung 2012): prefix-ext tree + uBfpe + CAUL
│   ├── DUBMiner.java          # ĐỀ XUẤT: EFIM + cổng DUB1/DUB2; tự so sánh 3 chế độ trong 1 file
│   ├── DUBMinerRankK.java     # ĐỀ XUẤT (P1): cổng rank-k hợp lệ, nội suy DUB1->DUB2, O(k|proj|)
│   ├── DUBMinerFast.java      # ĐỀ XUẤT (P4): DUB2 một-lượt O(Σ|T|log|T|), bỏ ma trận d×d
│   └── DUBMinerClique.java    # ĐỀ XUẤT (P8): DUB2-fast + cổng clique trên đồ thị xung đột (★)
├── experiments/
│   ├── RunAll.java            # ★ RUNNER GỘP: 1 lần chạy -> 1 CSV đầy đủ mọi chỉ số Java
│   ├── CompareAlgorithms.java # benchmark EFIM vs DUB1 vs DUB2 trên nhiều ngưỡng -> CSV + log
│   ├── BoundQuality.java      # đo độ lỏng B*/su và phần khoảng lỏng DUB1/DUB2 đóng -> CSV
│   └── GateComparison.java    # P3: EUCP vs DUB2 trong cùng engine, đo phần EUCP không với tới
├── analysis/                  # PHỤ TRỢ (Python+scipy, không phải toolkit Java)
│   ├── p0_lp.py               # P0: đo LP-opt mỗi node vs su/DUB1/DUB2/B*
│   ├── p1_rankk.py            # P1: đo độ siết rank-k (có kiểm tra hợp lệ)
│   ├── p1_rankk_trueBstar.py  # P1: đo lại theo B* thật (IP/brute-force)
│   ├── cutplanes.py           # P6: LP-opt -> LP+anchor cuts -> IP(=B*); kiểm chứng val(IP)=B*
│   └── combinatorial_cuts.py  # P7: clique/cover cut trên đồ thị xung đột (★)
├── data/                      # 5 bộ SPMF: chess, mushroom (dày) ; retail, foodmart, BMS (thưa)
├── results/ , log/            # CSV + log (sinh khi chạy)
├── README.md
├── BASELINES.md               # đối chứng baseline đúng paper (EFIM/HUI-Miner/FHM/d²HUP)
├── FINDINGS_P0_P1_P2.md       # tổng hợp P0/P1/P2
├── P3_DISTINCTNESS.md         # P3: DUB2 khác EUCP
├── P4_FAST_DUB2.md            # P4: DUB2 một-lượt, sửa wall-clock dày
├── P5_MANUSCRIPT_TKDE.md      # P5: bản thảo TKDE dẫn bằng LP-duality
├── P6_CUTTING_PLANES.md       # P6: cutting-plane + kiểm chứng val(IP)=B* + đính chính B*
├── P7_COMBINATORIAL_CUTS.md   # P7: cut tổ hợp + P1 đo lại theo B* thật
├── P8_CLIQUE_GATE.md          # P8: cổng clique nhanh (thắng wall-clock dày) + định vị novelty
├── P9_BMS_GENERALIZATION.md   # P9: khái quát hóa trên dataset mới BMS
└── PHAN_TICH_TONG_HOP.md      # PHÂN TÍCH TỔNG HỢP toàn bộ thực nghiệm P0–P9
```

Tất cả HUI count của EFIM / HUI-Miner / FHM / DUB-Miner / rank-k **trùng khớp** (đã assert) — xem FINDINGS_P0_P1_P2.md.

## Cách chạy (mỗi file độc lập)

```bash
# 1) baseline EFIM
java algorithms/EFIM.java data/chess_utility_spmf.txt 620000
java algorithms/EFIM.java data/foodmart.txt 20000 save        # 'save' để ghi HUI ra results/

# 2) DUB-Miner: chạy & so sánh EFIM/DUB1/DUB2 trong cùng một lần (khẳng định output trùng khớp)
java algorithms/DUBMiner.java data/foodmart.txt 20000 all
java algorithms/DUBMiner.java data/chess_utility_spmf.txt 620000 dub2

# 3) benchmark đa ngưỡng -> results/compare_<ds>.csv + log/compare_<ds>.log
java experiments/CompareAlgorithms.java data/chess_utility_spmf.txt              # ngưỡng mặc định
java experiments/CompareAlgorithms.java data/foodmart.txt 20000,10000,6000       # ngưỡng tùy chọn

# 4) chất lượng bound vs tối ưu thật B* -> results/bound_quality_<ds>.csv
java experiments/BoundQuality.java data/chess_utility_spmf.txt 620000
java experiments/BoundQuality.java data/foodmart.txt 20000
```

## Thuật toán (tóm tắt)

- **Engine chung** = EFIM: sắp item theo TWU tăng, chiếu CSDL có gộp giao dịch trùng, utility-bins tính `lu`/`su` một lần quét.
- **Đóng góp** = **cổng DUB tại lối vào node con**: với CSDL chiếu của node $\beta$, tính
  - `DUB1` $= A + \max(0,\ \max_j(P_j - K_{(j)}))$ — một neo nền, $O(|proj| + d\log d)$.
  - `DUB2` $= A + \max(0,\ \max_{w_0}(g(w_0) - K_{w_0}))$ — neo + lợi ích giới hạn theo giao dịch sống sót (đồng-hiện-diện).

  với $A=\sum_T u(\beta,T)$, $U_w=\sum_{T\ni w}u(w,T)$, $K_w=\sum_{T\not\ni w}u(\beta,T)$.
  Lý thuyết (đã chứng minh): $B^* \le \mathrm{DUB2} \le \mathrm{DUB1} \le su$ ⇒ **tỉa chặt hơn EFIM, không mất HUI**.

## Kiểm chứng tính đúng

- DUBMiner/CompareAlgorithms **assert** tập HUI của EFIM ≡ DUB1 ≡ DUB2 ở mọi ngưỡng (đã pass trên cả 4 bộ).
- (Trong quá trình phát triển, engine đã được đối chiếu brute-force trên dữ liệu nhỏ và mẩu thật của cả 4 bộ.)

## Kết quả tiêu biểu (sinh từ chính bộ mã này)

| Bộ | minutil | HUIs | node-cut DUB1 | node-cut DUB2 | B* over su | gap-closed DUB2 |
|---|---|---|---|---|---|---|
| foodmart | 20 000 | 12 | 40.9% | **99.0%** | 10.5% | **76.9%** |
| foodmart | 10 000 | 428 | 3.6% | **72.2%** | — | 74.2% |
| chess | 620 000 | 227 | 12.8% | **33.8%** | 63.8% | 32.7% |
| chess | 580 000 | 1 373 | 8.7% | **20.3%** | — | 42.6% |
| retail | 85 000 | 28 | 28.9% | **33.3%** | — | 48.5% |
| mushroom | 420 000 | 2 166 | 2.0% | 3.1% | 60.6% | 10.1% |

- `su` lỏng có hệ thống (B* over su từ 10.5% đến ~64%); DUB₂ đóng phần lớn khoảng lỏng và cắt nhiều node trên dữ liệu thưa/utility-dị-hợp (foodmart).
- **Lưu ý wall-clock:** prototype Python-port; trên dữ liệu dày (chess) `DUB2` có phụ phí bảng đồng-hiện-diện $O(|proj|\cdot\ell^2)$/node — khử được bằng cấu trúc kiểu EUCS/EUCP (việc tối ưu hiện thực). `node-cut` là thước đo độc lập hiện thực.
# HUIM_DUB
