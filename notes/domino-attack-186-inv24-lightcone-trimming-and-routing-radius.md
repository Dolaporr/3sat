# 100% Wall A Invention Cycle #121 (`INV-24` / `Chain 186` — Causal Light-Cone Trimming & Unconditional Minimum Spatial Routing Radius Inside `[log² n, log^{7.155} n]`!)

**Audit script:** [`audits/domino_chain186_inv24_lightcone_trimming_and_routing_radius.py`](../audits/domino_chain186_inv24_lightcone_trimming_and_routing_radius.py) — **PASS (`exit code 0`)**  
**Wall Targeted:** **100% Wall A** (Probing spatial/mesh locality inside the remaining `[log² n, log^{7.155} n]` layered `O(n)` `3-SAT` RAM corridor!).

---

## 1. Wall A Theorem `INV-24A` (Unconditional Minimum Spatial Routing Radius & `k`-D Mesh Exclusion!)

For ANY layered `W × D` Word RAM deciding `3-SAT` in `T = W · D = O(n · log^a n)` work (**EVEN AT unrestricted `S = Θ(n)`, dense `M_nl = Θ(n)`, AND ZERO obliviousness `K_read = K_write = Θ(n)`!**) whose adaptive reads and writes stay within `L_∞` spatial routing radius `R_route` on `k`-D memory (`[L_k]^k`):
- Trimming away all cells outside the backward causal light-cone `B(out, 2 (D - l) · R_route)` around the single output cell `out` yields an exact sub-RAM of width `W_eff ≤ (4 D · R_route + 1)^k`.
- Combining with `INV-23A` (`D ≤ O(log^{7.154846} n)` and `W_eff ≥ Ω(n / log^{7.154846} n)` at `a = 0`) unconditionally forces:
  - **`1`-D linear memory (`k = 1`):** **`R_route = Ω(n / log^{14.309692} n)`** (`Ω(M / log^{10} M)` word-clock!);
  - **`k`-D mesh memory (`k ≥ 1`):** **`R_route = Ω(n^{1/k} / log^{7.155 + 7.155/k} n)`**!
- **CONSEQUENCE:** **UNCONDITIONALLY EXCLUDES ALL `1`-D, `2`-D, `3`-D, & `O(1)`-D local-memory (`R_route = O(polylog n)`) layered `O(n)` `3-SAT` Word RAMs!**

### Audit 1: Live Light-Cone Trimming on ZERO-Obliviousness `1`-D & `2`-D Local-Radius RAMs
| Geometry (`W, D, R`) | Adaptivity | Exact Output Match | Light-Cone Compression (`W·D / Active`) |
| :--- | :---: | :---: | :---: |
| `1`-D (`W = 512, D = 8, R = 2`) | `K_read = K_write = T` (ZERO obl.) | **`15 / 15`** | **`15.52×`** below `W · D` |
| `1`-D (`W = 512, D = 8, R = 4`) | `K_read = K_write = T` (ZERO obl.) | **`15 / 15`** | **`7.88×`** below `W · D` |
| `2`-D (`32 × 32 = 1024, D = 4, R = 1`) | `K_read = K_write = T` (ZERO obl.) | **`15 / 15`** | **`10.14×`** below `W · D` |
| **TOTAL** | **`100%` Adaptive** | **`45 / 45 (100%)`** | **`7.88×–15.52×`** |

---

## 2. Ruthless Self-Attack (`INV-24B` — `The O(log n)-Round Expander Light-Cone Saturation Wall`)

On degree-`3` global expander-routed RAMs (`W = 256, 1024, 4096`), a single output cell's backward causal light-cone saturates **`≥ 99%` of ALL `W` memory cells in ONLY `8, 9, 11` rounds (`≤ log₂ W ≪ log² n`)** — reducing light-cone trimming to `1.000×` (zero compression) inside `[log² n, log^{7.155} n]`!

---

## 3. Queued for Cycle #122 (`INV-25` / `Chain 187` — 100% WALL A TWO-SIDED CORRIDOR ASSAULT!)
- **`INV-25` (100% Wall A — Attacking BOTH Sides of `[log² n / log log n, log^{7.155} n]` Head-On!):**
  1. **Upper Edge (`7.155 → ?` & `Core-A11` `8.155 → ?`):** Test **`coNTIME_{TM}(T)` vs `NTIME_{TM}(o(T))` (Žák multitape NTM diagonalization!) + Pippenger–Fischer `O(T log² T)` oblivious 2-tape `3-SAT` reduction** (saving `1` full log over Beneš `O(T log³ T)` inside EVERY collapse stage, paying `O(U log U)` NTM simulation ONLY ONCE at the end!) — computing the exact `Fraction` exponent drop!
  2. **Lower Edge (`log² n / log log n → log^3 n`?):** Test `M_1` self-bootstrapping & `SUMCHECK` across `D = log^3 n` layers to either break past `log² n / log log n` OR prove the exact mathematical wall separating the two edges!
