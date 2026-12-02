# Full-Hypothesis → Falsify-Weakest-Link Cycle #97 (`H42` / `Chain 156`): Constant-Depth Arithmetic Circuit Superpolynomial Lower Bounds (`Limaye–Srinivasan–Tavenas FOCS 2021` for `IMM_{n, d}`) & `PIT` vs `3-SAT ∈ DTIME_RAM(O(n))`

**Status:** **FALSIFIED AT #1 WEAKEST LINK (`Y`)!** *(Zero-Duplication Rule active!)*
**Audit Script:** [`audits/domino_chain156_h42_lst_constant_depth_arithmetic_imm_falsification.py`](../audits/domino_chain156_h42_lst_constant_depth_arithmetic_imm_falsification.py) (`PASS` — exit code 0)

---

## Step 1 — Full End-to-End Hypothesis (`H42` — Zero-Duplication!)
> **Hypothesis `H42`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) because:
> - **`X`:** By the breakthrough of **`Limaye–Srinivasan–Tavenas (FOCS 2021 / JACM 2025)`**, EVERY constant-depth `Δ` arithmetic circuit (over `char 0` or `char > d`) computing `IMM_{n, d} = (M_1 M_2 ··· M_d)_{1, 1}` requires **unconditional superpolynomial size `n^{Ω(d^{1/(2^Δ - 1)})}`** (yielding subexponential deterministic `PIT` for constant-depth circuits!).
> - **`Y`:** Since `IMM_{n, d} ∈ VBP ⊆ VP ⊆ P` reduces to `3-SAT`, `3-SAT ∈ DTIME_RAM(O(n))` yields `O(N log⁴ N)` circuits for `IMM_{n, d}` (`N = d n²`), colliding with `LST (2021)`'s superpolynomial lower bound (`Y1`) or `PIT` derandomization (`Y2`).
> - **`Z`:** Contradiction ⇒ `3-SAT ∉ DTIME_RAM(O(n))`.

---

## Step 2 — Weakest-Link Ranking
1. **#1 Weakest Link (`Y` — Most Likely FALSE):** `LST (2021)` is strictly a **constant-depth `Δ = O(1)`** arithmetic lower bound! The exact same polynomial `IMM_{n, d}` ALREADY collapses to **STRICTLY `< 2 N` linear arithmetic size** (`2 (d - 2) n² - (d - 4) n - 1 < 2 d n²`) the instant depth grows to `2 d`, AND `PIT ∈ coRP ⊆ BPP ⊆ Σ_2^P = P` under `3-SAT ∈ O(n)`!
2. **#2 (`X` — TRUE):** `LST (FOCS 2021)` is a landmark unconditional theorem.
3. **#3 (`Z` — TRUE):** Pure logic.

---

## Step 3 — Constructive Falsification of `Y`
1. **Exact `< 2 N` Linear-Size Depth-`2 d` Arithmetic Circuit for `IMM_{n, d}` (`Audit 1`):**
   Evaluating `v^{(1)} = e_1^T M_1`, `v^{(k)} = v^{(k-1)} M_k` (`k = 2..d-1`), and `⟨v^{(d-1)}, M_d[:, 1]⟩` uses **EXACTLY `(d - 2) n² + n` multiplications and `(d - 2) n (n - 1) + (n - 1)` additions**:
   $$\text{Size}_{\text{depth } 2d}(\mathrm{IMM}_{n, d}) \;=\; 2(d - 2)n^2 - (d - 4)n - 1 \;<\; 2 d n^2 \;=\; 2 N!$$
   - **Verified:** **`200/200 (100.0%!)` EXACT** against full matrix-chain multiplication mod `10^9 + 7` across `(n, d) = (4, 4), (4, 8), (8, 6), (8, 12), (16, 8)` (`0.9844 N` to `1.5820 N < 2 N`)!
2. **Live `LST (2021)` Set-Multilinear Matrix `M_w(IMM_{n, d}) == I_{n^{d-1}}` (`Audit 2`):**
   Constructed the explicit set-multilinear partial-derivative matrix `M_w(IMM_{n, d})` for alternating `w = (+1, -1)^{d/2}` at `(n=2, d=4)`, `(n=3, d=4)`, and `(n=2, d=6)`: verified **`M_w == I_{n^{d-1}}`** (`8×8`, `27×27`, `32×32`, exact maximal **`relrk_w = 1.000000`**!) for the **EXACT SAME** polynomial computed in `< 2 N` arithmetic gates (`15`, `35`, `27` gates) at depth `2 d`!
3. **Depth-`Δ` Superpolynomial Crossover & `PIT` Compatibility (`Audit 3`):**
   At `n = 65,536, d = (log₂ n)² = 256`, `LST`'s depth-`4` bound (`≥ 2^{64.0}`) overtakes depth-`2 d`'s `< 2 N` linear circuit (`2^{41.0}`) by **`2^{23}×`** — confirming `LST` diagnoses depth `Δ = O(1)` restriction, NOT unbounded-depth RAM/circuit complexity, while `PIT ∈ coRP ⊆ P` under `O_lin`!

**Verdict on `H42`:** **FALSIFIED AT `Y`!**
