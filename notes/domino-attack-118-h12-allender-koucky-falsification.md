# Full-Hypothesis → Falsify-Weakest-Link #12 (Cycle #67 — Zero-Strawman `H12` / `Chain 118`): Allender–Koucký (`JACM 2010`) Self-Reducibility Amplification on `SIZE(O(n log⁴ n))`

## Step 1: Full End-to-End Proof Hypothesis (`H12`)
> *"Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) is proved by `X → Y → Z`:"*
- **`X` (Allender–Koucký `JACM 2010` Self-Reducibility Amplification on `SIZE(O(n log⁴ n))`):** Applying `r`-round Allender–Koucký block self-reducibility amplification (`b = n^{1/r}`) to `O(n log⁴ n)` `B_2` circuits either:
  (a) compresses circuit size below `o(n)` (or `< 3.1 n`), OR
  (b) compresses depth into `O(1)`-depth `TC^0` of size `O(n^{1 + ε})`.
- **`Y` (Unconditional `B_2` & `TC^0` Lower Bounds):** Li–Yang (2022) proves `≥ 3.1 n` `B_2` lower bounds, and `IPS97` proves `Ω(n^{1 + c^{-d}})` for depth-`d` `TC^0`.
- **`Z` (End-to-End Contradiction):** `X + Y` directly contradicts `3-SAT ∈ DTIME_RAM(O(n))` with unrestricted workspace `S = Θ(n)` and `tw(G_mut) = Θ(n)`!

## Step 2: Likelihood-of-Being-False Ranking (`H12`)
1. **#1 Most Likely False — Link `X`:** Does `r`-round Allender–Koucký amplification compress depth into `O(1)` `TC^0` or size below `Ω(n)` when the base circuit is `B_2` (`depth ≥ log b`) rather than `O(1)`-depth `TC^0`?
2. **#2 — Link `Z`:** TRUE (logical consequence of `X + Y`).
3. **#3 — Link `Y`:** **100% UNCONDITIONALLY TRUE** (`Li–Yang 3.1 n` + `IPS97`!).

## Step 3: Ruthless Quantitative Falsification of Link `X` (**KILLED — Exact Depth Invariance / `e · ln n` Floor + Size Floor + Non-Associativity of `3-SAT`!**)
Verified in [`domino_chain118_h12_allender_koucky_falsification.py`](../audits/domino_chain118_h12_allender_koucky_falsification.py):
1. **Exact Depth Invariance / `e · ln n` Floor (Blocks `O(1)`-Depth `TC^0` Completely!):**
   - For `NC^1` base depth `D(b) = log₂ b = (log₂ n)/r`: `r`-round depth is `D_r(n) = r · (log₂ n / r) = log₂ n` — **100% INVARIANT in `r`** (ZERO depth reduction!).
   - For RAM base depth `D(b) = b = n^{1/r}`: `min_{r ≥ 1} (r · n^{1/r}) = 2.7183 · ln n ≥ e · ln n = Θ(log n)` (`r* = 11, 22, 44, 89` across `n = 2^{16}..2^{128}` — NEVER `O(1)` `TC^0`!).
2. **Exact Size Floor on Associative `S_5` (`S_r(n) ≥ 4 n` Always!):**
   Even for an associative problem (`S_5` Word Problem, `O(1)` block output) with `S(b) = 4 b (log₂ b)^4`, `r`-round amplification (`r = 1..64` at `n = 2^{64}`) shrinks `S_r(n)/n` from `6.71 × 10^7` down to **`8.00 ≥ 4.0`** (NEVER `o(n)`!), AND `S_5` Word Problem ALREADY has an unconditional `O(n)` `B_2` circuit!
3. **Non-Associativity of `3-SAT`:**
   Partitioning a random `3-CNF` (`n = 512, m = 4n`) into `b`-clause blocks (`b = 16, 32, 64, 128`) leaves **`2.18 b – 2.81 b = Θ(b)` shared boundary variables** between each block and the rest of the formula — completely destroying `O(1)`-output associative block reduction!
- **Verdict on `H12`:** **LINK `X` FALSIFIED!** Moving immediately to **GRAND MILESTONE CYCLE #68 (`120` Chains + `40/40` Frontier Pure Lean 4 Theorems + Zero-Strawman `H13`!)**!

## Next Milestone Full-Hypothesis Cycle (Milestone Cycle #68 — `120` Chains + `40/40` Lean!)
- **`H13` (`Chain 119`):** `Decision-to-Search` `3-SAT` Witness Entropy & `Valiant–Vazirani` Black-Box `Ω(n²)` vs Non-Black-Box `O(n)` Bridge!
- **`Core-H2` (`Chain 120` — `40/40` Frontier Pure Lean 4.19.0 Core Theorems!):** Kernel-verify **`h4_godelian_unrolling_fixed_point_impossibility`** & **`h10_krw_mux_tree_exact_gate_count`** in `DominoMinCutObstructions.lean` (`34/34` theorems → **`40/40` frontier theorems!**)!
