# Barrier (a): Unrestricted-Text RAM Ceiling `N + ⌈N/w⌉`, Exact Executed-Prefix Count, and Shannon Counting Floor `2^{-2^{T+1}}` (Batch 161)

## Scope and Role in the Moonshot Campaign

Batch 161 (`lean/UnrestrictedTextCeilingAndCountingFloor.lean`, `730` pure Lean 4.19.0 core lines, zero imports, zero Std, zero Mathlib, zero `Classical`, zero warnings) launches **Wave 26** by completely replacing `lean/ExecutedPrefixCount.lean` (`import Std`) and kernel-verifying **Barrier (a)** of `notes/what-any-proof-of-superlinear-sat-time-must-get-past.md`, `notes/the-ceiling-of-the-unbounded-code-clock.md`, and `notes/worst-labelling-clock-with-unbounded-program-text.md`.

Barrier (a) is the first of the three counter-models in the barrier map: **any size-oblivious per-length lower-bound argument** (including all finite-catalog clock exhaustions and leaf-capacity recurrences that do not constrain program text size) is unconditionally capped at `N + ⌈N/w⌉`, and therefore can NEVER prove superlinear `3-SAT` time!

## Machine-Verified Theorems (`lean/UnrestrictedTextCeilingAndCountingFloor.lean`)

1. **Section 1 — Constructive Native Word-RAM Ceiling (`unrestricted_text_ceiling_exact`, `arbitrary_bit_length_ceiling_corollary`, `ascii_7_8_finite_horizon_ceiling`)**
   - Formalizes the native word-RAM decision tree (`NativeTree`) with unit-cost `load` and unsigned `<`-comparison `branchLt`.
   - Builds the explicit `b`-step binary-search tree (`binarySearchWord`) identifying any `b`-bit word in EXACTLY `b` `<`-branches (`binarySearchWord_eval_exact`, `binarySearchWord_depth_exact`).
   - Proves **Theorem 1 (`unrestricted_text_ceiling_exact`)**: EVERY Boolean predicate on `W` words of width `w` (`N = W * w` bits) is decided by a constructive native RAM tree in worst-case clock `≤ W * (w + 1) = N + W`.
   - Proves **Corollary (`arbitrary_bit_length_ceiling_corollary`)**: For EVERY bit length `N` and word width `w ≥ 1`, zero-padding the last word yields clock `≤ N + ⌈N/w⌉` for EVERY language.
   - Proves **Finite-Horizon Printable-ASCII Bound (`ascii_7_8_finite_horizon_ceiling`)**: Every printable ASCII predicate (7 active bits per 8-bit byte) has a constructive finite-horizon RAM tree running in `7 * B + kWords` (`7n/8 + ⌈n/w⌉`) steps.

2. **Section 2 — Zero-Import Executed-Prefix Count & Single-Node Instruction Cap (`all_depths_prefix_bound`, `instruction_choices_le_26_q_sq`)**
   - Replaces `lean/ExecutedPrefixCount.lean` (`import Std`) in 100% pure Lean 4.19.0 core, proving `sumRange (loadPathBound w) (T + 1) ≤ 16 · 2^{T - ⌊T/(w+1)⌋}` uniformly in `w ≥ 1`.
   - Proves `q + q^2 + 20 q^2 + 3 q^2 + 3 ≤ 26 q^2 < 32 q^2` for all `q = T + 2^w ≥ 2`.

3. **Section 3 — Exact Pure-`Nat` Shannon Counting Floor (Theorem 2) & 5-Row Benchmark Table (`shannon_clock_counting_floor`, `exact_bitlen_more_than_half_need_succ`, `exact_five_row_benchmark_certified`)**
   - Proves that whenever `q = T + 2^w ≥ 2`, `q ≤ 2^k`, and `2^{T+1} (6 + 2k) ≤ 2^N`,
     $$(26 q^2)^{2^{T+1} - 1} \cdot 2^{2^{T+1}} < 2^{2^N},$$
     so strictly less than a **`2^{-2^{T+1}}`** fraction of all `2^{2^N}` predicates have clock `≤ T`!
   - Kernel-certifies ALL 5 benchmark rows of `the-ceiling-of-the-unbounded-code-clock.md`:
     - `(W=4,  w=4,  N=16)`:   ceiling `20`, typical floor `≥ 12` (whereas measured 16-bit sign-plane SAT catalog is `9`);
     - `(W=4,  w=5,  N=20)`:   ceiling `24`, typical floor `≥ 16` (whereas measured 20-bit packed SAT catalog is `9`);
     - `(W=8,  w=4,  N=32)`:   ceiling `40`, typical floor `≥ 28`;
     - `(W=16, w=16, N=256)`:  ceiling `272`, typical floor `≥ 250`;
     - `(W=64, w=16, N=1024)`: ceiling `1088`, typical floor `≥ 1018`.

4. **Section 4 — Size-Oblivious Barrier Cap & Packed-Record Non-Additivity (`size_oblivious_barrier_cap`, `packed_records_single_load_bound`)**
   - Proves formally that any size-oblivious per-length lower bound `B` is strictly capped at `B ≤ N + ⌈N/w⌉`.
   - Proves `k ≥ 2` independent `b`-bit records packed into one word are decided in `1 + k * b < k * (1 + b)` steps (1 load total), ruling out naive clock additivity across packed records.

## Independent Verification

- Audit: `audits/unrestricted_text_ceiling_audit.py` — **ALL 4 CHECKS PASSED**.
