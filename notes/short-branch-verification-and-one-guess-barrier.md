# Short-Branch 3-SAT Verification (`(log₂(4/3) + o(1)) v` Guesses) & Unconditional One-Guess Compiler Barrier on Both Verdicts

**Wave 23 Unrestricted-RAM Moonshot #1 (Batch 146 — 30 November 2026).** Kernel-verifies the complete Moser–Scheder short-branch 3-SAT verifier and the unconditional one-guess compiler barrier on **BOTH accepting and rejecting verdicts separately** from [short-branch-verification-and-the-one-guess-compiler-barrier.md](short-branch-verification-and-the-one-guess-compiler-barrier.md) — generalizing Batch 141's parsimonious compiler lower bound to **arbitrary decision-preserving local compilers** (with completely arbitrary accepting multiplicities!) — in pure Lean 4.19.0 core ([ShortBranchVerificationAndOneGuessBarrier.lean](../lean/ShortBranchVerificationAndOneGuessBarrier.lean), `1,949` lines; ZERO imports, ZERO Mathlib, ZERO `sorry`/`admit`/`axiom`/`native_decide`, ZERO warnings) and independently audited ([short_branch_and_one_guess_barrier_audit.py](../audits/short_branch_and_one_guess_barrier_audit.py)).

## 1. Kernel-Verified Theorems in `ShortBranchVerificationAndOneGuessBarrier.lean`

1. **Pure-`Nat` Moser–Scheder Greedy Covering Codes & Exact `27^d` Binomial Peak (Zero Stirling, Zero Reals!):**
   - `exists_greedy_center`, `greedy_step_decay`, `greedy_cover_iter_exists`, `greedy_cover_complete`: double-counting averaging (`U.length * V ≤ countP (covers c) U * C.length`), exact pure-`Nat` decay (`R' * |C| ≤ R * (|C| - V)`), and full-cover existence whenever `|U| · (|C| - V)^T < |C|^T`.
   - **`moser_scheder_27_peak_bound`**: proves via unimodality of `(1 + 2)^{3d} = 27^d = ∑ C(3d, k) 2^k` (`binom_weighted2_le_peak`) that
     `27^d ≤ (3d + 1) · C(3d, d) · 4^d`,
     immediately yielding BOTH the ternary covering-code ratio `27^d / (C(3d, d)·2^d) ≤ (3d + 1)·2^d` (`b/3 + O(log b)` bits) AND **`moser_scheder_four_thirds_product_bound`**:
     `(2^{3d} · 2^d) · 27^d ≤ (3d + 1) · C(3d, d) · 4^{3d}`,
     exact pure-`Nat` proof of the Moser–Scheder rate `(4/3)^{3d}`!
2. **High-Degree Variable Degree Census & 3-CNF Restriction Semantics:**
   - `highDeg_count_mul_le_totalOcc`: on any duplicate-free variable list `V`, `|{v ∈ V : deg(v) > D}| · (D + 1) ≤ totalOcc F`.
   - `restrictCNF_sat_iff`: exact soundness and completeness of partial pinning.
3. **Disjoint Width-3 Clause Batching & Ternary Covering-Code Distance Drop (`Δ = d = b/3`):**
   - **`disjoint_batch_hamDist_drop`**: flipping one variable per clause across `b = 3d` variable-disjoint false 3-clauses via a radius-`d` ternary codeword strictly reduces Hamming distance to `x*` by `≥ d`:
     `hamDistBool n (flipVars (batchFlipList B c (3*d)) x) x* + d ≤ hamDistBool n x x*`.
   - **`disjoint_false_clauses_dist_lb`**: `b` disjoint false 3-clauses force `hamDistBool n x x* ≥ b ≥ d`, ensuring the `r ≥ d` check never discards a valid branch.
4. **Terminal-Phase Width-≤2 Repair & Shared Adaptive Bit Pool:**
   - `maximal_disjoint_pin_reduces_width` & `width2_invariant_preserved`: pinning a maximal disjoint set of `< b` false 3-clauses reduces all remaining false clauses to width `≤ 2`, and every subsequent single-variable pin preserves width `≤ 2` for all 3-CNF clauses!
   - **`terminalRepair_sound`** & **`terminalRepair_complete`**: exact soundness and `≤ r`-bit completeness of the executable terminal repair algorithm.
   - **`shared_bit_pool_sufficient`**: a single shared adaptive bit pool of `9d + R + maxBatches · (c3Bits - d)` bits covers every batch count `j` simultaneously.
5. **Unconditional One-Guess Compiler Barrier on BOTH Verdicts Separately:**
   - **`signed_descent_verdict_eq`** & **`find_cutoff_failure_constructive`** & **`one_guess_compiler_barrier_both_verdicts`**: **100% constructively** proves (zero Classical axioms!) that for ANY fixed locally bit-indexed compiler (NO parsimony assumption!) and EACH verdict `val ∈ {true, false}` separately, infinitely many instances at clock `t = g^k` (`k ∈ {2, 3}`) either blow up output length `M > t / log^B t` OR force `guessBudget(v) > g` — hence `53 · g < 22 · v + err` (`v > 2.40909 · g` occurring variables, `guess_cutoff_forces_variables`)!
6. **Live Kernel-Verified Witnesses (`sample_short_branch_and_one_guess_barrier_verified`):**
   - Exact 6-center radius-1 ternary cover of all `27` words in `{0,1,2}^3` AND all `343` nonempty target-true-literal triples achieving Hamming gain `≥ 1`;
   - Exact integer entropy bracket `4^{53} < 2^{22} · 3^{53}` and `2^{29} · 3^{70} < 4^{70}` (`53/22 < 1 / log₂(4/3) < 70/29`);
   - Live `terminalRepair` witness verified by `decide`.

## 2. Reproducing the Checks

```bash
lean lean/ShortBranchVerificationAndOneGuessBarrier.lean
python3 audits/short_branch_and_one_guess_barrier_audit.py
```
