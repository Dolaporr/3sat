# Hidden Word Opcode and Local Verification Gap Barrier (Batch 169)

Zero-import pure Lean 4.19.0 core formalization of
[hidden-word-opcode-and-local-verification-of-a-gap.md](hidden-word-opcode-and-local-verification-of-a-gap.md), completely superseding the 42-line stub `lean/HiddenOpcodeRounds.lean`:

- **Proof:** [HiddenWordOpcodeAndLocalVerificationBarrier.lean](../lean/HiddenWordOpcodeAndLocalVerificationBarrier.lean) (`1,159` lines, 0 imports, 0 forbidden tokens, 0 warnings)
- **Audit:** [hidden_word_opcode_barrier_audit.py](../audits/hidden_word_opcode_barrier_audit.py) (`ALL 4 CHECKS PASSED`)

## Kernel-Verified Results

1. **Surviving Directed-Path Round Induction & `≥ d - R ≥ d / 2` Unqueried Genuine Suffix (§1):**
   - `surviving_path_strict_rounds` & `suffix_completely_unqueried`: On any surviving directed path of length `d` avoiding early-guess set `E`, queried genuine keys form an initial prefix with strictly increasing rounds (`i + 1 ≤ r_i`), so every vertex at index `i ≥ R` is unqueried.
   - `unqueried_suffix_count_lb`: Guarantees at least `d - R` (`≥ d / 2` when `2R ≤ d`) unqueried genuine keys on the surviving path.
   - `flag_edit_preserves_genuine_keys` & `flag_edit_marked_step_count`: Formalizes the deterministic `O(T)` topological DAG evaluator (`TopDag`) and proves that flipping flags on any subset `S` of genuine keys leaves every genuine label and genuine key identical while producing `|S|` marked steps in the genuine run.

2. **Simultaneous Multi-Cell Flag-Edit Transcript Coupling & Soundness Collapse (§2):**
   - `simultaneous_multi_edit_same_transcript`: Generalizes single-cell oracle invariance to arbitrary simultaneous multi-cell edits `S`, proving both the full query-reply transcript `traceOf` and the final output `answer` are unchanged whenever `tree` misses `S`.
   - `soundness_collapse_half`: Cleared-integer proof over a finite tape space `Ω` that completeness `≥ 2/3` (`3 · acceptOld ≥ 2 Ω`) and hit probability `≤ 1/6` (`6 · hitS ≤ Ω`) force `2 · acceptNew ≥ Ω` (`Pr[accept(new)] ≥ 1/2`), breaking `2/3` rejection soundness on the NO table.

3. **Cleared-Integer Early-Guess Binomial & `J = 24 T` Sampling Union Bounds (§3):**
   - `choose_le_pow`, `early_guess_union_bound`, `early_guess_alphabet_margin`: Proves `2^{proofBits} · choose M e < (A - M)^e` from `2^{proofBits} · (2 M)^e < A^e`, and verifies `2 · (2 T^6) · 2^{9 h} ≤ 2^{16 h}` (`T ≤ 2^h`, `h ≥ 2`).
   - `sampling_base_step` (`64 · 5^{24} < 6^{24}`) & `sampling_union_bound_24T`: Exact pure-`Nat` proof of `2^{1 + proofBits} · 2^T · 5^{24 T} < 6^{24 T}` for ALL `T ≥ 1` and `proofBits ≤ 3 T`.

4. **Valiant's Binary-Level Depth-Reduction Upper Bound (Scope Check #1, §4):**
   - `msbDiff_spec`, `deleteBitMask_lt_pow2`, `valiant_delete_bits_strictly_increasing`: Proves deleting masked bit positions keeps every non-deleted edge strictly increasing (`deleteBitMask mask b u < deleteBitMask mask b v < 2^{keptCount mask b}`).
   - `valiant_residual_path_length_le_pow2`: Bounds every residual directed path length by `2^{b - k}`.
   - `valiant_k_least_frequent_bound`: Exact pigeonhole inequality `b · sumK ≤ k · E` (`≤ 2 T k / ⌈log₂ T⌉` marked heads for indegree-`≤ 2` DAGs).

5. **Low-Degree Algebraic Scope Check #2 & Relative `NTIME(O(T)) ≠ DTIME(O(T))` Diagonal (§5):**
   - `low_deg_poly_unique_from_low_weight`: Any degree-`≤ s` multilinear Boolean polynomial is uniquely determined by its evaluations at Hamming weight `≤ s`.
   - `marked_row_diagonal_separation`: Constructive pigeonhole (`T < T²` for `T ≥ 2`) guaranteeing an unqueried cell `p* < T²` whose marking preserves the deterministic `T`-step output while flipping the nondeterministic verdict.
