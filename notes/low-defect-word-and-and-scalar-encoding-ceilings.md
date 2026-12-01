# Low-Defect Affine-Literal SAT Encoding Ceilings — Zero-Import Pure Lean 4 Verification (Batch 176)

- **Lean proof:** [LowDefectWordAndAndScalarEncodingCeilings.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/LowDefectWordAndAndScalarEncodingCeilings.lean) (`2,485` pure Lean 4.19.0 core lines, `101` theorems, `62` definitions, **0 imports**, **0 warnings**, **0 axioms/sorry/admit/Classical**)
- **Independent audit:** [low_defect_word_and_scalar_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/low_defect_word_and_scalar_audit.py) (**ALL 4 CHECKS PASSED**)
- **Completely replaces BOTH Mathlib-only upstream files in pure Lean 4 core:**
  - [AndFlatBranchCover.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/upstream-checks/AndFlatBranchCover.lean) (`150` lines, Mathlib)
  - [WordAndDefectCounting.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/upstream-checks/WordAndDefectCounting.lean) (`196` lines, Mathlib + `Std.Tactic.BVDecide`)
- **Supersedes:** [AndTetrahedronSlices.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/AndTetrahedronSlices.lean)
- **Kernel-verifies all three core notes:**
  - [what-one-word-and-costs-in-a-low-defect-sat-template.md](file:///home/ubuntu/np/sat-goal-nov28-q4/notes/what-one-word-and-costs-in-a-low-defect-sat-template.md)
  - [one-parity-defect-for-a-random-access-lookup.md](file:///home/ubuntu/np/sat-goal-nov28-q4/notes/one-parity-defect-for-a-random-access-lookup.md)
  - [two-parity-defects-for-independent-and-gates.md](file:///home/ubuntu/np/sat-goal-nov28-q4/notes/two-parity-defects-for-independent-and-gates.md)

## Verified Results (4 Pillars)

1. **§1. Zero-Error Nonlinear Gate Count (Replaces `AndFlatBranchCover.lean`):**
   - `local_repetition`: Three distinct points in `{000, 010, 100, 111}` have illegal ternary XOR.
   - `flat_card_le_pow2`: Constructive induction on `s` proving any duplicate-free list of `Word s` closed under ternary XOR legality has length **`≤ 2 ^ s`**.
   - `branch_cover_s_le_r` & `nonlinear_gate_count`: Any sound and complete `GateSystem A s r` computing `s`-bit bitwise AND with `r` simultaneous scalar AND equations satisfies **`s ≤ r`**.
2. **§2. Affine-Literal Low-Defect Counting Bound & Mixed Gate Tradeoff (Replaces `WordAndDefectCounting.lean`):**
   - Constructive `binomSum q h` and low-weight mask enumeration `hammingLeMasks q h` of exact length `binomSum q h`.
   - `count_with_label`: `4 ^ s ≤ (binomSum q h * 2 ^ (3 * h)) * T` for any tag space `Fin T`.
   - `count_bound`: `4 ^ s ≤ binomSum q h * 2 ^ (3 * h)` (affine-only).
   - `count_with_and_gates`: `4 ^ s ≤ (binomSum q h * 2 ^ (3 * h)) * 4 ^ r` with `r` simultaneous scalar AND gates.
3. **§3. Tetrahedron-Slice Subspace Classification, Exact One-Defect `2 · 4^{s-1}`, & Two-Defect `2^s`:**
   - `and_tetrahedron_slice_classification`: Direct Lean kernel verification over ALL `16` linear subspaces of `𝔽_2^3`, proving `maxCosetLegal E * 2 ^ (tangentDim E) ≤ |E|` on the AND tetrahedron `T = {000, 010, 100, 111}` (yielding `4^s ≤ 2^h · binomSum q h`), plus `tetrahedron_not_affine_plane`.
   - `one_defect_exact_lower_bound` & `one_defect_two_chain_sound_and_complete`: Exact lower bound **`2 · 4^{s-1} ≤ q`** (`2, 8, 32, 128` for `s = 1, 2, 3, 4`) AND matching `2 · 4^{s-1}`-clause two-chain construction, sound for unlimited defects and complete with **exact defect 1**.
   - `two_defect_g0_cleared_ineq`, `two_defect_bipartite_bound`, `two_defect_exact_even_and_odd_upper`: Cleared `16 · (1 + q + C(q, 2)) < 9 · 4^s` (`g = 0` case), bipartite bound `2^s - 1 ≤ q` (`g ≠ 0` case), and exact even-width attainment `2 · (2 · 4^{k-1}) = 2^{2k}` (odd: `5 · 2^{2k-1}`).
4. **§4. Exact Scalar One-Defect Ceiling `Q(f) ≤ 2^{a-1}`, Zero-Test Extremum, & Schulte-Geers Carry Bijection:**
   - `scalar_one_defect_upper_bound`: Constructive `2^{a-1}`-clause four-group selector template for ANY Boolean function `f : Bits a → Bool`, proving unlimited-defect soundness AND exact 1-defect completeness.
   - `zero_test_plane_odd_parity` & `scalar_odd_plane_lower_bound`: Proves `[x = 0]` has odd parity on every 2D address plane and forces **`2^{a-1} ≤ q`**, showing that the maximum scalar one-defect cost is attained by a one-scan zero test.
   - `schulteGeers_bijection` & `word_add_iff_and_and_pin`: Exact invertible linear carry transformation mapping `w`-bit modular addition `d = a + b (mod 2^w)` bijectively onto `G_{w-1} × {c_0 = 0} × Bool^2`, yielding exact one-defect cost `2 · 4^{w-2} + 1` (and `2 · 4^{r(w-1) - 1} + r` for `r` independent additions).

## Honest Scope Distinction

These results establish **exact structural ceilings and encoding lower bounds** for low-defect affine-literal SAT templates (including showing that even maximum-cost scalar zero tests and word-AND families admit `O(N / log N)` packed-scan RAM solvers). They do **not** by themselves yield an unconditional superlinear `3-SAT` time lower bound on unrestricted word RAMs.
