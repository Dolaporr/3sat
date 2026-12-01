# Ordinary 2-SAT Word-Matrix Transpose & Characteristic-Independent No-Ports Tape Complement Separation

**Batch 182 (Wave 30 Moonshot #2)** — Pure Lean 4.19.0 core formalization (`1,242` lines, zero imports, zero warnings):
- Proof: [`lean/TwoSatWordTransposeAndNoPortsTapeSeparation.lean`](../lean/TwoSatWordTransposeAndNoPortsTapeSeparation.lean)
- Audit: [`audits/two_sat_word_transpose_no_ports_audit.py`](../audits/two_sat_word_transpose_no_ports_audit.py) (**ALL 4 CHECKS PASSED**)

## What Was Kernel-Verified

This standalone proof supersedes BOTH `lean/TransposeEqualityTwoCNF.lean` and `lean/BundleSupportFilter.lean` and kernel-verifies all combinatorial, algebraic, and coding cores of:
- `notes/checking-a-word-transpose-with-two-clauses-per-cell.md`
- `notes/tape-time-under-complement.md`

### 1. Exact 2-SAT Word-Matrix Transpose Equivalence
- `transposeTwoCNF_unsat_iff_eq`: For arbitrary `t × t` word matrices `A, B`, the two-clause-per-cell 2-CNF with backbone `p_0, ..., p_{t²}` is **UNSAT iff `B = Aᵀ`** (`∀ i < t, ∀ k < t, A i k = B k i`).
- `binary_pin_equiv` & `ternary_extension_equiv`: Expressing unit pins as `(u ∨ z) ∧ (u ∨ ¬z)` and extending binary clauses to proper 3-CNF clauses `(a ∨ b ∨ z) ∧ (a ∨ b ∨ ¬z)` preserves satisfiability identically.

### 2. Orientation Barrier — Positive-on-Equality Kraft Inequality
- `positive_on_equality_disjoint`, `orientation_kraft_ineq`, `kraft_short_name_fraction`, & `communication_rectangle_kraft`: If independent chunks `R(A)` and `C(B)` give a satisfiable conjunction iff `A = B`, diagonal model sets are pairwise disjoint, giving cleared Kraft inequality `∑_A 2^(N - v_A) ≤ 2^N` (and `≤ 2^c * 2^N` with `c`-bit communication), so at most a `2^(-d)` fraction of `2^V` diagonals can have `v_A ≤ V - d`.

### 3. Missing-Shift Normalization Obstruction
- `punctured_cube_all_shifts_needed` & `two_shifts_cover_punctured_cube`: On the punctured cube `G = {0, ..., M - 1} \ {0}`, any signed shift weighting `λ` producing a nonzero constant sum `∑_S λ_S · 1_G(A ⊕ S) = c` on every `A < M` must assign the SAME nonzero weight to ALL `M = 2^V` shifts — even though TWO shifts (`0` and `1`) already cover every point!

### 4. Tensor-Product Distance Amplification & Exact Freivalds Detection
- `tensor_product_code_distance`: Row-code distance `≥ d` amplifies along both axes to `≥ d²` differing output words.
- `tensor_code_transpose_commute`: Exchanging internal lanes `(p, q)` commutes the tensor-product encoder with transposition identically.
- `random_cell_map_late_partners_bound`: Cleared-integer counting of late far partners under random invertible cell maps (`E_num * D_den ≤ 2 * P * U_num`).
- `freivalds_xor_fingerprint_exact_half`: Over `𝔽_2`, for EVERY nonzero `t`-bit vector `d`, EXACTLY `2^(t - 1)` of the `2^t` random `u` yield odd inner product `⟨u, d⟩ = 1`.

### 5. Characteristic-Independent Bundle-Support Filter Over ANY Ring/Field
- `multilinear_full_coeff_nonvanishing`: Iterated Boolean finite-difference extraction `boolDiff R E P` over ANY `RingOps F` (char `0`, `2`, `p`, ...) proves that any multilinear polynomial with nonzero full-support coefficient is nonzero at some Boolean point.
- `bundle_filter_nonzero_exists` & `bundle_filter_common_averaging`: Fixing arbitrary external filter bits outside a uniquely occurring nonzero-weight labeling `λ*` leaves at least `1` of the `2^E` active filter choices nonzero, yielding a single deterministic `{0, 1}` filter table preserving `|S| ≤ 2^E * |retained|`.

### 6. `coNTIME_tape(n)` Complement Offsets & Amortized Binary Carries
- `complement_offset_bijection`: Exact disjointness, bounds `< 2^(2h+1)`, and base-`2^h` decoding of `idxA(i, j) = i * 2^h + j` and `idxB(i, j) = 2^(2h) + j * 2^h + i`.
- `bitFlips_potential` & `binary_counter_amortized_carries`: Exact potential identity `natSum bitFlips k + popcount k = 2 * k`, proving `natSum bitFlips k ≤ 2 * k` amortized tape head moves.

## Scope & Scientific Honesty
These results formalize the exact 2-SAT reduction, orientation Kraft barrier, punctured-cube shift obstruction, tensor-code distance, Freivalds exactness barrier, characteristic-independent bundle-support filter, and `coNTIME_tape(n)` linear-time verifier. The `Ω(n √log n)` multitape time lower bound and `NTIME_tape(n) ≠ coNTIME_tape(n)` separation remain conditional on the no-ports geometric hypothesis (implied by Weak ETH in characteristic zero), and a word RAM decides these transpose instances in linear time.
