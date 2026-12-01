# Binary Evaluation Divisibility, Parity-Query Fibers, & Sharp Ternary-SAT Density Spectrum (Batch 179)

- **Lean proof:** [BinaryDivisibilityParityFibersAndDensitySpectrum.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/BinaryDivisibilityParityFibersAndDensitySpectrum.lean) (`931` pure Lean 4.19.0 core lines, **0 imports**, **0 warnings**, **0 axioms/sorry/admit/Classical**)
- **Independent audit:** [binary_divisibility_density_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/binary_divisibility_density_audit.py) (**ALL 4 CHECKS PASSED**)
- **COMPLETES `14 / 14` (`100%`) ZERO-IMPORT PURE LEAN 4.19.0 CORE REPLACEMENT OF EVERY SINGLE MATHLIB FILE IN `upstream-checks/`** by replacing the final two files:
  - [BinaryEvaluationDivisibility.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/upstream-checks/BinaryEvaluationDivisibility.lean) (`91` lines, Mathlib)
  - [ParityQueryFiber.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/upstream-checks/ParityQueryFiber.lean) (`73` lines, Mathlib)
- **Kernel-verifies the sharp normalized ternary-SAT spectrum & 4-edit threshold in:**
  - [the-first-three-normalized-densities-of-ternary-sat.md](file:///home/ubuntu/np/sat-goal-nov28-q4/notes/the-first-three-normalized-densities-of-ternary-sat.md)
  - [joint-edits-at-the-sharp-model-density-threshold.md](file:///home/ubuntu/np/sat-goal-nov28-q4/notes/joint-edits-at-the-sharp-model-density-threshold.md)

## Verified Results (4 Sections)

1. **§1. Binary Polynomial Evaluation Divisibility (`BinaryEvaluationDivisibility.lean` Replacement):**
   - `BinaryEvalSystem P K` & `generator points` (LCM of minimal polynomials):
     - **`vanishes_iff_dvd`**: `(∀ a ∈ points, pEval a p = 0) ↔ generator points ∣ p`;
     - **`identical_evaluations_iff`**: `(∀ a ∈ points, pEval a p = pEval a q) ↔ generator points ∣ (p + q)`;
     - **`generator_ne_zero`**, **`bounded_kernel`**, and **`detects_all_iff`**: exact detection threshold `(∀ p, degLt T p → vanishes → p = 0) ↔ T ≤ natDeg (generator points)`!
2. **§2. Parity-Query Fibers Over ANY Characteristic-2 Field (`ParityQueryFiber.lean` Replacement):**
   - Constructive pigeonhole (`pigeonhole_collision` → `exists_nonzero_ker_of_short`) proving every `𝔽_2`-linear map `f : Bits d → Bits k` with `k < d` has a nonzero kernel element `z ≠ 0`.
   - Constructive fixed-point-free involution pairing (`even_length_of_fpf_involution`) proving **`even_fiber_of_nonzero_ker`** and **`even_fiber_of_fewer_queries`**: EVERY fiber has even cardinality!
   - **`transcript_sum_zero`** & **`weighted_fibers_cannot_isolate`**: over ANY `Char2Field R`, NO finite weighted sum of `< d`-query linear transcript indicators can equal the point indicator `[x = target]`!
3. **§3. Sharp Normalized Ternary-SAT Density Spectrum (`1, 46/49, 13/14`) & `6/7` Accumulation Point:**
   - `ternary_density_spectrum_exact`: Kernel-verifies the three sharp witness formulas (`7/8`, `23/32`, `13/16` at `τ = 1, 2, 1`), `(46/49)^2 < 13/14`, the genuine gap `13/14 < 320/343 < 46/49`, AND the exact five-edit shared-pin slice gap `26/49 = 5K - 6/2401` vs `(4/7)(46/49) = 5K + 8/2401` (`K = (4/7)^4`).
   - `petal_accumulation_to_six_sevenths`: Proves for EVERY `L ≥ 1` that the `L`-petal normalized density `(3 · 2^L + 1) / (7 · 2^{L-1})` is strictly above `6/7` and strictly decreasing toward `6/7`.
4. **§4. Sharp Four-Edit Joint 3-SAT Control Gadget (`D(E) = 4 (4/7)^4`):**
   - `four_edit_gadget_complete_verification`: Exhaustive Lean kernel check over all `128` control assignments, all `16` edit masks, and all `64` transversal subsets verifying the 4 disjoint size-8 easy subcubes, preservation under all `15` proper edit subsets, unique `d = 0` hard model after all `4` edits, and exact `τ_control = 4`!

## Honest Scope Distinction

These results complete the **100% (`14 / 14`) zero-import pure Lean 4.19.0 core replacement of every Mathlib proof in `upstream-checks/`** and kernel-verify both characteristic-2 query-fiber obstructions and the sharp ternary-SAT density spectrum / four-edit threshold. They do **not** establish an unconditional superlinear `3-SAT` time lower bound on unrestricted word RAMs.
