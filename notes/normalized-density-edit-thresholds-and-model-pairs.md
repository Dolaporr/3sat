# Normalized Model-Density Edit Thresholds (`(4/7)^4`), Joint-Edit Gaps, & Two-Model Complementary Pairs

**Batch 188 (Wave 31 Moonshot #3)** — Pure Lean 4.19.0 core formalization (`376` lines, zero imports, zero warnings):
- Proof: [`lean/NormalizedDensityEditThresholdsAndModelPairs.lean`](../lean/NormalizedDensityEditThresholdsAndModelPairs.lean)
- Audit: [`audits/normalized_density_edit_thresholds_audit.py`](../audits/normalized_density_edit_thresholds_audit.py) (**ALL 4 CHECKS PASSED**)

## What Was Kernel-Verified

This standalone proof supersedes BOTH `lean/OneBitClauseDensityThreshold.lean` and `lean/NormalizedDensityModelPair.lean`, verifying all core theorems of:
- `notes/a-sharp-density-threshold-for-one-physical-sat-edit.md`
- `notes/a-gap-below-the-joint-edit-threshold.md`
- `notes/two-models-from-positive-normalized-density.md`

### 1. Sharp One-Edit Threshold `(4/7)^4` & Exact Equality Gadgets
- `transversal_pin_cylinder_cleared`: Exact cleared identity `2^(-j) · (7/8)^(τ - j) = (4/7)^j · (7/8)^τ` (for `j ≤ τ`) and `2^(-j) ≤ (4/7)^j · (7/8)^τ` (for `τ ≤ j`).
- `one_edit_four_pinned_literals`: Any model of `(old ∨ a ∨ b)` falsifying `(new ∨ a ∨ b)` uniquely pins all four literals (`old = true, new = false, a = false, b = false`).
- `one_edit_control_and_occurrence_gadgets` & `one_edit_exact_equality_density`: Exact 4-control uniqueness on `E` vs `F`, occurrence gate, hard private pinning, and exact density `D(E) = 2^(-4)(7/8)^m / (7/8)^(m + 4) = (4/7)^4`.

### 2. Joint-Edit Density Gap `(r - 3/49)K < D(E) < rK` & 5/6-Edit Thresholds
- `joint_edit_gap_trichotomy`: Proves `M / 16 > 3M / 49` (`49 > 48`) and excludes EVERY UNSAT formula from `(r - 3/49) K < D(E) < r K`.
- `two_edit_endpoint_and_common_pin_thresholds`: Exact two-edit no-common-pin endpoint `(2 - 3/7) K`, 6-edit `j ≥ 1` elimination `(6 - 3/7)(4/7)^4 > 4/7` (`9984 > 9604`), 5-edit `j ≥ 2` elimination `(5 - 3/49)(4/7)^4 > (4/7)^2` (`61952 > 38416`), and binary matching factor `(3/4)/(7/8) = 6/7`.

### 3. Positive Normalized Density Model Pair
- `ternary_block_three_complementary_pairs`: Every forbidden 3-bit pattern leaves EXACTLY `6` allowed patterns forming `3` complementary pairs `(x, x ⊕ 7)`.
- `independent_block_loss_multiplication`: Cleared product-measure bounds for independent `(48/49)` two-block constraints and `(6/7)` narrowed single blocks.
- `missed_edit_forces_four_agreements`: If neither of two models `α, β` of `E` satisfies the edited clause, `α` and `β` MUST agree on all four distinct variables.
- `post_edit_normalized_density_margin`: Cleared transfer `D(F) ≥ (7/8) · (D(E) - (4/7)^4)` for all `τE ≤ τF + 1`.

## Scope & Scientific Honesty
These results establish sharp model-density thresholds, joint-edit gaps, and linear-time solvers above positive normalized density `D(G) ≥ d` (and down to `c (log N)^{-η}`). They do not yield an unconditional superlinear unrestricted RAM time lower bound for `3-SAT`.
