# Shuffled 4-Cube Cycle Banks (5-vs-6 Omission Threshold) & Sharp Radius 2-vs-3 Affine Insertion Boundary

**Batch 187 (Wave 31 Moonshot #2)** — Pure Lean 4.19.0 core formalization (`565` lines, zero imports, zero warnings):
- Proof: [`lean/CubeCycleThresholdAndAffineInsertionRadius.lean`](../lean/CubeCycleThresholdAndAffineInsertionRadius.lean)
- Audit: [`audits/cube_cycle_affine_radius_audit.py`](../audits/cube_cycle_affine_radius_audit.py) (**ALL 4 CHECKS PASSED**)

## What Was Kernel-Verified

This standalone proof supersedes the kernel cores of BOTH `lean/GrayCycleBankClosure.lean` and `lean/GuardedAffineSubdivision.lean`, verifying all core theorems of:
- `notes/shuffled-four-cube-cycle-banks-in-ordinary-sat.md`
- `notes/affine-insertion-at-a-clause-of-an-ordinary-3cnf.md`

### 1. Shuffled 4-Cube Cycle Banks — Exact 5-vs-6 Omission Threshold
- `gray_six_omission_exact_one`, `single_mask_three_bank_pin_unique`, & `four_atom_clause_parsimonious`:
  - Reflected 4-bit Gray cycle omitting `{2, 3, 6, 7, 14, 15}` enforces `p = 0 ∧ exactOne(x, y, z)`;
  - Omitting `{0, 9, 10, 15}` (4 omissions) enforces 4-way equality `x₀ = x₁ = x₂ = x₃`;
  - Single duplicated-coordinate 6-omission mask `{0, 1, 3, 4, 7, 8}` (bit 2 complemented) enforces `D(x, x', y, z) = [x = x'] ∧ exactOne(x, y, z)`, with its 3-bank incidence-2 pin forcing a unique assignment;
  - 3-atom anchor `E(t, f, g) ∧ E(t, f, h) ∧ E(t, g, h)` forces `(t = 1, f = g = h = 0)`, and the 4-atom clause compiler `E(z, X, a) ∧ E(z, Y, b) ∧ E(a, b, c) ∧ E(z, !L, d)` is 100% parsimonious (strictly unique witness `(z, a, b, c, d)` iff `X ∨ Y ∨ L`).
- `nonbijunctive_six_mask_three_rotations_exact_one`: Intersecting ANY non-bijunctive 6-omission 3-bit projection `T` with its two cyclic coordinate rotations produces `exactOne` identically.
- `synchronous_rounds_monotone_subsumption` & `gray_orbit_counts_and_first_round_witness`: General cross-bank monotonicity induction transferring 6-round local subsumption to arbitrary shuffled multi-bank files, plus exact orbit census (`1,344` undirected = `2,688 / 2`), `6,885` masks at `≤ 5` omissions, and `{0, 7}` UNSAT verification.

### 2. Sharp Hamming-Radius Boundary (Radius 2 vs Radius 3) for Affine Insertion in Proper 3-CNF
- `affine_rule_uniqueness_iff_sat`: Under the weight-1 ball at `b = false`, `t = x ⊕ y` is the unique valid affine substitution for `(x ∨ y) ↔ (x ∨ t) ∧ (t ∨ y)` IFF `∃ z, H true z`.
- `radius_two_paired_3cnf_equiv`: Paired-variable 3-CNF accepts EVERY Hamming weight-`≤ 2` assignment at `b = false` while matching arbitrary proper 3-CNF `F` at `b = true`, with single-bit ASCII edit `'3' ^ '1' = 2` and 7-clause false-anchor pinning.
- `radius_three_falsifier_weight_le_three`: Every non-tautological width-`≤ 3` clause on `z` has a falsifier of Hamming weight `≤ 3`, so a radius-3 promise at `b = false` forces every clause to contain `¬b` and collapses `H(true, z)` to linear-time 2-SAT.
- `dense_model_disjoint_triples_bound`: Cleared density bound `models · 8^t ≤ 2^N · 7^t` (`μ ≤ (7/8)^{k - r}`), bounding the `7^k` 2-SAT backdoor tree by `O(N · 7^r · μ^{-log 7 / log(8/7)})`.

## Scope & Scientific Honesty
These results establish sharp tractability vs NP-completeness thresholds (`≤ 5` vs `6` cycle-bank omissions; radius `2` vs radius `3` Hamming balls under one-bit edits; positive-density clause edits). They do not establish a superlinear unrestricted RAM time lower bound for `3-SAT`.
