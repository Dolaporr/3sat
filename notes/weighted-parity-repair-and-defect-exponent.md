# Batch 198: Weighted Repair of Adversarial Parity Witnesses & Parity-Defect Exponent Obstructions

## Summary

Batch 198 delivers a **`1,108`-line standalone pure Lean 4.19.0 core formalization** in
[`lean/WeightedParityRepairAndDefectExponent.lean`](../lean/WeightedParityRepairAndDefectExponent.lean),
independently audited by
[`audits/weighted_parity_repair_defect_audit.py`](../audits/weighted_parity_repair_defect_audit.py).

It completely supersedes the 51-line `import Std` stub `lean/WeightedParityVote.lean` and proves the core combinatorial, algorithmic, and obstruction theorems of BOTH:
- [`notes/weighted-repair-of-adversarial-parity-witnesses.md`](weighted-repair-of-adversarial-parity-witnesses.md), and
- [`notes/the-parity-defect-exponent-on-proper-sat-wirings.md`](the-parity-defect-exponent-on-proper-sat-wirings.md).

## Machine-Verified Theorems

| Section | Theorem | Statement |
| :--- | :--- | :--- |
| §1 Disjoint-Row-Pair Cancellation & Anchor Pigeonhole | `pair_xor_cancels_key`, `disjoint_pairs_corrupt_le_defect`, `anchor_pigeonhole_and_preliminary_bound` | Pairing two 3-clauses sharing `(v1, v2)` cancels `u v1, u v2` whenever both rows have odd literal parity; `H` even-parity rows corrupt `≤ H` disjoint paired edges; across `L ≥ 1` anchors, some anchor sees `≤ H / L` corruptions and bounds wrong preliminary labels by **`W · L · T ≤ 2 · H`**. |
| §2 Weighted Majority Charge & Flip Budget | `correct_count_pure`, `lost_margin_pure`, `sum_charges_pure`, `weighted_total_degree_charge_bound`, `high_degree_flip_count_bound` | Zero-Std replacement of `WeightedParityVote.lean`: every variable `x` (`d_x > J`) with vote margin `etaNum · d_x ≤ etaDen · margin_x` losing/tying majority charges `margin_x ≤ 2 · err_x`, yielding **`etaNum · totalWrongDegree ≤ 2 · etaDen · H`** and high-degree flip count **`W_hi · etaNum · J' ≤ 2 · etaDen · H`**. |
| §3 Bounded-Flip 3-SAT Clause Branching (`≤ 3^r`) | `clauseBranchSearch_sound`, `clauseBranchSearch_complete`, `clauseBranchLeaves_le_pow3` | Complete formal verification of Dantsin-style bounded-flip 3-SAT clause search: every returned assignment satisfies `cnf` (soundness), every promised model within Hamming distance `≤ r` on unfixed variables is guaranteed to be found (completeness), and the search visits at most **`3^r`** leaves! |
| §4 Uniform-Seven Planted Parity Counts | `uniform_seven_even_parity_counts` | Exhaustive verification over all 64 `(u, v)` pairs: across the 7 satisfying sign triples for planted `u`, every competing `v` has **EXACTLY `3/7`** even-parity rows when `parity(u ⊕ v) = 0` and **`4/7`** when `parity(u ⊕ v) = 1` — proving large defect (`≥ q/4`) alone cannot force slow runs. |
| §5 Coordinate-Readout & Toggle-Sensitivity Obstructions | `disjoint_triples_realize_all_four_pairs`, `surjective_coord_readout_injective`, `lipschitz_single_signing_defect_lb`, `path_distance_le_sum_steps`, `unique_model_toggle_sensitivity_tradeoff`, `arbitrary_readout_parity_ball_inclusion` | Across the `7^t` models of `t` disjoint positive 3-clauses, every pair of distinct coordinates realizes all 4 bit pairs (forcing injective `3t`-variable coordinate readouts), complementary models (`001` vs `110`) force **`2 · H ≥ P_min`** under `b`-Lipschitz readouts, and walking from `a` to `ā` by single-bit toggles proves **`P_min ≤ 2 · H + ∑ steps`** (`2H + 3t Δ ≥ Ω(k t log t)`) plus the arbitrary-readout ball radius **`H + D_ball`**! |
| §6 Live Witnesses | `sample_weighted_parity_repair_witnesses` | Kernel-decided `3/7` & `4/7` counts, bounded-flip clause search success, and `≤ 9` leaf count witness. |
