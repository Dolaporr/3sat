# Batch 197: Whole-Output Range Avoidance from Hard-Table Blocks, Constructive Lautemann Shift Covering, & Unread-Word Covering Radii

## Summary

Batch 197 delivers a **`1,381`-line standalone pure Lean 4.19.0 core formalization** in
[`lean/WholeOutputAvoidanceAndHardTableBlocks.lean`](../lean/WholeOutputAvoidanceAndHardTableBlocks.lean),
independently audited by
[`audits/whole_output_avoidance_hard_table_audit.py`](../audits/whole_output_avoidance_hard_table_audit.py).

It completely supersedes the 32-line Mathlib+Choice stub `lean/AvoidanceTableBlocks.lean` and proves the mathematical core of [`notes/whole-output-avoidance-from-hard-table-blocks.md`](whole-output-avoidance-from-hard-table-blocks.md) — covering constructive block-witness assembly, deterministic binary prefix search, average-case far-output block bounds with majority-constant fallback, **constructive Lautemann shift-covering (`Σ₂` promise amplification)** via exact XOR-cube double-counting, and exact Hamming-ball covering-radius tradeoffs with the combined **`s + t · w`** unread-word + advice budget.

## Machine-Verified Theorems

| Section | Theorem | Statement |
| :--- | :--- | :--- |
| §2 Constructive Block Assembly & Hard-Table Omission | `assemble_constructive`, `blockWitnessDecoder_exact`, `exists_omitted_block_from_hard_table`, `binaryPrefixSearch_correct` | Choice-free assembly of per-block witnesses `Fin b → Fin D`; if no assembled block-witness + literal-tail decoder reproduces `Y` of length `b·m + r`, there constructively EXISTS a block `j < b` omitted by EVERY census witness `d : Fin D`, and `k`-query binary prefix search locates a certified block address. |
| §3 Average-Case Far-Output Block Bound | `majority_const_agreement`, `marked_excess_pure`, `agreeCount_hybrid_decomp`, `concatenated_block_decoder_agreement`, `far_blocks_bound_from_hard_table` | Using witness `d_j` on close blocks (`2·agree ≥ m + 2·gap`), the better constant bit (`≥ 1/2`) on non-close blocks, and literal bits on the `r`-bit tail achieves **`2·totalAgree ≥ (b·m + r) + 2·closeCount·gap + r`**. Hence any hard-table agreement cap `≤ M/2 + betaNum` forces **`closeCount · gap ≤ betaNum`**, guaranteeing far blocks whenever `betaNum < b · gap`. |
| §4 Constructive Lautemann Shift Covering | `finNatSum_xor_invariance`, `lautemann_small_set_cannot_cover`, `count_tuples_missing_z`, `lautemann_large_set_exists_cover` | Exact XOR translation invariance on `Fin (2^l)`: if `h · |A| < 2^l` (high agreement), NO `h`-tuple of shifts covers `Fin (2^l)`; by exact double-counting (`∑_u missCount(u) = 2^l · |A^c|^h`), whenever **`2^l · |A^c|^h < (2^l)^h`** (low agreement), there EXISTS an `h`-tuple of shifts covering **EVERY** `z ∈ Fin (2^l)`! |
| §5 Hamming-Ball Covering Radii & Unread-Word Budget (`s + t·w`) | `count_weight_eq_binom`, `count_weight_le_eq_ballSize`, `hammingBall_count_exact`, `covering_radius_omission`, `minimax_unread_word_avoidance`, `unread_words_couple_with_seed_budget` | Exact translation-invariant Hamming ball volume `ballSize m d = ∑_{j ≤ d} C(m, j)`; if `K · ballSize m d < 2^m`, some target avoids Hamming radius `d` from all `K` strings; exact `2^{s + t·w}` minimax avoidance for `t` unread `w`-bit words + `s` seed bits matching constructive Vandermonde-moment coupling onto covering codes. |
| §6 Live Witnesses | `sample_whole_output_avoidance_witnesses` | Kernel-decided values `ballSize 4 1 = 5`, `ballSize 8 2 = 37`, `ballSize 10 2 = 56`, Lautemann threshold, and 4-bit binary prefix search locating `11`. |
