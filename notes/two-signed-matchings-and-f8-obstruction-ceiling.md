# Batch 163: Two Signed Matchings, `𝔽_8` Clause-Duplication Induction, & General Obstruction Codimension Ceiling (`dim W ≤ q - t`)

## Summary

Batch 163 delivers a `1,847`-line, zero-import pure Lean 4.19.0 core formalization in
[`lean/TwoSignedMatchingsAndF8ObstructionCeiling.lean`](../lean/TwoSignedMatchingsAndF8ObstructionCeiling.lean),
independently audited by
[`audits/two_signed_matchings_f8_audit.py`](../audits/two_signed_matchings_f8_audit.py).

It completely supersedes the 61-line `lean/SignedMatchingCore.lean` stub and machine-verifies ALL FIVE mathematical pillars (including every previously manuscript-only quotient-space, counting, blocking-set, sharp single-scope, and general codimension-ceiling theorem!) of
`notes/hiding-a-growing-sat-core-in-two-signed-matchings.md`.

## Machine-Verified Theorems

| Section | Theorem | Statement |
| :--- | :--- | :--- |
| §1 Two-Matching Encoding | `matching_elimination_iff` | Eliminating intermediate matching `y` from `y_{σ(i)} = o_i ⊕ a_i` and `o_{τ(j)} = y_j ⊕ b_j` (`τ = π ∘ σ⁻¹`, `b_{σ(i)} = s_i ⊕ a_i`) holds **iff** `δ o = s`. |
| §1 Solution Fibers | `coboundary_solution_bijection` | When `s = δ p`, `δ o = s` **iff** `o ⊕ p` is constant on every cycle of `π` (bijection with the `2^v` variable assignments). |
| §1 Uniform Marginals | `presentation_map_left_inv`, `presentation_map_right_inv` | Explicit two-sided inverse between `(σ, a)` and `(τ, b)` for fixed `(π, s)`: BOTH private parts have the EXACT SAME uniform marginal distribution for every source formula (SAT or UNSAT) of size `m`. |
| §1 Mandatory `2m` Flips | `cycle_parity_zero_of_coboundary`, `single_pin_flip_breaks_cycle_unsat`, `unread_pin_contradicts_correctness` | Along any cycle of `π`, `xorCycle π (δ o) = false`; flipping ANY single sign pin in `a` or `b` makes the cycle XOR `true` (UNSAT), forcing every correct RAM solver to read ALL `2m` designated pins (`Ω(N / log N)` steps). |
| §2 Diagonal Rectangles | `accepting_rect_implies_diff_subset`, `diff_subset_realized_by_accepting_rect`, `diagonal_rect_card_le_T` | Exact characterization `s + B + B ⊆ T` of accepting diagonal slices `B`, realizing rectangle `B × (s ⊕ B)`, and injective cardinality bound **`|B| ≤ |T|`**. |
| §2 Union Bound | `countBelow_fixed_assign_eq_seven_pow`, `clause_union_bound_nat` | Every fixed assignment satisfies **EXACTLY `7^q`** of the `8^q` polarity signings, yielding the pure-`Nat` union bound **`|SAT_signings| ≤ 2^v · 7^q`** (`ρ ≤ 2^v (7/8)^q`). |
| §2 Linear Obstruction Entropy | `obstruction_rect_card_bound` | For ANY linear obstruction `W` at `s` (`(s + W) ∩ T = {s}`) and ANY accepting diagonal slice `B`, **`|B| · |W| ≤ 2^m`** (forcing `≥ log₂ |W|` bits of transcript entropy). |
| §3 Constructive `𝔽_8` Induction | `f8_nonzero_hits_all_patterns`, `f8_zero_preserves_sat`, `f8_eight_copy_direct_sum_independence` | Complete constructive field arithmetic of `𝔽_8 = GF(2)[x]/(x³ + x + 1)`: `d ≠ 0` forbids ALL 8 variable assignments (UNSAT), `d = 0` preserves exact SAT verdict, and `lift(old, d)` is variable-constant **iff** `old` is variable-constant AND `d = 0` — raising obstruction dimension **`D → D + 3q`**! |
| §3 Multi-Round & Blocking Set | `f8_multi_round_dim_growth`, `f8_blocking_set_d1_lb`, `f8_blocking_set_7d_plus_1_hits_all` | Exact multi-round growth **`7(D_l - D_0) = 3(8^l - 1)q`**, pigeonhole lower bound `< 8` rows cannot cover `𝔽_8` at `d = 1`, AND constructive `(7d + 1)`-row affine blocking set `{0} ∪ {c · e_i}` hitting EVERY `α ∈ 𝔽_8` for EVERY nonzero `t ∈ 𝔽_8^d`! |
| §4 Sharp 8-Clause Maxima | `xorAll8_const_shift_invariant`, `unsat_8clause_xor_zero`, `identical_baseline_codim3_always_sat`, `nonzero_xor_baseline_halfspace_always_sat`, `any_sat_baseline_avoid_unsat_half_bound` | Every UNSAT 8-clause single-scope signing is a permutation of `𝔽_8`, hence has `xorAll8 = 0` (variable-flip invariant): all-identical baseline has sharp max diagonal mass **`2^{-v-3}`**, while ANY nonzero-XOR baseline has sharp max diagonal mass **`2^{-v-1}`** on the exact same topology! |
| §4 General Superlinearity Ceiling | `subspace_coset_product_le`, `linear_image_card_ge`, `general_obstruction_codim_ceiling`, `affirmative_subspace_always_sat` | **The General Linear Obstruction Ceiling:** fixing 1 true literal per clause (touching `t` variables), the affirmative subspace `A_aff` (`|A_aff| = 2^{m-q}`, `|A_aff ∩ ker δ| = 2^{v-t}`) is always SAT and disjoint from EVERY linear obstruction `W ⊆ V`, proving **`|W| ≤ 2^{q - t}`** (`dim W ≤ q - t`) AND an accepting diagonal rectangle of relative mass `≥ 2^{-(v + q - t)}`! |
| §5 Live Witnesses | `sample_two_signed_matchings_f8_verified` | Kernel-decided witnesses for all 7 `𝔽_8*` inverses & bijections, rounds `l = 0..3`, 15-row `𝔽_8^2` blocking set, and nonzero-XOR codim-1 half-space. |

## Strategic Implication for Unrestricted-RAM `3-SAT`

While the `𝔽_8` clause-duplication induction genuinely grows certified linear obstructions inside `V` (`D → D + 3q`, `D_l = D_0 + 3(q_l - q)/7`) while keeping both private marginals completely uniform, **`general_obstruction_codim_ceiling`** proves that EVERY linear obstruction `W ⊆ V` is strictly capped at **`dim W ≤ q - t`** (at most linear in the clause count `q`, which already occupies `Θ(q log q)` encoded bits). Consequently, pure sign-obstruction dimension alone cannot exceed linear encoded time on unrestricted RAMs; breaking past linear time requires charging the **recovery and nonlinear decision cost of the hidden growing SAT core** itself.
