# Linear Quantifier-Block Elimination & Unrestricted-RAM Travel / Head-Span Bounds (Batch 199)

**Batch 199 (Wave 33 Moonshot #4)** delivers [LinearQuantifierEliminationAndRamTravelBounds.lean](../lean/LinearQuantifierEliminationAndRamTravelBounds.lean) (`1,866` lines, `89` kernel-verified theorems in pure Lean 4.19.0 core — zero imports, zero `Std`, zero `Classical`, zero `sorry`/`axiom`/`native_decide`, zero warnings) together with [linear_quantifier_ram_travel_audit.py](../audits/linear_quantifier_ram_travel_audit.py) (all 4 checks passing).

This standalone formalization **completely supersedes** both legacy `Std`+`Classical` stubs ([LinearElimination.lean](../lean/LinearElimination.lean) and [WordCutTravel.lean](../lean/WordCutTravel.lean)) and machine-verifies the complete mathematical cores of [linear-quantifiers.md](linear-quantifiers.md) and [travel-in-actual-sat-ram-runs.md](travel-in-actual-sat-ram-runs.md).

## Verified Theorems

### 1. Constructive Quantifier-Block Elimination & Multilevel `F^r`-Checkpoint Reachability
- **Choice-free quantifier absorption (`absorb_all_bool`, `absorb_some_bool`, `absorb_all_dec`, `absorb_some_prop`, `collapse_forall_exists`, `collapse_exists_forall`):** When a deterministic SAT RAM has a unique verdict on every pinned input `u` with locally checkable transcripts `ver` (for `true`) and `ref` (for `false`), an outer universal block absorbs the refutation check universally (`(∀ u, verdict u = true) ↔ ∀ u w, ref u w = false`) and an outer existential block absorbs the verification check existentially — collapsing alternating `∀∃`/`∃∀` pairs with zero excluded middle.
- **Exact `r`-level `F^r`-checkpoint equivalence (`hasPath_pow_iff_multilevel`):** For every branching factor `F` and depth `r`, exact `F^r`-step reachability `HasPath step s t (F ^ r)` holds iff the `2r`-alternation checkpoint formula `MultilevelCheckpoint step F r s t` holds.
- **Clock-augmented idle-move padding (`accepting_hasPathLe_iff_padded_exact`, `accepting_hasPathLe_iff_multilevel`):** Augmenting configurations with a clock `c ≤ T` and idle self-loops on accepting states gives exact equivalence between `≤ T`-step accepting runs and exact `F^r`-step multilevel checkpoint formulas whenever `T ≤ F^r`.
- **Uniformity bootstrap & optimal `√(L log₂ H)` tradeoff (`log_size_bootstrap_invariant`, `isqrt_spec`, `optimal_branching_tradeoff`):** Proves the bootstrap cap invariant (`u_0 + R · Δ ≤ B ⇒ ∀ j ≤ R, u_j ≤ u_0 + j · Δ ≤ B`) and constructs `isqrt` in pure core Lean to prove `1 ≤ k ≤ L` and `k + (L / k + 1) · g ≤ 3 · isqrt(L · g) + 2 · g` across all parameter regimes.

### 2. Deterministic Two-Party RAM Ownership-Change Protocol & Rectangle Closure
- **Data-dependent ownership-change RAM (`OwnedRam`, `LocalExecA`, `LocalExecB`, `ProtocolExec`):** Models arbitrary data-dependent word addresses and unboundedly many accessed words within each party's address space, transmitting control `(pc, regs, phase)` ONLY when memory ownership switches.
- **Exact Handoff-Transcript Rectangle Theorem & Determinism (`ram_handoff_rectangle_theorem`, `protocol_exec_det`):** Completed handoff transcripts partition halting runs into disjoint monochromatic rectangles: if `(mA₁, mB₁)` and `(mA₂, mB₂)` produce transcript `tr`, then `(mA₁, mB₂)` produces `tr` and the same SAT/UNSAT verdict.
- **Counting & partition-family union bounds (`short_transcript_weight_bound`, `partition_family_union_bound`):** At most `K` short transcripts of rectangle weight `≤ Rmax` cover weight `≤ K · Rmax` (and `≤ Q · K · Rmax` across `Q` public partitions).

### 3. Finite Coarea, Constructive Long Hops, Radius Bound, & Balanced-Cut Counting
- **Exact coarea & selected-cut bounds (`one_hop`, `cut_sum_eq_travel`, `selected_cut_sum_le`, `selected_cut_lower_bound`):** Summing cut crossings across `[0, M)` equals clamped address travel `travel M xs`, and any duplicate-free subset `S ⊆ [0, M)` with `≥ L` crossings per cut forces `|S| · L ≤ travel M xs`.
- **Constructive long-hop & radius theorems (`travel_le_allowance`, `many_long_hops`, `travel_le_radius_mul_steps`):** Zero-choice proof that `2 · h · |xs| ≤ T ≤ travel M xs ⇒ T ≤ 2 · M · longHops M h xs`, and per-access radius `r` forces `travel M xs ≤ r · |xs|`.
- **Balanced input-cut counting (`clipBand_telescoping`, `balanced_cut_count_lb`):** Clean telescoping band-clipping proof that any cumulative source-bit function growing from `0` to `≥ 2D` in steps `≤ w` satisfies `D ≤ w · balancedCutCount W M D + w` (`≥ D/w - 1` balanced cuts in `[D, 2D]`).

### 4. Multi-Head (`k`-Tape) Aligned Head-Span Lower Bound
- **Exact mixed-cut characterization (`isMixedCut_iff`, `sumRange_mixedCutInd_eq`, `sumRange_mixedCutInd_le_span`):** Cut `c` is mixed iff `min_j p_j(t) ≤ c < max_j p_j(t)`, contributing exact clamped span `≤ max_j p_j(t) - min_j p_j(t)` across all `c < M`.
- **Master `k`-tape head-span inequality (`ktape_head_span_lower_bound`, `ktape_bounded_span_time_lb`, `single_head_hennie_quadratic_lb`):** Proves `∑_{c < M} cutBoundaryEvents(c) ≤ (k + 1) · T + ∑_{t < T} (max_j p_j(t) - min_j p_j(t))`, yielding `|S| · L ≤ (k + 1 + R) · T` under span bound `R` and the exact single-head Hennie specialization `|S| · L ≤ T`.

### 5. 4-Color Bipartite Expander Balanced-Cut & DNNF Obstruction
- **Combinatorial matching & neighborhood bounds (`absDiff_countTrue_le_matchBoundary`, `countTrue_sub_le_countDiffTrue`):** Color-4 identity matching yields `≥ |a - b|` boundary edges; colors 1–3 left expansion yields `≥ |N(A)| - b` boundary edges.
- **Exact complement-symmetric linear cut bound (`expander_4color_half_cut_lb`, `expander_4color_any_cut_lb`, `expander_4color_concrete_linear_cut`, `mixed_edge_bit_partition_dichotomy`):** Proves every balanced vertex cut of the 4-color expander has `Ω(m)` boundary edges (concrete witness `η = 1/2, δ = 1/4 ⇒ m ≤ 40 · boundary`), and pairs it with the bit-partition dichotomy forcing linearly many mixed parity checks (exponential DNNF size for a uniform linear-time multitape language).

## Honest Scope Clarification
These theorems establish **exact conditional alternation-trading consequences** of a linear-time SAT RAM (`notes/linear-quantifiers.md`) and **unconditional memory-travel / aligned head-span / DNNF-size obstructions** on unrestricted RAMs and multitape machines (`notes/travel-in-actual-sat-ram-runs.md`). Because an unrestricted RAM charges unit cost for an arbitrary address jump, they do **not** yet yield an unconditional `ω(n)` time lower bound for `3-SAT` on unrestricted word RAMs without an additional mechanism charging operations for computed values or address selection.
