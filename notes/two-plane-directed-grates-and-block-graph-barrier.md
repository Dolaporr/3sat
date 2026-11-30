# Two-Plane Directed Grates, Expander Lane Amplification, & Space-Time Block-Graph Barrier (f)

**Batch 144 (Wave 22 Moonshot #4).**
This note summarizes the pure Lean 4.19.0 core formalization in [TwoPlaneDirectedGratesAndBlockGraphBarrier.lean](../lean/TwoPlaneDirectedGratesAndBlockGraphBarrier.lean) (`839` lines, zero imports, zero Mathlib, zero axioms, zero warnings) and its independent executable audit [two_plane_directed_grates_audit.py](../audits/two_plane_directed_grates_audit.py), kernel-verifying [two-plane-directed-grates.md](two-plane-directed-grates.md) (Barrier (f) of [what-any-proof-of-superlinear-sat-time-must-get-past.md](what-any-proof-of-superlinear-sat-time-must-get-past.md)).

## 1. What Is Proved

### 1.1 Pure-`Nat` Klawe–Schnitger Expander Lane Amplification
- **`discarded_outer_vertices_le`**: Pure-`Nat` Markov bound proving that deleting at most `c · (m / 100) · s` lanes discards at most `c · s` outer grate vertices having `> m / 100` lost lanes.
- **`expander_bad_lanes_le_delta` & `backward_retention_step`**: Rational-free spectral variance / Chebyshev bound at `δ = 1/100, λ ≤ 1/10`: `badCount · 529 ≤ 2m` forces `badCount ≤ m / 100`, keeping `≥ 98m / 100` retained lanes inductively backward along every surviving outer path.
- **`expander_one_step_growth`, `expander_iterated_growth`, & `expander_reaches_quarter_m`**: Rational-free squared Expander Mixing Lemma proving `|Y| ≥ min(m / 4, B · |S|)` whenever `16 · λ² · B ≤ 1`, so after `h` layers with `B^h ≥ m / 4`, every retained starting lane reaches at least `m / 4` final lanes.
- **`short_paths_ancestor_bound`**: In any DAG of in-degree `≤ Δ` (`Δ ≥ 2`), at most `∑_{i<H} Δ^i ≤ Δ^H` ancestors lie at distance `< H` from each output, preserving `Ω(s² m²)` lifted directed terminal pairs.

### 1.2 Two-Plane Cell-Visit Path Lifting & 2-Lane Spoilage
- **`same_cell_chain_survives_A` & `same_cell_chain_survives_B`**: Constructive loss-free same-cell chain survival on tapes `A` and `B` using bounded first-visit search (`firstVisit`).
- **`two_plane_transfer_edge_lifts`**: Concatenating the unspoiled `A`-chain (`H(v, i) → E`) with the unspoiled `B`-chain (`E → H(w, F(i))`) lifts every unspoiled expander edge directly into a surviving directed path `CellReach del tapeA tapeB H(v, i) H(w, F(i))`.
- **`laneSpoiled_count_le_two_mul`**: Every deleted time step spoils at most TWO abstract lanes (`laneA t` and `laneB t`), so deleting `D` steps spoils at most `2D` lanes.

### 1.3 Temporal-Contraction Robustness & Space-Time Block-Graph Barrier (f)
- **`temporal_contraction_pairs_lb` & `temporal_contraction_quadratic_K`**: Under ANY partition into `K` intervals of size `≤ b` (`b = o(T)`), if `P_surv ≥ c₁ T²` native pairs survive then at least `(P_surv - T·b) / b² ≥ (c₁ / 2) · (T / b)² = Ω(K²)` distinct directed interval pairs survive in the contracted graph.
- **`midCoord_dist_to_center`, `side_b_epoch_exact_timing`, & `volume_b_epoch_exact_timing`**: Exact midpoint-to-center-to-midpoint Manhattan timings for BOTH side-`b` (`{0..b-1}²`) and volume-`b` (`{0..p-1}²`, `b = p²`, `f = p³`) block-respecting planar schedules — machine-verifying **Barrier (f)**: no segregation/small-cut argument over arbitrary block-respecting two-planar-tape chronological graphs can succeed.

## 2. Reproducing the Checks

```bash
lean lean/TwoPlaneDirectedGratesAndBlockGraphBarrier.lean
python3 audits/two_plane_directed_grates_audit.py
```
