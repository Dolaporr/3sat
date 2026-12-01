# Batch 202: Locally Indexed Delayed-Forecast Elimination, Growing-Portfolio Allocation Budgets, Constructive Beneš Permutation Routing, Sparse-Snapshot Replay, & Complementary Word-RAM Hierarchy

## Summary

Batch 202 delivers a **`1,591`-line standalone pure Lean 4.19.0 core formalization** in
[`lean/LocallyIndexedForecastAndPackedBandTransfer.lean`](../lean/LocallyIndexedForecastAndPackedBandTransfer.lean),
independently audited by
[`audits/locally_indexed_forecast_packed_band_audit.py`](../audits/locally_indexed_forecast_packed_band_audit.py).

It completely supersedes the `import Std` stub [`lean/SameClockElimination.lean`](../lean/SameClockElimination.lean) and machine-verifies the mathematical core of BOTH [`notes/locally-indexed-formulas-for-the-delayed-forecast.md`](locally-indexed-formulas-for-the-delayed-forecast.md) AND [`notes/packed-band-transfer.md`](packed-band-transfer.md):
1. **Zero-import same-clock false-positive elimination & growing-portfolio budgets** (`≤ m + 1` trials at the same clock, exact cleared-denominator proof of `∑_{i<m} (⌊B/(Km)⌋ + ⌊B/(K·2^{i+1})⌋) ≤ 2⌊B/K⌋`, simultaneous uniform cohort + fixed-rank lower bounds, and delayed-forecast `N^{1/4}/(\log N)^2` exponent loss);
2. **100% constructive Beneš Permutation Routing Theorem (`benes_routes_every_bijection`)**: proves via a clean algebraic orbit-disjointness theorem (`orbit_disjoint_from_L_orbit`) that ANY pair of fixed-point-free involutions `(L, R)` on `Fin M` admits a constructive 2-coloring (`involution_pair_two_coloring`), and uses it inductively to route EVERY bijection on `Fin (2^k)` with exact switch count `(2k - 1) · 2^{k-1}`;
3. **Zero-full-scan sparse-snapshot replay soundness (`sparse_snapshot_replay_sound`)**: proves incremental `O(1)` nonzero-count maintenance (`updateNzCount_preserves_exact_count`) and that matching all listed nonzero cells + exact total nonzero count rules out EVERY unlisted nonzero cell across the entire address domain `[0, A)` without scanning `[0, A)`; AND
4. **Direct complementary word-RAM hierarchy diagonalization (`complementary_hierarchy_diagonal_contradiction`)** and word-width headroom invariance (`word_width_headroom_dominates`).

## Machine-Verified Theorems

| Section | Theorem | Statement |
| :--- | :--- | :--- |
| §1 Same-Clock Elimination & Growing Portfolios | `same_clock_terminates`, `same_clock_certify`, `same_clock_exhaustion`, `sumRange_equal_share_le`, `sumRange_geom_share_cleared`, `portfolio_total_allocation_le_two_div_K`, `delayed_forecast_exponent_loss` | Constructive elimination in `≤ |initial| + 1` same-clock trials preserves every sound candidate with no timely YES on the terminal positive file; growing-portfolio allocation satisfies **`K · ∑_{i<m} (⌊B/(Km)⌋ + ⌊B/(K·2^{i+1})⌋) ≤ 2B`** and **`≤ 2⌊B/K⌋`** while guaranteeing both `B/(Km)` and `B/(K·2^{i+1})` to every rank `i`; `(W/n)^4 · n^8 ≤ W^4 · n^4`. |
| §2 **Constructive Beneš Permutation Routing** | `exists_orbit_period`, `orbit_disjoint_from_L_orbit`, `involution_pair_two_coloring`, `benesSwitches_exact`, `benes_routes_every_bijection` | For ANY two fixed-point-free involutions `L, R` on `Fin M`, `L(S^j x) ≠ S^k x` unconditionally, yielding a 100% constructive 2-coloring `c(L x) = !c x ∧ c(R x) = !c x`; inductively routes EVERY bijection `π : Fin (2^k) → Fin (2^k)` on a `BenesNet k` with exact switch count **`(2k - 1) · 2^{k-1}`**! |
| §3 Sparse-Snapshot Replay Soundness | `updateNzCount_preserves_exact_count`, `snap_length_le_domainNzCount`, `sparse_snapshot_replay_sound`, `nested_replay_respects_space_cap` | Incremental `O(1)` nonzero-counter updates preserve `domainNzCount A mem` identically; if every listed `(a, v) ∈ nextSnap` matches `mem a = v ≠ 0` and `nextSnap.length = nzCount`, then **`∀ a < A, mem a = evalSnap nextSnap a`** with ZERO full-domain scan! |
| §4 Complementary Word-RAM Hierarchy | `complementary_hierarchy_diagonal_contradiction`, `word_width_headroom_dominates` | Direct complementary diagonalization refutes any conondeterministic decider `D` with `K_D · T ≤ c_U · L^2` in the logarithmic-word RAM model, with width headroom `n_0^{c_addr} ≤ n_0^c` independent of enlarging `c`. |
