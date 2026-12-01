# Batch 166 (Wave 27 Launch): Route A Exact-Network `O_F(N²)` Ceiling, Pure-Core Multilinear Mask Bound, & RAM-Step Simulation Threshold

## Summary

Batch 166 launches **Wave 27** (100% unrestricted-RAM moonshots!) with a `1,294`-line, zero-import pure Lean 4.19.0 core formalization in
[`lean/RouteAExactNetworkCeilingAndRamStepThreshold.lean`](../lean/RouteAExactNetworkCeilingAndRamStepThreshold.lean),
independently audited by
[`audits/route_a_exact_network_ceiling_audit.py`](../audits/route_a_exact_network_ceiling_audit.py).

It replaces the Mathlib-only upstream check `upstream-checks/ModelSumMaskLower.lean`, completely supersedes `lean/ClausePackBounds.lean` (75 lines), and kernel-verifies the mathematical backbone of BOTH:
- `notes/exact-network-ceiling-for-ordinary-sat.md` (quadratic `O_F(N²)` exact tensor-network upper bound for arbitrary-width ASCII DIMACS CNF-SAT over every finite field `F` + optimal `Θ_F(N)` measurement bound), and
- `notes/simulating-a-ram-step-by-exact-networks.md` (exact unique-witness `(addr, time)` memory-authentication equivalence + Route A simulation threshold `vol_k(SAT_N) > C · T · log² N`).

## Machine-Verified Theorems

| Section | Theorem | Statement |
| :--- | :--- | :--- |
| §1 Amplification & Fermat OR | `amplification_bound_3_4`, `amplification_bound_7_8`, `fermat_exact_or_spec` | Exact cleared-integer union bounds `2^N · 3^{3(N+1)} < 4^{3(N+1)}` and `2^N · 7^{6(N+1)} < 8^{6(N+1)}` for every `N`, plus Fermat exact-OR scalar identity `1 - ∏_{j < r} (1 - z_j^{p-1}) ≡ [∃ j, z_j ≢ 0] (mod p)`. |
| §1 Isolation Lemma | `isolation_unique_bad_weight`, `isolation_union_bound_half` | Unique tying weight per coordinate (`mPos + w_1 = mNeg ∧ mPos + w_2 = mNeg → w_1 = w_2`) and cleared-integer union bound `2 · ∑ badCount ≤ (2L)^L` (`Pr[unique minimum] ≥ 1/2`). |
| §2 Greedy Clause Packing | `greedy_pack_single_run_bound`, `greedy_pack_multi_run_bound` | Supersedes `ClausePackBounds.lean`: if adjacent greedy packs satisfy `s_i + s_{i+1} > B`, then `k · B ≤ 2 · ∑ s_i + B`, and across `R` runs `(∑ k_r) · B ≤ 2 · ∑ runSum_r + R · B`. |
| §3 Pure-Core Mask Bound | `evalML_all_zero_implies_coeffs_zero`, `multilinear_fiber_has_nonzero`, `count_disjoint_masks_eq_two_pow`, `model_sum_mask_nonzero_lb` | **Zero-import replacement of Mathlib `ModelSumMaskLower.lean`:** over ANY modulus `p`, every `q`-variable multilinear polynomial with a maximal nonzero monomial `S*` of degree `d' = popcount q S*` has at least one nonzero point in EVERY one of the `2^{q - d'}` complementary fibers — proving **`countNonzeroMod p (2^q) P ≥ 2^{q - d'}`** (`≥ 2^{q - es(p-1)} - 1` missed positive masks!). |
| §4 RAM-Step Simulation | `sortedPerm_unique`, `sortedAdjConsistent_iff_memTraceLegal`, `exact_network_threshold_excludes_ram_time` | Uniqueness of the strictly `(addr, time)`-sorted permutation (preventing mod-`p` witness cancellation in exact tensor contractions), exact equivalence between local adjacent sorted checks and full chronological RAM memory legality, and exact threshold exclusion `vol_k(SAT_N) > C_sim · C_ram · N^j · L^2 → T > C_ram · N^j`. |
| §5 Live Witnesses | `sample_exact_network_ceiling_verified` | Kernel-decided witnesses for `N = 10` amplification, Fermat exact-OR over `𝔽_5`, greedy packing, and `2^{3-1} = 4` nonzeros of `1 - x_0 (mod 5)`. |
