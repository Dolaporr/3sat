# Batch 196: Route A Exact `𝔽_2`-vs-`𝔽_3` Slice-Rank Multiplicativity, 3-Way Möbius Diagonalization, & Superadditive Multi-Scale Breakthrough Thresholds

## Summary

Batch 196 delivers a **`3,253`-line standalone pure Lean 4.19.0 core formalization** in
[`lean/RouteASliceRankMultiplicativityAndSuperadditiveThreshold.lean`](../lean/RouteASliceRankMultiplicativityAndSuperadditiveThreshold.lean),
independently audited by
[`audits/routeA_slice_rank_multiplicativity_audit.py`](../audits/routeA_slice_rank_multiplicativity_audit.py).

Building directly on Batch 191's 2-way `𝔽_2`-vs-`𝔽_3` Möbius rank separation, this batch moves Route A from **2-way matrix cuts** to **3-way tensor slice rank** over arbitrary fields `FieldOps F`, proves **exact Kronecker-power slice-rank multiplicativity** (zero asymptotic slice-rank collapse!) on the trilinear mod-3 tensor `T_d(x, y, z) = [∑ x_i y_i z_i ≡ 0 (mod 3)]` embedding into `[(A ⊙ B) C = 0 over 𝔽_3]`, proves that even **`k`-way subadditive tree recurrences** remain capped at `O(N log N)`, and proves exact closed-form **non-subadditive multi-scale energy thresholds** reaching Route A's linear (`K = 3`) and journal (`K = 4`) `3-SAT` barriers.

## Machine-Verified Theorems

| Section | Theorem | Statement |
| :--- | :--- | :--- |
| §1 Constructive Pivot-Sum Kernel | `exists_kernel_large_support` | For ANY `r` linear forms on `N` variables over ANY field `FieldOps F` (including `𝔽_2`, 100% constructive, zero large-field assumption), there exists a kernel vector `v` with **`supportCount v ≥ N - r`**. |
| §2 Tao's Diagonal Slice-Rank Theorem | `diagonal_slice_rank_lower_bound`, `slice_rank_lower_bound_of_diagonalization` | Applying `exists_kernel_large_support` twice proves that EVERY slice decomposition `r₁ + r₂ + r₃` of a diagonal 3-tensor (`d a ≠ 0`) satisfies **`r₁ + r₂ + r₃ ≥ N`** over EVERY field `F`, and any pullback `(A₁, A₂, A₃)` to `diag(d)` forces **`r₁ + r₂ + r₃ ≥ supportCount d`**. |
| §3–5 Exact 3-Way `𝔽_2` Möbius Diagonalization | `trilinear_mobius_diagonalization`, `trilinear_mod3_f2_slice_rank_exact_lb`, `trilinearMod3F2ExactTensorRank` | Pulling back `T_d(x, y, z) = [∑ x_i y_i z_i ≡ 0 (mod 3)]` by `(U_dᵀ, U_dᵀ, U_dᵀ)` yields `diag(μ_3(\|a\|))` with exact period-3 law `μ_3(k) = (k == 0) ∨ (k % 3 ≠ 0)`. Hence **`sliceRank_{𝔽_2}(T_d) = c₁(d) + c₂(d) + 1`** EXACTLY (`3r ≥ 2^{d+1} + 1`, `r > 2^{d-1}`). |
| §6 Exact `𝔽_3` Quadratic Upper Bound | `trilinearMod3F3QuadraticDecomp` | Via Fermat's Little Theorem `1 - (∑ x_i y_i z_i)² = 1 - ∑ x_i y_i z_i + ∑_{i < j} (x_i x_j)(y_i y_j)(z_i z_j)` over `𝔽_3`, `T_d` has an explicit CP rank-1 decomposition of rank **`1 + d(d+1)/2`** (quadratic vs exponential `𝔽_2` slice rank!). |
| §7 **EXACT Slice-Rank Multiplicativity** | `kron_diagonalization`, `supportCount_kronVec`, `tensorPow_slice_rank_multiplicative_lb`, `trilinear_power_f2_slice_rank_exact_lb`, `trilinearPowerF3UpperDecomp` | Although general slice rank is NOT multiplicative (asymptotic slice rank can collapse), EVERY diagonalizable 3-tensor satisfies **`sliceRank(T^{⊗ m}) ≥ (supportCount d)^m`** with ZERO collapse! For `T_d^{⊗ m}` (embedding into the `n` diagonal entries of `[(A ⊙ B) C = 0 over 𝔽_3]` at `m = d = n`): **`sliceRank_{𝔽_2}(T_n^{⊗ n}) = (c₁(n) + c₂(n) + 1)^n > 2^{n(n-1)}`** vs **`tensorRank_{𝔽_3}(T_n^{⊗ n}) ≤ (1 + n(n+1)/2)^n`**! |
| §8 Exact `𝔽_2`-ANF Degree | `exists_max_weight_active_mobius`, `mod3MaxMobiusWeight_ge` | `T_d` has exact 3-way `𝔽_2`-ANF degree `3d` (`d = 0` or `d % 3 ≠ 0`) or `3(d - 1)` (`d > 0, d % 3 = 0`) vs constant `𝔽_3`-degree `≤ 6`. |
| §9 `k`-Way Subadditive Ceiling vs Superadditive Thresholds | `kary_subadditive_cut_ceiling`, `superadditive_energy_K2`, `superadditive_energy_K3`, `superadditive_energy_K4` | ANY `k`-ary subadditive cut recurrence (`Φ(k^{h+1}) ≤ k · Φ(k^h) + C · k^{h+1}`) STILL caps at **`Φ(k^h) ≤ C · h · k^h`** (`O(N log N)`, `K = 1`). Crossing Route A's threshold requires non-subadditive multi-scale energy `Φ(2^{h+1}) ≥ 2 · Φ(2^h) + C · (h+1)^{K-1} · 2^h`, yielding exact closed forms **`4 Φ ≥ C h(h+1) 2^h`** (`K=2`), **`12 Φ ≥ C h(h+1)(2h+1) 2^h`** (`K=3`, linear `3-SAT` threshold), and **`8 Φ ≥ C h²(h+1)² 2^h`** (`K=4`, journal threshold). |
| §10 Live Witnesses | `sample_routeA_slice_rank_witnesses` | Kernel-decided table `1, 2, 4, 7, 12, 22, 43, 86, 172` (`172² = 29,584` vs `37² = 1,369`). |

## Strategic Implication for Route A

Batch 196 shows two sharp facts simultaneously:
1. **3-way `𝔽_2` slice rank is strictly stronger than 2-way matrix rank AND avoids asymptotic tensor-power collapse on `[∑ x_i y_i z_i ≡ 0 (mod 3)]`**, forcing `> 2^{n(n-1)}` slice rank (nearly `n²` crossing wires on EVERY 3-way `𝔽_2` cut even when arbitrary 2-party interactions inside each slice are free) versus `(1 + n(n+1)/2)^n` over `𝔽_3`.
2. **Yet `kary_subadditive_cut_ceiling` proves that even `k`-way subadditive balanced-tree cuts remain capped at `O(N log N)` (`K = 1`).** Crossing Route A's `K ≥ 3` / `K ≥ 4` superlinear `3-SAT` threshold requires combining this characteristic-2 sensitivity with a **non-subadditive multi-scale global invariant** (satisfying the `K = 3` or `K = 4` superadditive recurrence proved in Section 9).
