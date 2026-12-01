# Batch 162: Quadratic Conditional Degree vs Linear Shared Circuits & Barrier (g) (`MC(MUX_k) = 2^k - 1`)

## Summary

Batch 162 delivers a `1,515`-line, zero-import pure Lean 4.19.0 core formalization in
[`lean/QuadraticConditionalDegreeAndCapacityBarrier.lean`](../lean/QuadraticConditionalDegreeAndCapacityBarrier.lean),
independently audited by
[`audits/quadratic_cond_degree_and_capacity_audit.py`](../audits/quadratic_cond_degree_and_capacity_audit.py).

It simultaneously achieves two major milestones:
1. **Clean-room zero-import formalization** of `notes/quadratic-conditional-degree-with-linear-shared-circuits.md`, replacing the Mathlib-only upstream check `upstream-checks/lumina-rank-two/ConditionalRowDegree.lean` with a 100% pure-core proof of the conditional row degree bound, exact empty-history prime-slice minimax degree, characteristic-0 Boolean factor-2 separation, Toeplitz universal-hash distance union bound, and exact reverse-mode linear-circuit transpose.
2. **Complete kernel verification of Barrier (g)** from `notes/what-any-proof-of-superlinear-sat-time-must-get-past.md` §2(g): the per-path capacity ceiling (`≤ ⌈(n-1)/c*⌉`) and the exact multiplicative complexity `MC(MUX_k) = 2^k - 1` over `𝔽_2` (even when ALL arbitrary selector functions `s → Bool` are given for free!), contrasted against `1` indirect RAM load (`mem[sel]`).

## Machine-Verified Theorems

| Section | Theorem | Statement |
| :--- | :--- | :--- |
| §1 Cyclotomic Ring `ℤ[ζ_p]` | `cyclo_char_sum_zero_of_inv` | Pure-`Int` formalization of `ℤ[ζ_p]`: whenever `a * aInv ≡ 1 (mod p)`, `∑_{t < p} ζ_p^{a t} = 0` (`cycloZero p (charSum p a)`). |
| §1 Cyclotomic Ring `ℤ[ζ_p]` | `cyclo_char_sum_div` | When `p ∣ a`, `charSum p a r = p` at `r = 0` and `0` for `0 < r < p`. |
| §2 Conditional Row Degree | `cond_row_degree_half_dist_lb` | For any mod-`p` history subspace `B` and row `a` with coset distance `d(a \| B) ≥ dist`, any nonempty `a`-translation-invariant Fourier support whose coset representatives have weight `≤ D` forces **`dist ≤ 2 * D`**. |
| §2 Minimax Slice Degree | `empty_history_slice_degree_lb`, `empty_history_slice_degree_ub` | Exact empty-history prime-slice minimax degree **`s - ⌊s/p⌋`**: every shift `β` has some `t < p` with `wt(β + t a) ≥ s - ⌊s/p⌋`, and the cyclic shift `β_j = j % p` attains `≤ s - ⌊s/p⌋` for every `t < p`. |
| §2 Char-0 Factor-2 Gap | `char0_boolean_degree_eq_dist` | When `0` is in the Fourier support (nonnegative/Boolean characteristic-0 certificate), **`dist ≤ D`** (exact factor-2 strengthening over `dist / 2`). |
| §3 Toeplitz & Transpose | `toeplitz_distance_prob_lt_one` | Cleared squared union bound `(p^m · 2^{3m})^2 · p^m < (p^{3m})^2` (`(8 / p^{3/2})^m < 1`) for EVERY `p ≥ 5` (covering both `𝔽_5` and `𝔽_7`) and EVERY `m ≥ 1`. |
| §3 Linear-Circuit Adjoint | `linear_circuit_transpose_exact` | Exact reverse-mode transpose of ANY `G`-gate linear DAG circuit `C`: **`⟨forward C u, x⟩ = ⟨u, backward C x⟩`**, certifying that linear shared circuits collapse the matrix-vector product `A u` to `O(m log m)` / `O(m)` gates despite `Ω(m²)` conditional row degree! |
| §4 Barrier (g) Capacity | `per_path_capacity_ceiling` | Any per-path progress measure bounded by `n - 1` with per-step capacity `c*` caps the provable lower bound at **`(n - 1 + c* - 1) / c*`**. |
| §4 Barrier (g) `MC(MUX_k)` | `mux_mc_lower_bound`, `mux_mc_upper_bound`, `mux_indirect_load_one_step` | Over `𝔽_2` with FREE arbitrary selector functions `s → Bool`, every `M`-AND-gate circuit computing `Select_S(s, d) = d s` on a duplicate-free domain `S` satisfies **`|S| - 1 ≤ M`** (proved by constructive gate-0 affine substitution & selector-inlining induction on `M`!). For `S = {0, ..., 2^k - 1}`, **`MC(MUX_k) = 2^k - 1`** vs **`1`** indirect RAM load. |
| §5 Live Witnesses | `sample_cond_degree_and_capacity_verified` | Kernel-decided witnesses for `ℤ[ζ_5]` orthogonality, exact `s - ⌊s/p⌋` at `(p, s) = (5, 12)`, Toeplitz bounds at `p = 5, 7`, and `MUX_k` AND counts for `k = 0..5`. |

## Strategic Implication for Unrestricted-RAM `3-SAT`

1. **Quadratic Conditional Degree ≠ Circuit/RAM Superlinearity:** Even when a linear verification task has `Ω(m²)` summed conditional row degree (over `𝔽_5` or `𝔽_7` via Toeplitz codes), a linear shared circuit (and a word RAM) computes all `m` outputs in `O(m log m)` or `O(m)` operations via reverse-mode sharing. Thus conditional row degree alone cannot separate linear shared circuits or unrestricted RAMs without a genuinely nonlinear cross-step interaction mechanism.
2. **Barrier (g) Complete:** Any per-path progress measure bounded by `n - 1` cannot break the `n / c*` ceiling, and the algebraic multiplicative complexity `MC(MUX_k) = 2^k - 1` explodes exponentially on a single RAM indirect load (`mem[sel]`), confirming that naive multiplicative-complexity charging per RAM step collapses on indirect addressing.
3. **Barrier Coverage (`6 / 7` Done):** Barriers (a), (b), (c), (d), (f), and (g) are now 100% machine-verified in pure Lean 4.19.0 core; Batch 164 will complete Barrier (e) (Polynomial Calculus degree vs `O(N / log N)` RAM) for `7 / 7` complete barrier verification!
