# Uniform Low-Space Range Avoidance, Conditional `O(N^{1+η})` 3-SAT Refutation, and Exact Vandermonde Unread-Word Threshold (`L - k + 1`)

**Batch 193 (Wave 32 Unrestricted-RAM Moonshot #3)**
- Pure Lean 4.19.0 Core Proof: [`lean/UniformRangeAvoidanceAndVandermondeThreshold.lean`](../lean/UniformRangeAvoidanceAndVandermondeThreshold.lean) (`1,371` lines, zero imports, zero Mathlib, zero `sorry`/`admit`/`axiom`/`native_decide`/`Classical.*`, zero warnings)
- Independent Audit: [`audits/uniform_range_avoidance_vandermonde_audit.py`](../audits/uniform_range_avoidance_vandermonde_audit.py) (**ALL 4 CHECKS PASSED**)
- Supersedes `lean/UniformRangeCensus.lean` (removing Mathlib & `Classical`) and kernel-verifies [near-linear-sat-and-uniform-low-space-range-avoidance.md](near-linear-sat-and-uniform-low-space-range-avoidance.md), [near-linear-avoidance-with-linear-evaluator-space.md](near-linear-avoidance-with-linear-evaluator-space.md), and [unread-words-in-a-range-avoidance-index.md](unread-words-in-a-range-avoidance-index.md).

## Verified Theorems

1. **Constructive Census Omission & Greedy Bit-by-Bit Prefix Search (`common_omission_constructive`, `greedyAvoidPrefix_avoids`, `greedyAvoidPrefix_zeroPad_avoids`, `individual_versus_common`):**
   - Replaces `UniformRangeCensus.lean` 100% constructively in zero-import pure Lean 4 core: whenever `j · 2^s < 2^r`, the explicit deterministic bit-by-bit greedy search `greedyAvoidPrefix` computes an omitted `r`-bit prefix (and zero-padded `m`-bit output) outside the union of all `j` evaluators' ranges.
2. **Constructive Single-Hit Covering Threshold, `h`-Hit Sphere Bound, Common-Clock Acceleration, & Self-Delimiting Seeds (`single_hit_iff_covered_constructive`, `single_hit_size_constructive`, `sphereHitVol_at_L`, `common_clock_acceleration_ineq`, `self_delimiting_seed_encoding_inj`):**
   - Proves without Axiom of Choice that hitting every table `a : X → Y` at one index is equivalent to covering all of `Y` at a single index, forcing `|Y| ≤ |J| · |D|` (`2^{m-s}` evaluators minimum).
   - Proves `(M + 1)^k < 2 · M^k` for ALL `k ≥ 1` and ALL `M ≥ 2k` (`(1 + 1/(2k))^k < 2`), certifying the common-clock acceleration across all eligible low-space polynomial-time families under the revised Li–Tell range-avoidance hardness assumption (`∃ η > 0, 3-SAT ∉ DTIME_RAM[O(N^{1+η})]`).
   - Proves injectivity and range `< 2^s` (nonzero) of the self-delimiting seed map `(j, v) ↦ 2^j + v` (`j < s`, `v < 2^j`).
3. **Exact Vandermonde `L - k + 1` Unread-Word Threshold Over EVERY Field `FieldOps F` (`annihilatorPoly_monic`, `annihilatorPoly_vanishes`, `vandermonde_annihilator_invariant`, `vandermonde_k_minus_1_unread_avoids`, `synDiv_spec`, `poly_all_zero_of_vanishes_on_nodup`, `vandermonde_lagrange_right_inverse`, `vandermonde_k_unread_hits_every_target`):**
   - **Matching `(k - 1)`-unread-word avoider:** using the monic annihilator `R(X) = ∏_{u ∈ U} (X - α_u)`, proves `∑_{h < k} r_h M_h(x') = v` is invariant over ALL completions of the `k - 1` unread words, so `(0, ..., 0, v + 1)` avoids every completion (`L - k + 1` reads suffice!).
   - **Converse `k`-unread-word hit lower bound:** via constructive synthetic division, the polynomial identity theorem, and Lagrange basis polynomials `L_a(X)`, proves exact right-invertibility `∑_{a ∈ pts} a^h L_a[r] = δ_{h, r}` over EVERY field `F` — constructively solving `∑_{a ∈ pts} sol(a) · a^h = Δ_h` for ANY target moment vector `Δ ∈ F^k` so leaving `≥ k` words unread always yields a hit!
