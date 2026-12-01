# Batch 153: Route A Binary Product Graph Equivalences, Forbidden-Entry Duality, & Pure-Core Characteristic-2 Parity-Query `min(dr, s)` Dichotomy

- **Lean proof:** [BinaryProductGraphAndChar2ParityDichotomy.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/BinaryProductGraphAndChar2ParityDichotomy.lean) (`1,111` lines, pure Lean 4.19.0 core, zero imports, zero `sorry`/`admit`/`axiom`/`native_decide`/`Classical.*`, zero warnings)
- **Independent audit:** [binary_product_graph_and_char2_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/binary_product_graph_and_char2_audit.py) (ALL 4 CHECKS PASSED)
- **Wave / Campaign Position:** Wave 24 Unrestricted-RAM Moonshot #3 (Batch 153 of 155) — Route A Exact Tensor-Network & Characteristic Dichotomy Front

---

## 1. Strategic Motivation

Route A targets an `ω(d² log² d)` exact binary-wire tensor network lower bound for the binary matrix product graph `G_d(A, B, C) = [AB = C]` over some field `F` (which via the trace-verification reduction would unconditionally exclude `O(n^k)` deterministic RAM time for `3-SAT`!). [parity-and-forbidden-entries-in-the-binary-product-graph.md](parity-and-forbidden-entries-in-the-binary-product-graph.md) pinpoints the exact equivalences and obstructions between the full graph `G_d`, the forbidden-entry mask predicate `F_d`, and the single-bit scalar cubic parity `g_d(A, B, Z) = ⟨AB, Z⟩ mod 2` across odd characteristic vs characteristic 2.

Previously, ONLY a 73-line Mathlib-only file (`upstream-checks/ParityQueryFiber.lean`) verified the characteristic-2 fiber parity lemma. Batch 153 replaces that Mathlib dependency with a **100% pure Lean 4.19.0 core** development (`1,111` lines, zero imports!) proving ALL FOUR pillars of the note.

---

## 2. Main Machine-Verified Theorems

### 2.1 Universal Forbidden-Entry Mask Duality (`K = [[1,1],[1,0]]`, `det K = -1`) & `2d × 2d` Boolean Projection
- `matK_inv_identities`, `tensorKInv_mul_tensorK`: exact universal integer inverse identity `K · K⁻¹ = I = K⁻¹ · K` over `Int` (hence valid in EVERY commutative ring and EVERY field of ANY characteristic!).
- **`graph_to_forbidden_exact` & `forbidden_to_graph_exact` (Main Theorem 1A):** Contracting `K^{⊗ D}` on the proposal legs of `[P = C]` yields the forbidden-entry indicator `forbiddenEntry D P Z = [P &&& Z = 0]`, and contracting `(K⁻¹)^{⊗ D}` recovers `[P = C]` (exact cost: at most `D` 2-wire tensors in either direction!).
- **`boolean_projection_graph_to_forbidden` (Main Theorem 1B):** Explicit `2d × 2d` Boolean block projection `padA d A`, `padB d B` whose product has top blocks `[AB | ~AB]`, so marking `(1 - C, C)` makes the forbidden-entry predicate equal `[AB = C]` with ZERO field cancellations!

### 2.2 Odd-Characteristic Graph ↔ Sign ↔ Single-Copy Scalar Parity `g_{d+1}` Equivalence
- **`odd_char_one_parity_query_exact`:** Exact Walsh identity `∑_{z < 2^D} (-1)^{⟨c, z⟩}(-1)^{⟨p, z⟩} = 2^D · [p = c]`, showing ONE scalar parity query per branch recovers `[p = c]` whenever `2` is invertible!
- **`diag_pad_recovers_sign` (Main Theorem 2):** Padding `A' = diag(A, 1)`, `B' = diag(B, 1)`, `Z' = diag(Z, t)` gives `g_{d+1}(A', B', Z') = g_d(A, B, Z) ⊕ t`, and contracting `t` against `(-1, 1)` produces `S_d(A, B, Z) = (-1)^{g_d(A, B, Z)}` EXACTLY from a **single copy** of `g_{d+1}` (`V_F(G_d) ≤ V_F(g_{d+1}) + O(d²)` in every odd characteristic!).

### 2.3 Pure-Core Characteristic-2 Parity-Query Depth `D` Lower Bound (ZERO Mathlib!)
- **`pigeonhole_nat` & `exists_nonzero_nullspace_vec`:** 100% constructive pure-`Nat` pigeonhole proof that ANY `k < D` binary masks `m_0, ..., m_{k-1}` admit a nonzero orthogonal vector `0 < v < 2^D` (`∀ j < k, dotF2 D v (m j) = false`).
- **`sumInt_even_of_fixed_point_free_involution` & `parity_fiber_card_even`:** The fixed-point-free involution `x ↦ x ⊕ v` preserves every fiber of `{m_0..m_{k-1}}`, forcing EVERY fiber to have EVEN cardinality!
- **`char2_parity_query_depth_lb` (Main Theorem 3A):** ANY weighted family of depth-`< D` binary linear query transcripts (even with distinct query matrices per transcript and exponentially many terms!) has EVEN total sum over `x < 2^D`, whereas `∑ [x = c] = 1` is ODD — proving exact depth `D` in characteristic 2 (and every ring where `2` is a nonunit!).

### 2.4 Exact `min(d·r, s)` Rank-and-Weight Promise Dichotomy
- `subcube_obeys_rank_and_weight_promise` (**Main Theorem 4A**): Embedding an `m = min(d·r, s)` free-coordinate subcube into the first `r` rows obeys BOTH `rank_2(E) ≤ r` and `popcount(E) ≤ s`, forcing characteristic-2 parity-query depth `≥ min(d·r, s)`.
- `alt_binom_sum_zero` & **`sparse_truncation_exact` (Main Theorem 4B):** Telescoping binomial proof over `Int` that truncating `∏ (1 - E_i)` to degree `≤ s` yields `[E = 0]` identically on all `wt(E) ≤ s` (depth `≤ s`).
- `prodSynd_eq_one_iff` & **`rank_syndrome_exact` (Main Theorem 4C):** Any `dr`-bit parity syndrome separating nonzero rank-`≤ r` matrices (e.g., Gabidulin linearized-polynomial codes, independently verified at `d = 3, r = 1` over `F_8` on all `49/49` rank-1 matrices in the audit!) computes `[E = 0]` with depth `≤ dr`.
- `sample_binary_product_graph_and_char2_verified`: live `decide`-verified witnesses for `D = 3` basis duality, Walsh orthogonality, and sparse truncation.

---

## 3. Honest Assessment & Strategic Consequence for Route A

- **What this clarifies for Route A:** In **odd characteristic** (such as `F_3`), an `ω(d² log² d)` lower bound for the single-bit cubic parity `g_d(A, B, Z) = ⟨AB, Z⟩ mod 2` is **completely equivalent** (up to `O(d²)` sites) to the full graph `G_d(A, B, C) = [AB = C]` — whereas in **characteristic 2**, black-box weighted parity-query access hits an exact `D = d²` obstruction (`min(dr, s)` under rank-`r`/weight-`s` promises), coexisting with the matching-characteristic `O(d² log² d)` network upper bound when `A, B` are read directly!
- **What remains open:** Proving an unconditional `d^{2 + δ}` exact binary-wire trivalent tensor-network volume lower bound for `g_d` over an odd-characteristic field `F` (such as `F_3`).
