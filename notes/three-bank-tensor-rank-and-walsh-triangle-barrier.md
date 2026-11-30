# Three-Bank Tensor Rank of `[AB = C]`, Mirabolic Algebra Decomposition, & Linear-Circuit Walsh-Triangle Barrier

**Batch 143 (Wave 22 Moonshot #3 — Pushing Past `105,000` Pure Lean 4 Lines!).**
This note summarizes the pure Lean 4.19.0 core formalization in [ThreeBankTensorRankAndWalshTriangleBarrier.lean](../lean/ThreeBankTensorRankAndWalshTriangleBarrier.lean) (`1,360` lines, zero imports, zero Mathlib, zero axioms, zero warnings) and its independent executable audit [three_bank_tensor_rank_walsh_triangle_audit.py](../audits/three_bank_tensor_rank_walsh_triangle_audit.py), kernel-verifying the algebraic core and Route A barrier of [three-bank-rank-of-the-binary-matrix-verdict.md](three-bank-rank-of-the-binary-matrix-verdict.md).

## 1. What Is Proved

### 1.1 Three-Bank Tensor Rank, Walsh Equivalence, & Characteristic-2 Equality
- **`walsh_orthogonality_int`**: Exact binary Walsh orthogonality over `Int`: `∑_{z < 2^D} (-1)^{⟨x, z⟩} (-1)^{⟨y, z⟩} = 2^D · [x = y]`.
- **`walsh_third_bank_G_eq_S`, `walsh_inv_S_eq_scale_G`, & `hasRank3Int_sign_vs_two_bit`**: Exact third-bank Walsh equivalence between `G(A, B, C) = [AB = C]` and `S(A, B, Z) = (-1)^{⟨AB, Z⟩}` (and rank-1 shift to `2·g`), proving that over every field of characteristic `≠ 2`, the three-bank ranks of `G` and `g` differ by at most `1`.
- **`gMatF2_on_unitMats` & `char2_matMul_rank_le_g`**: Over characteristic `2`, restricting any rank-`r` 3-bank decomposition of `g(A, B, Z) = ⟨AB, Z⟩ mod 2` to unit matrices `E_{p}` recovers the formal matrix multiplication tensor `M_d` (`R_{F_2}^{(3)}(g) = R_{F_2}(M_d)`).

### 1.2 Mirabolic Group-Algebra Decomposition & Nonnegative Rectangle Bound
- **`charIdem_sum_id`, `charIdem_conv_ortho`, & `mirabolic_conj_idem`**: Exact binary-character idempotent resolution of identity, convolution orthogonality, and dual-action conjugation arrow law — the division-free core of `F[P_t] ≃ F[H_{t-1}] ⊕ M_{2^{t-1}-1}(F[P_{t-1}])` valid over every odd-characteristic field including `F_3`!
- **`prod2Minus1_invariant` & `mirabolicMatOrder_gt_quarter_pow2`**: Exact pure-`Nat` lower bound `4 · ∏_{i=1}^{d-1}(2^i - 1) > 2^{d(d-1)/2}` for every `d ≥ 1` (confirming the full matrix algebra factor of order `> (1/4) · 2^{d(d-1)/2}`).
- **`group_mult_rect_singleton` & `group_mult_rect_cover_lb`**: Every combinatorial 3-bank rectangle inside the multiplication graph of ANY finite group `G` (including `GL_d(2)` and `(F_2^D, ⊕)`) is a singleton, constructively forcing at least `|G|²` nonnegative rectangles (`|GL_d(2)|²` for `[AB = C]` and `2^{2D}` for `[C = A XOR B]`).

### 1.3 Linear-Size Trilinear Circuit Walsh-Triangle Barrier
- **`walsh_triangle_eq_matMul_scaled`**: For the `O(r)`-gate linear-circuit three-bank trilinear verdict `triH r (a, u, v) (b, x, y) (c, z, w) = a⟨y, z⟩ ⊕ b⟨u, w⟩ ⊕ c⟨v, x⟩`, applying ONE Walsh transform per bank to the `(1, 1, 1)` tag slice recovers **EXACTLY `(2^r)³ · M_{2^r}`** — forcing `R_F^{(3)}((-1)^{triH}) ≥ R_F(M_{2^r})` over every field of characteristic `≠ 2`!
- **`triH_non_all_one_slices_rank_bound`**: Constructive explicit 7-slice rank decomposition of the remaining 7 tag slices `(a, b, c) ≠ (1, 1, 1)` of exact rank **`≤ 1 + 3·2^r + 3·4^r`**, proving `R_F^{(3)}((-1)^{triH}) ≤ R_F(M_{2^r}) + 3·4^r + 3·2^r + 1`.
- **Route A Barrier Takeaway:** `triH` has a linear-size `O(r)`-gate Boolean circuit yet achieves the EXACT SAME leading three-bank rank exponent `(ω_F / 2 + o(1)) L` as `[AB = C]` over every field of characteristic `≠ 2` — so leading grouped 3-bank rank alone cannot yield a superlinear unrestricted lower bound!

## 2. Reproducing the Checks

```bash
lean lean/ThreeBankTensorRankAndWalshTriangleBarrier.lean
python3 audits/three_bank_tensor_rank_walsh_triangle_audit.py
```
