# Route A: Signed Block Products over Odd Characteristic (`11/5` vs `27/13`), `Ω(d^{5/2})` Raw-Triangle Discrepancy, & `|T| ≥ 2^{d²}` Mod-4 Determinant/Gauss-Sum Barrier

**Wave 23 Unrestricted-RAM Moonshot #2 (Batch 147 — 30 November 2026).** Kernel-verifies the algebraic, discrepancy, rectangular-grid optimization, and rank-barrier theorems of [signed-block-products-over-odd-characteristic.md](signed-block-products-over-odd-characteristic.md) in pure Lean 4.19.0 core ([SignedBlockProductsAndOddCharBarriers.lean](../lean/SignedBlockProductsAndOddCharBarriers.lean), `2,131` lines; ZERO imports, ZERO Mathlib, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`Classical.*`, ZERO warnings) — smashing our campaign past **`110,000` cumulative pure Lean 4 lines (`110,082` lines across `147 / 147` proofs!)** — and independently audited ([signed_block_products_and_barriers_audit.py](../audits/signed_block_products_and_barriers_audit.py)).

## 1. Kernel-Verified Theorems in `SignedBlockProductsAndOddCharBarriers.lean`

1. **Exact Truncated Signed-Binomial Parity Identity over `Int` (Zero Factorials, Valid in EVERY Characteristic!):**
   - Formalizes truncated formal power series (`FPS := Nat → Int`) with Cauchy convolution ring laws (`fpsMul_comm`, `fpsMul_assoc`, `fpsMul_one_left`, `fpsMul_onePlusX_inv`: `(1 + x)·(1 - x + x^2 - ...) = 1`), exact collapse `fpsSignedProd_eq_pow`, and truncated evaluation at `x = -2` (`evalTruncNeg2_powOnePlusX_exact`).
   - **Main Theorem 1 (`signed_binomial_parity_exact`):** For EVERY `L : Nat` and EVERY signed Boolean sum `-L ≤ S ≤ L`,
     `(-1)^L · evalTruncNeg2 (2 * L) (fpsSignedProd L s) = signParity S` (`= (-1)^S` over `Int`, hence in EVERY field of ANY characteristic, replacing the Mathlib-only `upstream-checks/SignedBinomialEvaluation.lean`!).
2. **Pure-`Int` Hölder L1–L2–L4, Fourth-Moment Sign Bound, 3-Bank Centering, & Unconditional `Ω(d^{5/2})` Raw-Triangle Discrepancy:**
   - `int_cauchy_schwarz`: exact pure-`Int` Cauchy–Schwarz via double-sum squares.
   - **`int_holder_L1_L2_L4`**: exact pure-`Int` `(∑ x_i^2)^3 ≤ (∑ |x_i|)^2 · (∑ x_i^4)` (ZERO reals, ZERO square roots!).
   - **`signLinForm_moments_exact`** & **`signLinForm_L1_sq_lb`**: exact uniform sign-sum 2nd & 4th moments (`2^d · d` and `2^d · (3d^2 - 2d)`) giving `3 · (∑ |L_d|)^2 ≥ (2^d)^2 · d`.
   - `alt3Sum_kills_two_bank`, `alt3Sum_trilinear_monomial`, `alt3Sum_abs_le_eight`: exact 3-bank global-sign averaging annihilates EVERY two-bank correction `f(A,B) + g(B,Z) + h(A,Z)` while preserving the raw trilinear sum within factor `8`.
   - **Main Theorem 2 (`raw_triangle_signed_range_lb`):** Any residual bound `R` for signing the `d^3` schoolbook triangles (even after arbitrary two-bank corrections!) MUST satisfy **`192 · R^2 ≥ d^5`** (`R ≥ d^{5/2} / (8√3)`).
3. **Cleared-Denominator Rectangular-Grid (`11/5`) & Static-Signing (`27/13`) Optimization + `45/44` Formal-Rank Gap:**
   - **Main Theorem 3A (`rect_grid_11_5_lower_bound`):** At `ω = 9/4`, NO rectangular grid beats `11/5` (`max(240 Q + 10 s, 300 Q - 15 s) ≥ 264 Q`).
   - **Main Theorem 3B (`static_signing_27_13_lower_bound`):** Every static signing of a block decomposition pays `≥ 27/13` (`max(624 Q + 26 s, 780 Q - 143 s) ≥ 648 Q`).
   - **Main Theorem 3C (`formal_rank_extraction_gap_45_44`):** Extracting formal bilinear rank `≥ d^{9/4}` from an exact bit network of volume `d^{11/5}` forces `γ ≥ 45/44` (ratio gap `d^{1/20}`).
4. **Mod-4 Determinant Identity & Exponential Bank-Local Gauss-Sum Rank Barrier (`|T| ≥ 2^{d²}`):**
   - **Main Theorem 4A (`det_I_add_2M_mod4`):** For EVERY `n : Nat` and EVERY `n × n` integer matrix `M`, `det(I + 2M) ≡ 1 + 2·tr(M) (mod 4)` (proved by recursive Laplace expansion, zero permutations!).
   - **Main Theorem 4B (`int_scaled_id_rank_lb`):** Pure-`Int` division-free Schur-complement proof that `∑_{t < r} U_{i,t} V_{t,j} = c · δ_{i,j}` (`c ≠ 0`) forces **`N ≤ r`**!
   - **Main Theorem 4C (`bank_local_gauss_sum_rank_lb`):** Combined with exact binary Walsh orthogonality (`walsh_sq_eq_pow2_id`: `W^2 = 2^m · I`), proves ANY bank-local decomposition `∑_{t < T} f_t(A) g_t(B) h_t(Z) = (-1)^{⟨AB, Z⟩}` over `Int` (or any field with `2 ≠ 0`) requires **`T ≥ 2^{d²}`**!

## 2. Reproducing the Checks

```bash
lean lean/SignedBlockProductsAndOddCharBarriers.lean
python3 audits/signed_block_products_and_barriers_audit.py
```
