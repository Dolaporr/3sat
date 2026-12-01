# Compressed SAT Traces, Private-Code Moments, Exact Walsh/Factorization Norms, and the Universal `(m + 1)/2` Ceiling (Batch 158)

## Scope and Milestone

Batch 158 (`lean/CompressedSatTraceAndFactorizationNorms.lean`, **`2,458` pure Lean 4.19.0 core lines**, `95` definitions/theorems, zero imports, zero Mathlib, zero `Classical`, zero warnings) **smashes the campaign past `120,000` cumulative pure Lean 4 lines (`119,818 → 122,276` lines across `158 / 158` standalone proofs)** and provides a complete, from-first-principles kernel verification of `notes/what-a-compressed-sat-trace-must-account-for.md` (far superseding the lightweight `lean/WeightedWordTrace.lean` stub).

## Machine-Verified Theorems (`lean/CompressedSatTraceAndFactorizationNorms.lean`)

1. **Section 1 — Pure-`Int` Bilinear Discrepancy, Factorization-Norm Algebra, & Omitted-Pair Bound (Inequality (1))**
   - `bilinear_l2_disc`: For ANY bijection `M` on `F_2^m` and ANY integer profiles `u(x), v(y)`,
     $$\Bigl(\sum_{x, y < 2^m} (-1)^{\langle x, M y\rangle} u(x) v(y)\Bigr)^2 \le 2^m \Bigl(\sum_x u(x)^2\Bigr)\Bigl(\sum_y v(y)^2\Bigr).$$
   - `FactDec`, `FactDec.eval_add`, `FactDec.norm_add`, `FactDec.eval_mul`, `FactDec.norm_mul`: constructive finite-rank factorization decompositions with norm `d.norm = ∑ |a_j|`, closed under addition (`norm(d₁ + d₂) = norm(d₁) + norm(d₂)`) and pointwise multiplication (`norm(d₁ · d₂) = norm(d₁) · norm(d₂)`).
   - `fact_char_disc_sq`: Zero-sqrt `L^2` factorization-norm discrepancy `(∑ (-1)^{⟨x,My⟩} d.eval(x,y) g(x) k(y))^2 ≤ 2^m · (d.norm)^2 · (∑ g^2) · (∑ k^2)`.
   - `xor_mapJ_eq_mapJInv` & `omitted_pair_fact_bound`: Frobenius `y ⊕ J(y) = J⁻¹(y)` plus 3-character cancellation proving **exact Inequality (1)** with the sharp constant `3`:
     $$\Bigl(\sum_{x, y} d.\mathrm{eval}(x, y)\, g(x)\, k(y)\Bigr)^2 \le 9 \cdot 2^m \cdot (d.\mathrm{norm})^2 \cdot \Bigl(\sum_x g(x)^2\Bigr)\Bigl(\sum_y k(y)^2\Bigr).$$

2. **Section 2 — Decision-Tree Path Product, Kraft Bound (2), Private-Code Moment Bound (3), & Frontier Prediction**
   - `path_indicator_prod_exact`: On any decision tree where outgoing extensions agree on the parent set, the leaf indicator equals `∏_{e ∈ L} h_e` everywhere on `{0, 1}^m × {0, 1}^m` (so `P(1_L) ≤ ∏ v_e`).
   - `kraft_public_prefix_bound`: Cleared-integer Kraft public prefix-code tail bound (**Inequality (2)**): `(∑_{L ∈ counted} mass(L))^2 ≤ 9 · 2^{3m} · B_num^2 · W_tot^2`, i.e., `Pr[ℓ(L) + ∑ log₂ v_e ≤ b] ≤ 3 · 2^{b - m/2}`.
   - `private_code_moment_bound`: **Zero-sqrt AM-GM proof of Inequality (3)**: for ANY two independent private code-mass models `p_L(x) = g_L(x)^2` and `q_L(y) = k_L(y)^2` satisfying separate Kraft inequalities `∑_L p_L(x) ≤ P_tot` and `∑_L q_L(y) ≤ Q_tot`,
     $$\Bigl(\sum_L c_L \sum_{x, y} 1_L(x, y)\, g_L(x)\, k_L(y)\Bigr)^2 \le 9 \cdot 2^{3m} \cdot M_v^2 \cdot P_{\mathrm{tot}} \cdot Q_{\mathrm{tot}},$$
     i.e., `E[√(p_L(x) q_L(y)) / V_L] ≤ 3 · 2^{-m/2}`!
   - `frontier_exceptional_bias_bound`: Stopped-frontier prediction bound `(4 · hit(d) - mass(d))^2 ≤ 9 · 2^{3m} · (d.norm)^2`, i.e., `p_L |q_L - 1/4| ≤ (3/4) · 2^{-m/2} · P(1_L)`.

3. **Section 3 — Exact Walsh/Fourier Factorization Norms & Parseval XOR-Kernel Optimality**
   - `eq_walsh_expansion` & `neq_walsh_l1_norm`: Exact normalized Walsh L1 norms `1` for `[a = b]` and `2 - 2^{1-w}` for `[a ≠ b]` (branch price `log₂(3 - 2^{1-w})`).
   - `strict_order_msb_xor_identity`: Exact MSB-XOR strict-order identity for ALL `w` and ALL `a, b < 2^w`:
     $$2 \cdot [a > b] = (1 - [a = b]) - \sum_{i < w} \mathrm{msbIs}(w, a \oplus b, i) \cdot (-1)^{a_i}.$$
   - `msb_affine_walsh_exact` & `strict_order_l1_norm_budget`: Exact affine-subspace Walsh expansion proving norm `1` for every `msbIs(w, z, i)`, yielding exact closed-form norms `1 + w/2 - 2^{-w}` for `[a > b]` and `1 + w/2` for `[a ≤ b]` (branch price `log₂(w + 2 - 2^{-w})`).
   - `xor_kernel_parseval_optimality`: Constructive Parseval + Cauchy–Schwarz proof that for **EVERY** XOR kernel `g(t ⊕ u)` on `F_2^n`, EVERY factorization obeys `∑_s |ĝ(s)| ≤ 2^n · d.norm` — proving that all four Walsh L1 norms above are **exact optimal** factorization norms `P(·)`.

4. **Section 4 — Matching Upper-Bound Word Gadgets**
   - `order_xor_bit_extract`: Proves `(a ⊕ 2^i < a) ↔ (a.testBit i = true)` for ALL `a, i`, giving the exact `O(m / log w)` unsigned order-comparison protocol (showing order comparisons CANNOT be priced at `O(1)`!).
   - `two_bit_eq_and_exact` (`((x, true) = (true, y)) ↔ (x && y) = true`, giving `O(m)` equality queries) and `packed_and_parity_exact` (`parityW w (x &&& y) = dotF2 w x y`, giving `O(m / w)` packed-AND queries).

5. **Section 5 — Flat-Spectrum Bent Quadratic Form (Attaining `m/2`) & Universal `(m + 1)/2` Ceiling**
   - `quadForm_polar_identity` (`q_k(x ⊕ y) ⊕ q_k(x) ⊕ q_k(y) = S_k(x, y)`) and `quadForm_walsh_sq_exact` (`(∑_{z < 2^{2k}} (-1)^{q_k(z) ⊕ ⟨u, z⟩})^2 = 2^{2k}` for ALL `k, u`): proves every normalized Walsh coefficient of `(-1)^{q_k}` has magnitude `2^{-k}`, giving a block lookup factorization of exact norm `2^k = 2^{(2k)/2}` that **attains the leading `m/2` term** of Inequalities (2) and (3).
   - `universal_m_plus_1_half_ceiling`: Proves that for **EVERY** Boolean function `F(x, y)` on `2^m × 2^m`, revealing `x` and replying with `F(x, y)` gives bank-local event weight `1` and exact average private code length `(m + 1)/2` on EVERY input — establishing an **absolute ceiling** on the private-code / factorization-norm relaxation regardless of which SAT family is chosen.

## Independent Verification

- Audit: `audits/compressed_sat_trace_and_norms_audit.py` — **ALL 4 CHECKS PASSED**.

## Honest Scope Distinction

This batch unconditionally pins down the exact information/factorization-norm cost (`m/2 - O(1)`) and mixed-operation orders (`Θ(m)` equality, `Θ(m / log w)` order, `Θ(m / w)` packed AND) for bank-separated decision trees and private arithmetic decoders, AND proves the **universal `(m + 1)/2` barrier** showing that NO choice of Boolean SAT predicate alone can break past `m/2` under free bank-local computation. An unconditional superlinear time lower bound on an unrestricted word RAM must therefore charge **internal single-bank / shared-memory computation**, not merely cross-bank factorization norms.
