# Batch 112: Impagliazzo–Pudlák–Sgall (STOC 1999) Polynomial Calculus Size–Degree Tradeoff & Unconditional `2^{Ω(n)}` `PC` Size Lower Bound for `3-SAT` over `GF(3)`

- **Lean 4 formalization:** [IpsPolynomialCalculusSizeLowerBound.lean](../lean/IpsPolynomialCalculusSizeLowerBound.lean) (`1,823` lines, pure Lean 4.19.0 core, ZERO imports, ZERO Mathlib, ZERO Classical axioms, ZERO reals, ZERO logs, ZERO `sorry`, ZERO `admit`, ZERO warnings)
- **Executable audit:** [ips_polynomial_calculus_size_audit.py](../audits/ips_polynomial_calculus_size_audit.py) (all 3 audits passed: static check, all multilinear `GF(3)` bitmask identities & `±1 ↔ {0, 1}` affine bijection across `200` random polynomials, and live IPS fat-monomial averaging/shrinkage across `50` `PC` traces with `0` violations)
- **Cumulative campaign Lean 4 total:** **`72,922` pure Lean 4 lines** across `112 / 112` standalone files

## Overview

In Batch 108 ([TseitinPolynomialCalculusDegreeBound.lean](../lean/TseitinPolynomialCalculusDegreeBound.lean)), we broke strictly beyond Resolution by proving Grigoriev (1998) / BGIP (1999)'s unconditional `Ω(n)` **Polynomial Calculus (`PC`) degree lower bound** for `Tseitin(G, σ)` over `GF(3)`. In Batch 112, we upgrade that degree bound to an **unconditional `2^{Ω(n)}` Polynomial Calculus *SIZE* lower bound** by formalizing the **Impagliazzo–Pudlák–Sgall (STOC 1999) Size–Degree Tradeoff** (`size(π) = 2^{Ω((D - k)^2 / N)}`) 100% constructively in pure `Nat`!

## Main Theorems Proved from First Principles

1. **Multilinear `GF(3)` Polynomial Calculus & IPS Glue Lemma (`pcProof_lift_restrict0`, `pcProof_glue_restrictions`):**
   - Represents multilinear polynomials modulo `x_i^2 - x_i = 0` functionally (`Poly := Nat → F3`) with exact bitmask operations `polyMulVar`, `polyRestrict0` (`x_i ← 0`), `polyRestrict1` (`x_i ← 1`), `polyMulOneMinus` (`(1 - x_i) · P`), and `polyQuot1`.
   - Proves exact algebraic identities:
     - `polyMulOneMinus_restrict0`: `(1 - x_i) · P|_{x_i = 0} = (1 - x_i) · P`
     - `polyRestrict1_eq_add_mulOneMinus`: `P|_{x_i = 1} = P + (1 - x_i) · polyQuot1 i P`
   - Proves **`pcProof_lift_restrict0`**: any degree-`≤ D` `PC` refutation of `𝒜|_{x_i = 0}` lifts to a degree-`≤ D + 1` `PC` derivation of `1 - x_i` from `𝒜`.
   - Proves **`pcProof_glue_restrictions`**: combining a degree-`≤ D0` refutation of `𝒜|_{x_i = 0}` and a degree-`≤ D1` refutation of `𝒜|_{x_i = 1}` (over axioms of degree `≤ k`) produces a `PC` refutation of `𝒜` of degree **`≤ max (max (k + 1) (D0 + 1)) D1`** — critically incurring **ZERO `+ 1` degree blowup on the `x_i = 1` branch**!

2. **Constructive Averaging, Restriction Shrinkage & IPS Double Recursion (`ips_double_recursion`, `ips_pc_size_degree_tradeoff`):**
   - Proves exact double-counting (`sumActiveFreq_ge_mul_fatCount`) and constructive pigeonhole averaging (`exists_high_freq_active_var`): if `H` distinct fat monomials of degree `≥ d` occur on `m` active variables, some active variable `i*` satisfies `d * H ≤ m * varFreq i*`.
   - Proves `fatCount_restrict0_add_varFreq_le` (`H_0 * m ≤ H * (m - d)`) and exact half-block bijection `fatCount_restrict1_le` (`H_1 ≤ H`), with both restrictions reducing active variable count `m → m - 1` (`traceActive_restrict0`, `traceActive_restrict1`).
   - Proves pure-`Nat` double recursion **`ips_double_recursion`**: if `fatCount N d lines * (N - d)^r < N^r`, then `𝒜` has a `PC` refutation of degree `≤ max (k + 1) d + r`.
   - **Main Theorem 1 (`ips_pc_size_degree_tradeoff`):** If `𝒜` (axiom degree `≤ k`, `N` variables) has NO `PC` refutation of degree `≤ D` (`1 ≤ d`, `max (k + 1) d + r ≤ D`), then EVERY `PC` refutation `π` of `𝒜` satisfies:
     $$\mathrm{pcMonomialSize}(N, \pi) \cdot (N - d)^r \ge N^r \qquad \left(\text{i.e., } \mathrm{size}(\pi) \ge \left(1 + \frac{d}{N - d}\right)^r = 2^{\Omega((D - k)^2 / N)}\right).$$

3. **Affine `±1 ↔ {0, 1}` Isomorphism & Unconditional `2^{Ω(n)}` Tseitin `PC` Size Bound (`affine_gf3_pm1_01_bijection`, `tseitin_pc_exponential_size_lower_bound`):**
   - Proves `toPm1 x = 1 + x` and `to01 y = y + 2` form an exact degree-preserving `GF(3)` bijection mapping `x_i^2 - x_i = 0` ↔ `y_i^2 - 1 = 0`.
   - **Main Theorem 2 (`tseitin_pc_exponential_size_lower_bound`):** Whenever `D ≥ 2(k + 1)` and `N ≤ q · (D / 2)` (`q ≥ 2`, linear degree `D = Ω(N)` as proved for constant-degree expander `Tseitin(G, σ)` in Batch 108), EVERY `PC` refutation `π` satisfies:
     $$\mathrm{pcMonomialSize}(N, \pi) \cdot (q - 1)^{D/2} \ge q^{D/2} \qquad (= 2^{\Omega(N)}).$$
   - Kernel-verifies concrete exponential growth rates (`sample_ips_exp_curve_verified`: `8^50 > 793 * 7^50`, `4^20 > 315 * 3^20`, `3^20 > 3325 * 2^20`).

## Scientific Scope & Open Barriers

This theorem proves an **unconditional `2^{Ω(n)}` size lower bound for Polynomial Calculus (`PC`) refutations over `GF(3)`** (strictly stronger than Resolution over `char ≠ 2` in that `PC` reasons algebraically with linear combinations and monomial multiplications, though `PC` is still weaker than Frege / Extended Frege). It does not imply superlinear deterministic abstract-RAM lower bounds for unrestricted `3-SAT`.
