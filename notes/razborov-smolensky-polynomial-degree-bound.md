# Moonshot #2 Engine: First-Principles Razborov–Smolensky (1987) Polynomial Method (`PARITY` Inapproximability Over $\mathbb{F}_3$ & `d = Ω(√n)`)

**Batch 67 — Pure-`Nat` Stirling-Free Proof of Razborov–Smolensky Inapproximability**

- **Lean 4 formalization:** [`lean/RazborovSmolenskyPolynomialBound.lean`](../lean/RazborovSmolenskyPolynomialBound.lean) (pure Lean 4.19.0 core, zero `sorry`, zero `admit`, zero warnings, zero global axioms)
- **Executable audit:** [`audits/razborov_smolensky_polynomial_audit.py`](../audits/razborov_smolensky_polynomial_audit.py) (all 2 checks passed)

---

## 1. Main Theorems Formalized (`RazborovSmolenskyPolynomialBound.lean`)

1. **Exact $\mathbb{F}_3$ Sign-Cube Monomial Collapse (`smolensky_monomial_collapse`):**
   Encoding `{false, true} ↦ {1, 2} ⊂ F_3` (`sign3_sq_mod3`: $y_i^2 \equiv 1 \pmod 3$), whenever a degree-$d$ polynomial $P$ agrees with $\mathrm{PARITY}(y) = \prod_{i=1}^n y_i$ on a subset $G \subseteq \{0, 1\}^n$, every high-degree monomial $M_S(y)$ with $|S| > n / 2$ collapses on $G$ to $P(y) \cdot M_{\overline{S}}(y)$ of degree $\le d + (n - |S|) \le n/2 + d$.

2. **Pure-`Nat` Cardinality Dimension Bound (`smolensky_agreement_le_binomSum`):**
   Since all $3^{|G|}$ functions $G \to \mathbb{F}_3$ are realized on $G$ by the $3^{\mathrm{binomSum}(n, n/2 + d)}$ multilinear $\mathbb{F}_3$-polynomials of degree $\le n/2 + d$, pure-`Nat` power monotonicity (`le_of_pow3_le_pow3`) gives:
   $$|G| \le \sum_{k=0}^{\lfloor n/2 \rfloor + d} \binom{n}{k}.$$

3. **Stirling-Free Central Binomial & Correlation Bounds (`central_binom_sq_bound`, `razborov_smolensky_parity_inapprox`, `smolensky_three_quarters_forces_sqrt_n`):**
   - Pure `Nat` induction proves $(2m + 1) \binom{2m}{m}^2 \le 16^m$ (using only $(2k+3)(2k+1) = 4k^2 + 8k + 3 \le 4(k+1)^2$!) and exact row symmetry (`choose_symm`, `choose_le_central_even`, `binomSum_half_plus_d_bound`).
   - Consequently, for every $n = 2m$ ($m \ge 1$) and every degree-$d$ $\mathbb{F}_3$-polynomial agreeing with `PARITY` on $|G|$ inputs:
     $$(|G| - 2^{2m - 1})^2 (2m + 1) \le (d + 1)^2 \cdot 16^m \quad \Longrightarrow \quad \frac{|G|}{2^{2m}} \le \frac{1}{2} + \frac{d + 1}{\sqrt{2m + 1}}.$$
   - Achieving $\ge 3/4$ agreement forces $2m + 1 \le 16(d + 1)^2$, i.e., **$d = \Omega(\sqrt{n})$** (and exact agreement forces $d \ge n/2$, `smolensky_exact_parity_deg_ge_half`).

---

## 2. Role in Moonshot #2

Razborov–Smolensky is the algebraic foundation behind `AC^0[p]` lower bounds and directly illuminates why **Williams' algorithmic method** (`ACC^0` -> `NEXP ⊈ ACC^0`, Moonshot #2) can succeed via low-degree / `SYM+` polynomial representations on constant-depth circuits while hitting a steep degree explosion on unrestricted linear-size fan-in-2 circuits (Batch 49's Tseitin wall and Batch 55's Valiant cut budget).
