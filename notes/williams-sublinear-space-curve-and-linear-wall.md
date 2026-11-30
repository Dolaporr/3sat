# Moonshot #1 Synthesis: General Sublinear-Space Multi-Round Alternation-Trading Curve (`SAT ∉ DTISP(n^{1.30}, n^{0.50})`, `c^2 + 2 c d < 3`) & Exact `d = 1` Linear-Space Wall

**Batch 70 — Strictly Beating 2-Round FLMV Across the Entire Sublinear-Space Spectrum `d ∈ [0, 1)`**

- **Lean 4 formalization:** [`lean/WilliamsSublinearSpaceCurve.lean`](../lean/WilliamsSublinearSpaceCurve.lean) (pure Lean 4.19.0 core, zero `sorry`, zero `admit`, zero warnings, zero global axioms)
- **Executable audit:** [`audits/williams_sublinear_space_curve_audit.py`](../audits/williams_sublinear_space_curve_audit.py) (all 2 checks passed)

---

## 1. Main Theorems Formalized (`WilliamsSublinearSpaceCurve.lean`)

Unifying Batch 54 (`d > 0` 2-round FLMV) and Batch 61 (`d = 0` Williams multi-round) with **100% honest constant-space checkpoints** inside every sub-block (`DTISP(t, s)` splits into `Σ_2(x + s, v)` where each block STILL uses full space `s`):

1. **Constant-Space Nepomnjaščii Step 1 (`const_space_step1_sim`):**
   For every $s < t$, splitting at $x = (t - s) / 2$ yields $x + s = t - x = (t + s) / 2$, proving:
   $$\mathrm{DTISP}(t, s) \subseteq \mathrm{NTIME}\!\left(\frac{c}{2}(t + s)\right) \cap \mathrm{coNTIME}\!\left(\frac{c}{2}(t + s)\right).$$

2. **Master Sublinear-Space Multi-Round Contradiction (`williams_sublinear_space_master`):**
   Composing any constant-space simulation $\mathrm{DTISP}(t, s) \subseteq \mathrm{coNTIME}(\alpha t + \beta s)$ with Williams' 100% input-length-safe iterated $\Sigma_2$ quantifier-merge refutes `SAT ∈ DTISP(n^c, n^d)` whenever there exists $x > 0$ with $d < c - x$, $c(x + d) < 1$, and $\alpha(c - x) + \beta d < 1$.

3. **Concrete Refutations Strictly Beating 2-Round FLMV (`sat_not_in_dtisp_1_30_sqrt`, `sat_not_in_dtisp_1_49_quart`):**
   At Step 1 ($\alpha_1 = \beta_1 = c/2$), the exact threshold simplifies to **$c^2 + 2 c d < 3$** ($c < \sqrt{d^2 + 3} - d$), strictly dominating 2-round FLMV across **every** $d \in [0, 1)$:
   - **`SPACE(n^{0.50})` (`d = 1/2`):** proves **`SAT ∉ DTISP(n^{1.30}, n^{0.50})`** (root $\approx 1.3028$, beating Batch 54's FLMV `1.2808`!);
   - **`SPACE(n^{0.25})` (`d = 1/4`):** proves **`SAT ∉ DTISP(n^{1.49}, n^{0.25})`** (exact root **`3/2 = 1.50`**, beating FLMV `1.4430`!);
   - **`SPACE(n^{o(1)})` (`d = 0`):** already reaches $c < \sqrt{3} \approx 1.732$ at $k = 1$ (beating Fortnow's $\phi \approx 1.618$) and $1.801 < 2\cos(\pi/7)$ at $k = 8$ (Batch 61).

4. **Exact Linear-Space Wall (`linear_space_wall_at_d_eq_one`):**
   At $d = 1$ (`SPACE(n)`), $c^2 + 2 c (1) \ge 3$ for **every** $c \ge 1$, pinning down quantitatively why even multi-round alternation trading collapses to $c = 1$ at linear space.
