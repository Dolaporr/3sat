# Moonshot #1 Breakthrough: First-Principles Williams (2006/2008) Multi-Round Alternation-Trading (`SAT ∉ DTISP(n^{1.801}, n^{o(1)})`, `c < 2 cos(π/7)`) & Buss–Williams Barrier

**Batch 61 — Breaking Past Fortnow's Golden Ratio $\phi \approx 1.618$ and Williams 2005's $1.7548$ to $2\cos(\pi/7) \approx 1.8019377$**

- **Lean 4 formalization:** [`lean/WilliamsMultiRoundAlternationTrading.lean`](../lean/WilliamsMultiRoundAlternationTrading.lean) (pure Lean 4.19.0 core, zero `sorry`, zero `admit`, zero warnings, zero global axioms)
- **Executable audit:** [`audits/williams_multi_round_alternation_audit.py`](../audits/williams_multi_round_alternation_audit.py) (all 2 checks passed)

---

## 1. Main Theorem: 100% Input-Length-Safe Multi-Round Alternation Trading

Extending Batch 54's 2-round Fortnow/FLMV engine ($\phi \approx 1.618$), we formalize **Williams' multi-round alternation-trading diagonalization** with **100% input-length-safe** quantifier rules (every inner speedup requires `u ≤ v`, i.e., inner running time $\ge$ outer witness length!) directly in pure Lean 4:

1. **Fortnow–van Melkebeek Inductive Contraction Ladder (`fvm_ratio_ladder`):**
   Define $r_0 = 1$ and $r_{k+1} = \frac{c \cdot r_k}{1 + r_k}$. Using balanced splits `balSplit a r = (r / (1 + r)) * a` (so outer guess length $x$ equals inner `coNTIME` time $r(a - x)$ identically!), induction on $k$ proves for EVERY $k \ge 0$:
   $$\mathrm{DTISP}(n^a, n^{o(1)}) \subseteq \mathrm{NTIME}(n^{r_k \cdot a}) \cap \mathrm{coNTIME}(n^{r_k \cdot a}),$$
   with $r_k \downarrow c - 1$ monotonically (`fvmRatio_ge_c_sub_one`).

2. **Iterated $\Sigma_2$ Quantifier-Merge Contraction (`sigma2_iterated_quantifier_merge`):**
   For any split $x \in (0, c)$ with $c x < 1$ and $\theta := r_k (c - x) < 1$:
   - Base step (`dtisp_to_sigma2_base`): `DTISP(c * a) ⊆ Σ_2(x * a, θ * a)`.
   - Merge loop: while $v = \theta^j a > x a$, the inner `∀(v)` runs in time $v \ge x a$ (100% input-length-safe!), expands via `coNTIME(v) ⊆ Σ_2(x v, θ v)` with $x v \le x a$, and **merges the two adjacent $\exists$ quantifiers** into `Σ_2(x a, θ^{j+1} a)`!
   - By our 5-line first-principles `Nat` Bernoulli inequality (`nat_bernoulli_succ`: $p^m (p + m) \le p (p + 1)^m$), `exists_rat_pow_le` constructs an explicit finite $m = \theta.\text{num} \cdot x.\text{den}$ such that $\theta^m \le x$, reaching `Σ_2(x a, x a)`!

3. **Master Contradiction (`williams_multi_round_master_theorem`):**
   One final input-length-safe speedup `Σ_2(x, x) ⊆ NTIME(c * x)` yields `NTIME(1) ⊆ NTIME(c * x)` with $c x < 1$, directly refuting the **Nondeterministic Time Hierarchy**!

4. **Concrete Machine-Checked Refutation Witnesses (`williams_concrete_witnesses_past_phi`, `sat_not_in_dtisp_1_801`):**
   - `c = 7/4 = 1.75` (`k = 3, x = 1/2`): beats Fortnow's Golden Ratio $\phi \approx 1.618$!
   - `c = 9/5 = 1.80` (`k = 7, x = 111/200`): beats Williams 2005's $1.7548$!
   - `c = 1801/1000 = 1.801` (`k = 8, x = 111/200`): proves **`SAT ∉ DTISP(n^{1.801}, n^{o(1)})`** (within `0.00094` of $2\cos(\pi/7) \approx 1.8019377$)!

5. **Exact Cubic Threshold & Buss–Williams Optimality Barrier (`williams_cubic_bracket`, `buss_williams_2cos_pi7_barrier`):**
   - Proves `1.801 < 2 cos(π/7) < 1.802` via the exact integer sign flip of $c^3 - c^2 - 2c + 1$.
   - Proves that whenever $c^3 - c^2 - 2c + 1 \ge 0$ (i.e. $c \ge 2\cos(\pi/7)$), **EVERY** $r \ge c - 1$ (hence every `fvmRatio c k`) and **EVERY** $x$ with $c x \le 1$ satisfies $r(c - x) \ge 1$, pinning down why pure logspace alternation trading stalls at $2\cos(\pi/7) < 2$.

---

## 2. Scientific Honesty & Context

This theorem yields an unconditional superlinear lower bound (`n^{1.801}`) for `SAT` in the **sublinear/logspace deterministic time-space model `DTISP(n^c, n^{o(1)})`**, NOT for unrestricted linear-space RAMs (`SPACE(n)`). Crossing from `SPACE(n^{o(1)})` to `SPACE(n)` remains the central open barrier of Moonshot #1.
