# Moonshot #1: Multivariate Cook–Mertz Multilinear Catalytic Interpolation Engine

**Summary.** Lifts Batch 36's univariate $k$-th forward finite-difference engine to **arbitrary-arity multivariate multilinear polynomials** $P(x_0, \dots, x_{d-1}) = \sum_{S \subseteq [d]} c_S \prod_{i \in S} x_i$ over $\mathbb{Z}$ and modular rings $\mathbb{Z}/m\mathbb{Z}$ (including $\mathbb{Z}/2^{64}\mathbb{Z}$ and prime fields $\mathbb{F}_p$). This formally captures the exact multivariate node-evaluation mechanism underlying Cook–Mertz (STOC 2024) Tree Evaluation and Williams (STOC 2025) $\mathrm{TIME}(t) \subseteq \mathrm{SPACE}(\sqrt{t \log t})$.

## Main Machine-Checked Theorems (`lean/MultivariateCookMertzCatalytic.lean`)

1. **Coordinate-Independence Annihilation (`crossDiff_eq_zero_of_missing_coord`):**
   - For the $d$-fold cross-difference operator $\Delta_{a_0}^{(0)} \cdots \Delta_{a_{d-1}}^{(d-1)}$, **any** function $f : (\mathbb{N} \to \mathbb{Z}) \to \mathbb{Z}$ that does not depend on at least one coordinate $j < d$ satisfies `crossDiff d a f A = 0` identically for **every** catalytic garbage vector $A$ and step vector $a$.
2. **Complete Multilinear Garbage Cancellation (`crossDiff_prodMask_eq_zero_of_false`, `crossDiff_prodMask_all_true`, `crossDiff_multilinear_poly_exact`):**
   - Every proper multilinear monomial ($S \subsetneq \{0, \dots, d-1\}$) vanishes identically under `crossDiff d a`, while the full $d$-variable monomial evaluates to $\prod_{i=0}^{d-1} a_i$.
   - Hence for every $d$-variable multilinear polynomial $P$:
     $$\mathrm{crossDiff}\ d\ a\ P\ A = c_{\text{top}}(P) \cdot \prod_{i=0}^{d-1} a_i,$$
     **100% independent of all $d$ unknown catalytic garbage registers $A(0), \dots, A(d-1)$.**
3. **Explicit $(d+1)$-Register Catalytic Machine with Bit-for-Bit Restoration (`evalCrossDiff_exact_and_restore`, `evalCrossDiff_multilinear_mod_exact`):**
   - `evalCrossDiff` uses strictly **one accumulator `out`** plus the **$d$ catalytic registers `reg 0..d-1`**, executing exact $2^d$ oracle queries (`evalCrossDiffQueries_eq_pow2`) and $2(2^d - 1)$ reversible register updates (`reg k ← reg k ± a k`).
   - Restores **every** catalytic register bit-for-bit (`reg' = st.reg`) while writing `out' = out_0 + sgn * crossDiff d a f A_0` (exact over $\mathbb{Z}$ and modulo any $m > 0$).
4. **Exact Space Separation vs. Black Pebbling (`catalytic_beats_black_pebbling_space`):**
   - Catalytic register reuse uses $(d + 1) b + h$ bits vs. $((d - 1) h + 1) b$ bits for standard black pebbling — strictly smaller for every $d \ge 2, h \ge 5, b \ge 2$ (tight equality `10 = 10` at $d = 2, h = 4, b = 2$), giving a multiplicative $\Theta(h)$ register-word savings.

## Honest Scope
- This formalizes the exact algebraic and register-restoration engine of Cook–Mertz multivariate catalytic evaluation. Converting this into an unconditional superlinear deterministic RAM lower bound for 3-SAT still faces the Batch 21 expander block-fan-in barrier ($d \ge \sqrt{T / (4 w \log T)}$) on arbitrary random-access memory graphs.

## Artifacts
- Lean proof: `lean/MultivariateCookMertzCatalytic.lean`
- Audit: `audits/multivariate_cook_mertz_catalytic_audit.py`
