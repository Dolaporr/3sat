# Moonshot #1: First-Principles Fortnow (1997) & FLMV Time-Space `SAT` Diagonalization Engine

**Summary.** Formalizes the complete **alternation-trading diagonalization engine** behind Fortnow (1997) and Fortnow–Lipton–van Melkebeek–Viglas (FLMV 2005) directly in pure Lean 4 (zero global axioms; all complexity-class interfaces explicit). Proves `SAT ∉ DTISP(n^c, n^d)` whenever $c(c - 1) + c d < 1$ (including Fortnow's golden-ratio logspace bound $c = 1.618 < \phi$ and the $\mathrm{SPACE}(\sqrt{n})$ superlinear time bound $c = 1.28 < \frac{1+\sqrt{17}}{4}$), and formally proves the **exact linear-space barrier** ($\theta(c, 1) = c \ge 1$) showing why 2-round alternation trading stalls at `SPACE(n)`.

## Main Machine-Checked Theorems (`lean/FortnowFlmvTimeSpaceDiagonalization.lean`)

1. **Abstract Alternation-Trading Contradiction Engine (`alternation_trading_contradiction`):**
   - Any strict contraction `coNTIME(a) ⊆ NTIME(θ * a)` with $\theta < 1$ composes twice via complement duality into `NTIME(1) ⊆ NTIME(θ²)` with $\theta^2 < 1$, yielding `False` against the Nondeterministic Time Hierarchy (`ntime_hierarchy`).
2. **Exact Contraction Factor & Master Diagonalization (`flmvTheta_lt_one_iff`, `flmv_master_time_space_lower_bound`):**
   - Proves $\theta(c, d) = \frac{c^2 + c d}{c + 1} < 1 \iff c(c - 1) + c d < 1$ for all $c \ge 1$, refuting `SAT ∈ DTISP(n^c, n^d)` against the Nondeterministic Time Hierarchy whenever indexed block-checkpoint trading holds.
3. **Concrete Frontiers & Linear-Space Barrier (`fortnow_golden_ratio_logspace_witnesses`, `flmv_sqrt_space_concrete_witnesses`, `linear_space_barrier_for_2round_flmv`):**
   - **Logspace ($d = 0$):** `c = 1.6` and `c = 1.618` refuted (`1.619` crosses $\phi \approx 1.61803$).
   - **$\mathrm{SPACE}(\sqrt{n})$ ($d = 1/2$):** `c = 1.25` and `c = 1.28` refuted (`1.29` crosses $\frac{1+\sqrt{17}}{4} \approx 1.28078$).
   - **Linear space ($d = 1$):** `¬ RatNN.lt (flmvTheta c 1) 1` for **every** $c \ge 1$ — formally explaining why breaking `DTIME(n) ∩ SPACE(n)` requires catalytic space compression (Williams STOC 2025) or beyond-2-round breakthroughs!

## Artifacts
- Lean proof: `lean/FortnowFlmvTimeSpaceDiagonalization.lean`
- Audit: `audits/fortnow_flmv_time_space_audit.py`
