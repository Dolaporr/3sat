# Moonshot #2: First-Principles Schöning $(4/3)^n$ 3-SAT Random-Walk Speedup, PPZ Coding Lemma & Exact Tseitin Wall ($c \ge 2$)

**Summary.** Formalizes **100% from first principles in exact natural-number arithmetic** (zero Stirling's formula, zero real analysis, zero axioms) both Schöning's landmark $(4/3)^n$ 3-SAT random-walk speedup and the PPZ Satisfiability Coding critical-clause lemma, and proves the exact quantitative Tseitin auxiliary-variable wall showing why black-box $k$-CNF reductions cannot break $2^n$ on `SIZE(c·n)` Boolean circuits once $c \ge 2$.

## Main Machine-Checked Theorems (`lean/SchoningAndPpzKsatSpeedup.lean`)

1. **Exact Binomial Theorem & Direct-Walk $k$-SAT Speedup (`binomial_sum_exact`, `schoning_direct_walk_ksat_exact`):**
   - Proves $\sum_{r=0}^n \binom{n}{r} a^r b^{n-r} = (a + b)^n$ on `Nat`, yielding the exact direct-walk hitting bound $\Pr[\text{hit } a] \ge \big(\frac{k+1}{2k}\big)^n$ (already $1.5^n \ll 2^n$ for 3-SAT without any backtracking!).
2. **Schöning's Full $(4/3)^n$ 3-SAT Theorem (`trinomial_peak_at_d`, `pow27_le_central_trinomial`, `schoning_3sat_full_walk_four_thirds_exact`):**
   - Proves exact unimodality of $\binom{3d}{r} 2^{3d - r}$ peaking at $r = d$, yielding $27^d \le (3d + 1) \binom{3d}{d} 2^{2d}$ without Stirling's approximation.
   - Averaging over all $2^n$ initial assignments proves in exact integer form:
     $$27^n \cdot 3^n \le (3n + 1) \cdot 2^n \cdot H_n \iff \Pr[\text{3n-step walk finds } a] \ge \frac{1}{3n + 1} \left(\frac{3}{4}\right)^n.$$
3. **PPZ Satisfiability Coding Critical-Clause Theorem (`ppz_isolated_critical_clause`, `critical_clause_unique_true_var`):**
   - Every coordinate $i < n$ of an isolated satisfying assignment $a$ of a CNF $\Phi$ possesses a critical clause $C_i \in \Phi$ whose **only** satisfied literal under $a$ has variable $i$.
4. **Exact Tseitin Auxiliary-Variable Wall (`tseitin_auxiliary_variable_wall`):**
   - Proves $2^n \cdot 3^{3n} < 4^{3n}$ (i.e. $54^n < 64^n$) for every $n \ge 1$: encoding a `SIZE(c·n)` circuit into 3-CNF with $(c + 1) n$ variables pushes Schöning's $(4/3)^{(c+1)n}$ strictly **above** $2^n$ brute force as soon as $c \ge 2$! This formally explains why native circuit-level solvers (like our Batches 27/30/37/42 GF(2) + Dickson/Tribonacci engines) are essential for Moonshot #2.

## Artifacts
- Lean proof: `lean/SchoningAndPpzKsatSpeedup.lean`
- Audit: `audits/schoning_and_ppz_ksat_audit.py`
