# Moonshot #2 Deep Dive: Cubic & General Degree-$r$ $\mathbb{F}_2$ Monomial Branching (Exact Tribonacci $1.85^d \ll 2^d$)

**Date:** 30 November 2026  
**Lean proof:** [`lean/DegreeRMonomialBranchingSat.lean`](../lean/DegreeRMonomialBranchingSat.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/degree_r_monomial_branching_audit.py`](../audits/degree_r_monomial_branching_audit.py) (all 2 checks passed)

---

## 1. Summary of Results

Attacking the algebraic degree-$\ge 3$ wall isolated in [`notes/beyond-mc-n-shared-and-dickson-branching.md`](beyond-mc-n-shared-and-dickson-branching.md):

1. **Exact Cubic 3-Way Disjoint Decomposition & Tribonacci Bound (`cubic_monomial_one_no_branch`, `cubic_monomial_zero_3way_decomp`, `tribonacci_le_pow_37_20`):**  
   - A degree-3 monomial forced to `1` ($L_1 \land L_2 \land L_3 = 1$) requires `0` branches, drops $\mathbb{F}_2$-dimension by `3`, and eliminates `2` cascaded AND gates simultaneously.
   - Forced to `0` ($L_1 \land L_2 \land L_3 = 0$), it decomposes disjointly into `(1, 2, 3)` dimension drops, proved in exact integer arithmetic (`tribonacci_key_ratio`: $20 \cdot 37^2 + 20^2 \cdot 37 + 20^3 = 50{,}180 \le 50{,}653 = 37^3$) to satisfy
     $$20^d \cdot T(d) \le 37^d \implies T(d) \le 1.85^d \ll 2^d.$$
   - Audited by a working Python cubic Tribonacci solver matching brute force 25/25 on systems of degree-3 constraints at $\mathrm{MC} = 1.33 n > n$.

2. **Arbitrary Fixed Degree-$r$ Disjoint Decomposition & Strict Speedup (`degree_r_monomial_zero_disjoint_decomp`, `firstFalseAt_unique`, `degree_r_block_strict_speedup`):**  
   For **every** fixed degree $r \ge 1$, $\bigwedge_{i=1}^r L_i = 0$ decomposes into $r$ pairwise-disjoint affine branches indexed by the unique first `false` coordinate (`FirstFalseAt j bs`, dimension drops $1, 2, \dots, r$), yielding strict exponential savings $(2^r - 1)^k < 2^{r k}$ over $2^n$ across sequential degree-$r$ blocks.
