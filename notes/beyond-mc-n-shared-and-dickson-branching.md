# Moonshot #2 Breakthrough: Pushing Hybrid $\mathbb{F}_2$ `Circuit-SAT` Past $\mathrm{MC}(C) = n$ via Shared-Form Collapse & Dickson Quadratic Branching

**Date:** 30 November 2026  
**Lean proof:** [`lean/BeyondMcNQuadraticBranching.lean`](../lean/BeyondMcNQuadraticBranching.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/beyond_mc_n_quadratic_branching_audit.py`](../audits/beyond_mc_n_quadratic_branching_audit.py) (all 2 checks passed)

---

## 1. Summary of Results

In [`notes/hybrid-gf2-and-branching-circuit-sat.md`](hybrid-gf2-and-branching-circuit-sat.md), 1-gate Hybrid $\mathbb{F}_2$ + AND-Gate Branching solved `Circuit-SAT` in $\le 2^{\min(m, n)}$ leaves — shattering the $c = 3$ gate-count wall for all $\mathrm{MC}(C) < n$, and stalling at $\mathrm{MC}(C) = n$. Here we push **strictly past $\mathrm{MC}(C) = n$** via two exact algebraic mechanisms:

1. **Shared Linear-Form $k$-Gate Collapse (`shared_form_k_gates_collapse`, `k_shared_branch_leaves_le`, `k2_beats_brute_force_at_almost_2n`):**  
   Whenever a single $\mathbb{F}_2$-affine form $L$ feeds a bundle of $k \ge 2$ AND gates $y_1 = L \land R_1, \dots, y_k = L \land R_k$, branching once on $L \in \{0, 1\}$ linearizes all $k$ AND gates simultaneously (`m → m - k, d → d - 1`), bounding leaves by
   $$\mathrm{kLeaves}(t) \le 2^{\min(\lceil m / k \rceil, d)}.$$
   This beats brute-force $2^n$ exponentially all the way up to **$\mathrm{MC}(C) < k \cdot n$** (audited 25/25 exact against brute force at $\mathrm{MC}(C) = 1.5 n$ with $k = 2$: $\le 2^{0.75 n} \ll 2^n$ leaves).

2. **Dickson Normal Form Rank-1 & Rank-2 Quadratic Branching (`dickson_rank1_one_no_branch`, `dickson_rank1_zero_decomp`, `dickson_rank2_one_decomp`, `branch_3344_le_pow_8_5`):**  
   Even with **zero shared linear inputs** and $\mathrm{MC}(C) \ge n$, any quadratic constraint over $\mathbb{F}_2$ admits super-binary dimension drops:
   - Rank-1 $L_1 \land R_1 = 1$: `0` branching, dimension drop `2`;
   - Rank-1 $L_1 \land R_1 = 0$: `(1, 2)` Fibonacci branching ($\le 1.618^d$);
   - Rank-2 $(L_1 \land R_1) \oplus (L_2 \land R_2) = 1$: exact 4-way disjoint affine decomposition with dimension drops **`(3, 3, 4, 4)`**, proved in exact integer arithmetic (`branch_3344_key_ratio`: $2 \cdot 5^3 \cdot 8 + 2 \cdot 5^4 = 3{,}250 \le 4{,}096 = 8^4$) to satisfy $5^d T(d) \le 8^d$, i.e., **$T(d) \le 1.6^d \ll 2^d$** (saving a factor $(4/5)^d = 2^{-0.3219 d}$).

---

## 2. Updated Moonshot #2 Residual Wall

General $B_2$ circuits that resist all of our Moonshot #2 solvers simultaneously must now combine **all three**: (i) multiplicative complexity $\mathrm{MC}(C) \ge n$, (ii) low linear-form fan-out ($k = 1$, no shared AND inputs), **and** (iii) algebraic degree $\ge 3$ across nonlinear layers.
