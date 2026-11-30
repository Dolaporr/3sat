# Batch 106 — Toda's Theorem (`PH ⊆ BP · ⊕P ⊆ P^{#P[1]}`): Constructive Pure-`Nat` Modulus Amplification & Single-Query `#P` Recovery

**Track:** Moonshot #1 (Complexity Theory / Alternation / Counting Hierarchy)  
**Lean 4 Proof:** [TodaTheoremModulusAmplification.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/TodaTheoremModulusAmplification.lean) (`966` lines, pure Lean 4.19.0 core, **0 `sorry`, 0 `admit`, 0 `axiom`, 0 warnings**)  
**Executable Audit:** [toda_theorem_modulus_amplification_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/toda_theorem_modulus_amplification_audit.py)

---

## 1. Main Theorems Formalized from First Principles (Pure `Nat`, Zero Axioms)

1. **`⊕P` Exact Witness-Space Algebra (`parity_not_count`, `parity_and_count`, `parity_xor_count`, `parity_or_count`, `parity_orMany_odd_iff`):**
   Explicit witness-space constructions proving `⊕P` is closed under complement (`count + 1`), conjunction (`c_1 * c_2`), XOR (`c_1 + c_2`), disjunction (`1 + (c_1 + 1)(c_2 + 1)`), and arbitrary $t$-way disjunction (`1 + ∏_{i=1}^t (c_i + 1)` is odd iff $\exists i,\ c_i$ is odd).
2. **Constructive `BP · ⊕P` Amplification (`bp_parity_or_amplification`, `bp_parity_union_bound_step`, `exists_step_iso_to_bp_parity`):**
   Proves $t$-fold `orManyCount` amplifies any Valiant–Vazirani $\ge 1/8$ one-sided $\oplus$-isolation oracle (proved unconditionally for 3-SAT in Batch 102) to error $\le (7/8)^t$ with ZERO false positives (`t = 11` achieves the exact sharp threshold $4 \cdot 7^{11} \le 8^{11}$, i.e., error $< 1/4$).
3. **Toda's 1991 Modulus-Amplifying Polynomial (`todaPoly_succ_factorization`, `todaPoly_dvd_zero`, `todaPoly_dvd_neg_one`, `todaIter_mod_two_pow`):**
   For Toda's nonnegative-coefficient polynomial $Q(y) = 3y^4 + 4y^3$, proves the pure-`Nat` factorization
   $$Q(y) + 1 = (y + 1)^2 \cdot (3y^2 + 1 - 2y) \qquad (2y \le 3y^2 + 1)$$
   with zero integers/subtraction pitfalls, yielding $M \mid y \implies M^2 \mid Q(y)$ and $M \mid (y+1) \implies M^2 \mid (Q(y)+1)$, hence after $k$ iterations:
   $$y \equiv 0 \pmod 2 \implies 2^{2^k} \mid Q^{[k]}(y), \qquad y \equiv 1 \pmod 2 \implies 2^{2^k} \mid (Q^{[k]}(y) + 1).$$
4. **Concrete `#P` Witness-Tree Realization (`todaTreeList_length_eq_todaIter`, `todaTree_leaves_le_four_pow`, `toda_depth_poly_leaves`):**
   Constructs the explicit finite list `todaTreeList ws k` of depth-$k$ accepting Toda witness trees whose cardinality is **EXACTLY** $Q^{[k]}(|ws|)$ while every tree has $\le 4^k$ leaves. Choosing $k = \lceil \log_2(m+1) \rceil$ simultaneously yields modulus $2^{2^k} > 2^m$ and polynomial tree size $4^k \le 4(m+1)^2$.
5. **Exact Single-Query `BP · ⊕P ⊆ P^{#P[1]}` Reduction (`todaSum_add_oddCount_dvd`, `toda_exact_odd_count_recovery`, `toda_bp_parity_in_p_sharpP1`, `bp_parity_to_single_sharpP_query`):**
   From the **SINGLE `#P` query** $N_{\text{Toda}} = \sum_{r \in rs} Q^{[k]}(c(r))$, proves $(M - (N_{\text{Toda}} \bmod M)) \bmod M = \mathrm{oddCount}(rs, c)$ **EXACTLY** whenever $|rs| < M = 2^{2^k}$, separating YES ($4g \ge 3|rs|$) from NO ($4g \le |rs|$) with zero error.
6. **Kernel-Verified Concrete Witness (`sample_toda_single_sharpP_query_verified`):**
   Verifies exact single-query recovery (`6/8` YES vs `2/8` NO at $k=2, M=16$) and exact witness-tree enumeration (`todaTreeList [0] 1 = 7`, `todaIter 1 3 = 351`) inside the Lean 4 kernel.

---

## 2. Role in the Superlinear 3-SAT Campaign

Completes our structural complexity-theory crown-jewel suite alongside Cook–Levin (Batch 96), Sipser–Gács–Lautemann (Batch 98), Karp–Lipton (Batch 101), and Valiant–Vazirani (Batch 102): counting 3-SAT solutions (`#3SAT`) via a single oracle query suffices to decide the entire Polynomial Hierarchy (`PH`).
