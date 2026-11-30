# Batch 138 — Route A Frontier: Cross-Characteristic `[AB = C over F_3]` vs `F_2` Exponential Rank & Degree Separation + Constructive All-`2^m` Beneš Rearrangeability

**Date:** 30 November 2026 (Wave 21, Moonshot #3 — Route A)  
**Lean proof:** [`lean/RouteACrossCharF3VsF2AndBenesCeiling.lean`](../lean/RouteACrossCharF3VsF2AndBenesCeiling.lean) (pure Lean 4.19.0 core, zero imports / `sorry` / `admit` / `axiom` / warnings)  
**Executable audit:** [`audits/route_a_cross_char_f3_vs_f2_benes_audit.py`](../audits/route_a_cross_char_f3_vs_f2_benes_audit.py)

---

## 1. Strategic Role in Route A

In [`notes/what-any-proof-of-superlinear-sat-time-must-get-past.md`](what-any-proof-of-superlinear-sat-time-must-get-past.md) §5.1 and [`notes/the-list-distinctness-technique-cannot-certify-more-than-n-log-n.md`](the-list-distinctness-technique-cannot-certify-more-than-n-log-n.md), the surviving Route A candidate is **cross-characteristic matrix-product checking**: $G_d = [AB = C \text{ over } \mathbb{F}_3]$ evaluated by exact tensor networks / algebraic devices over $\mathbb{F}_2$.

**Batch 138** delivers **four kernel-verified Route A theorems** in pure Lean 4.19.0 core:

1. **Exact Characteristic-3 Cell Identity & Quadratic $\mathbb{F}_3$-Rank (`O(d²)`):** replaces the Mathlib-gated `cell_indicator` in `upstream-checks/MatchingCharacteristicProduct.lean` with a zero-dependency proof of $[x = y \pmod 3] \equiv 1 + 2(x - y)^2 \pmod 3$, and proves an explicit rank-$(1 + d(d+1)/2)$ decomposition over $\mathbb{F}_3$ for the single-cell inner-product matrix $M_d(a, b) := [\langle a, b\rangle \equiv 0 \pmod 3]$;
2. **UNCONDITIONAL Cross-Characteristic $\mathbb{F}_3$ vs $\mathbb{F}_2$ Exponential Rank & Degree Separation:** proves an **exact explicit congruence $M_d = L \cdot D \cdot L^\top$ over $\mathbb{F}_2$** where $L_{a, S} = [S \subseteq a]$ satisfies $L^2 = I$ over $\mathbb{F}_2$ and $D_{S, S} = [S = \emptyset \lor 3 \nmid |S|]$, establishing **unconditionally for every $d$**:
   $$\mathrm{rank}_{\mathbb{F}_3}(M_d) \le 1 + \frac{d(d+1)}{2} = O(d^2), \qquad \text{yet} \qquad \mathrm{rank}_{\mathbb{F}_2}(M_d) = 1 + |\{S \subseteq [d] : 3 \nmid |S|\}| \ge \frac{2}{3}\cdot 2^d$$
   (exact `3 * r ≥ 2 * 2^d + 1`), AND proves that every multilinear $\mathbb{F}_2$-polynomial computing $\mathrm{MOD}_3$ on $d$ bits has degree $\ge d - 1$ (exact $d$ when $3 \nmid d$) vs degree $2$ over $\mathbb{F}_3$;
3. **Constructive All-$2^m$ Beneš Rearrangeability & Trivalent `3r(2m-1)` Ceiling (Closing Lemma 2 for ALL $r = 2^m$):** replaces the finite $r \in \{4, 8\}$ check & classical Beneš 1964 citation in [`the-list-distinctness-technique-cannot-certify-more-than-n-log-n.md`](the-list-distinctness-technique-cannot-certify-more-than-n-log-n.md) §2 with a complete constructive proof of two-involution 2-edge-coloring (`two_involutions_bicolorable`) and all-$m$ Beneš rearrangeability (`benes_rearrangeable_all_pow2`) on $3\cdot 2^m\cdot(2m-1)$ trivalent vertices;
4. **Exact Permutation Restriction (Lemma 1) & Route A RAM Threshold Theorem:** proves $(A P_\pi)_{ik} \bmod 3 = A_{i, \pi^{-1}(k)}$ (`f3_matrix_perm_restriction`) and the exact threshold implication (`routeA_network_lb_excludes_linear_ram`: $\mathrm{vol}_k(\mathrm{SAT}_N) = \omega(N \log^2 N) \Rightarrow \mathrm{SAT} \notin \mathrm{DTIME}_{\mathrm{RAM}}(O(N))$).

---

## 2. Kernel-Verified Theorems

All theorems live in namespace `RouteACrossCharF3VsF2AndBenesCeiling`:

- `f3_cell_indicator_exact` & `f3_innerProd_quad_rank_identity` — exact $\mathbb{F}_3$ indicator and rank-$\le (1 + d(d+1)/2)$ decomposition of $M_d$.
- `subsetMat_invol_f2` — exact $\mathbb{F}_2$ Zeta/Möbius involution $L^2 = I$.
- `xorSubRes_exact` & `f3InnerProd_eq_LDL_f2` — period-3 Pascal–Möbius identity and exact congruence $M_d = L \cdot D \cdot L^\top$ over $\mathbb{F}_2$.
- `mod3_f2_poly_unique_coeff` & `mod3_f2_poly_degree_lb` — unique $\mathbb{F}_2$ Möbius spectrum and degree $\ge d - 1$ lower bound for $\mathrm{MOD}_3$.
- `f2_id_factor_rank_le` — pure-$\mathbb{F}_2$ injection rank lower bound ($A\cdot B = I_K \Rightarrow K \le r$ via $\{0,1\}^K \hookrightarrow \{0,1\}^r$).
- `countPopRes_balance` & `activeDiagList_length_ge` — exact 3-residue popcount balance ($|c_i - c_j| \le 1$) and $3\cdot |\{S : D_S = 1\}| \ge 2\cdot 2^d + 1$.
- `f3InnerProd_f2_rank_exponential_lb` — **Main Theorem 1**: every $\mathbb{F}_2$-rank-$r$ factorization of $M_d$ satisfies $3r \ge 2\cdot 2^d + 1$ (exponential $\Omega(2^d)$ vs quadratic $O(d^2)$ over $\mathbb{F}_3$).
- `switchGadget_id`, `switchGadget_swap`, `benesSwitches_exact`, `benes_trivalent_vertices_exact` — exact 3-stage trivalent switch gadget and $3\cdot 2^m(2m-1)$ vertex count.
- `two_involutions_bicolorable` & `benes_rearrangeable_all_pow2` — **Main Theorem 2**: constructive all-$2^m$ Beneš rearrangeability.
- `f3_matrix_perm_restriction` & `routeA_network_lb_excludes_linear_ram` — Lemma 1 and Route A threshold theorem.
- `sample_routeA_cross_char_and_benes_verified` — kernel-verified concrete witnesses (`decide`).

---

## 3. Honest Scope Note

The exponential cross-characteristic separation proved here holds for **single-cut matrix rank / flattening rank** (separating all $d$ coordinates of $a$ from all $d$ coordinates of $b$) and **$\mathbb{F}_2$ polynomial degree** of a single inner-product cell of $G_d = [AB = C \text{ over } \mathbb{F}_3]$. Lifting this characteristic-sensitive algebraic obstruction from rank/degree to **arbitrary trivalent $\mathbb{F}_2$-tensor-network volume $\omega(d^2 \log^2 d)$** remains the core open problem of Route A (the tensor-network analogue of Razborov–Smolensky).
