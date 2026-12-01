# The Price Inequality (P) and Its Table-Reading Dual (D) Cannot Certify More Than $O(N \log N)$ (Batch 171)

Zero-import pure Lean 4.19.0 core formalization of
[the-price-inequality-and-its-table-reading-dual-cannot-certify-more-than-n-log-n.md](the-price-inequality-and-its-table-reading-dual-cannot-certify-more-than-n-log-n.md):

- **Proof:** [PriceInequalityAndTableReadingDualCeiling.lean](../lean/PriceInequalityAndTableReadingDualCeiling.lean) (`1,020` lines, 0 imports, 0 forbidden tokens, 0 warnings)
- **Audit:** [price_and_dual_ceiling_audit.py](../audits/price_and_dual_ceiling_audit.py) (`ALL 4 CHECKS PASSED`)

## Kernel-Verified Results

1. **Lemma A — Every `2 × 2 × 2` Trivalent Table Over a Finite Field Is Dominated by GHZ `Δ(2)` (§1):**
   - **Rank `≤ 2` (`rank2_is_ghz_restriction`):** Direct algebraic restriction `(A ⊗ B ⊗ C) · Δ(2)` over `ℤ` (valid over every field).
   - **`W` tensor (`w_degeneration_exact`, `bernoulli_nat`, `asymptotic_poly_domination_nat`):** Exact polynomial degeneration `(A ⊗ B ⊗ C) · Δ(2) = ε W + O(ε²)` over `ℤ[ε]` + pure-`Nat` asymptotic `n`-th-root domination (`∀ n, X^n ≤ (n + 2)(n + 1) Y^n ⇒ X ≤ Y`), proving `φ(W) ≤ φ(Δ(2))`.
   - **Quadratic extension `M_K` (`frobenius_iso_f4_exact`, `quad_ext_spectral_eq_ghz`):** Exact Frobenius algebra isomorphism `ψ : 𝔽_4 ⊗_{𝔽_2} 𝔽_4 ≅ 𝔽_4 × 𝔽_4` certifying `M_{𝔽_4} ⊗ M_{𝔽_4} ≅ M_{𝔽_4} ⊗ Δ(2)` and hence `φ(M_K) = φ(Δ(2))`.
   - **Exhaustive `𝔽_2` Kernel Classification (`f2_all_256_tensors_classified`, `f2_every_tensor_covered`):** Direct Lean kernel partition of ALL `256 / 256` `2 × 2 × 2` tensors over `𝔽_2` into `rank 0` (`1`), `rank 1` (`27`), `rank 2` (`162`), `orbit(W)` (`54`), and `orbit(M_{𝔽_4})` (`12`), pairwise disjoint with `0` unclassified!

2. **Corollary B — Single-Vertex Dual `(D)` Reads Nothing Beyond Topology (§2):**
   - `dual_all_ghz_maximizes_rhs` & `dual_certificate_reduces_to_topology`: All-GHZ maximizes the RHS of `(D)` at every placement, so any dual certificate excluding a topology for all tables must exclude `(G, all-GHZ)`.

3. **Theorem C — One `K_{2,2}`-Switch Beneš Graph `G_r` Caps `(P)`, `(D)`, and Gadgets `(c)` at $O(N \log N)$ (§3):**
   - `benesK22_counts_closed_form` & `benesK22_r8_benchmark`: Exact counts `vertices = r(4m - 1)`, `primal edges = r(6m - 3)`, `dual edges = r(6m - 2)` (`r = 8 ⇒ 20 switches, 88 vertices, 120 edges`).
   - `path_triangle_ineq`, `cyclic_shift_averaging_exists_hub`, `k22_switch_edge_disjoint_bound`, `theorem_C_primal`, `theorem_C_dual`, `theorem_C_gadgets`: Proves that cyclic-shift routing + double-sum averaging + transport + one-site vanishing force every `r`-leg target `f` over every field to pass `(P)` and `(D)` on `G_r`, and lets every `N`-leg box in a gadget network be replaced by `G_N`.

4. **Scope Limits (§4):**
   - `two_vertex_lemma_a_fails`: Explicit 2-vertex piece `wire(a, b) ⊗ wire(c, d)` with price `d(a,b) + d(c,d) = 2 > 1 = δ({a,b,c,d})`.
   - `three_elem_sumset_is_subspace` & `four_elem_non_subspace_exists`: Every 3-element `B ⊆ 𝔽_2^w` has `B ⊕ B` a subspace, so the smallest non-subspace fixed-`B` slice requires `|B| = 4` (`N = 16` at `w = 4`).
