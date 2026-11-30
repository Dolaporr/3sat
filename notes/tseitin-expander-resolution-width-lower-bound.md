# Batch 90: Tseitin Expander 3-SAT Unconditional Exponential General DAG Resolution Lower Bound

## Executive Summary

Batch 90 completes the **end-to-end unconditional $2^{\Omega(n)}$ General DAG Resolution size lower bound for 3-SAT** from first principles in 100% constructive pure Lean 4.19.0 core (ZERO Mathlib, ZERO `Classical` axioms, ZERO real numbers, ZERO logarithms, ZERO `sorry`, ZERO `admit`, ZERO warnings), composing **Urquhart (1987) / Ben-Sasson–Wigderson (2001)** Tseitin linear Resolution width lower bounds directly with Batch 87's **Ben-Sasson–Wigderson (JACM 2001)** General DAG Size-Width Tradeoff.

- **Lean formalization:** [TseitinExpanderResolutionWidthLowerBound.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/TseitinExpanderResolutionWidthLowerBound.lean)
- **Independent Python audit:** [tseitin_expander_resolution_width_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/tseitin_expander_resolution_width_audit.py)

## Main Machine-Checked Theorems

1. **Tseitin 3-CNF Encoding & Handshaking Mod 2 (`evalCNF_tseitinCNF_iff`, `tseitinCNF_unsat_of_odd_charge`, `handshaking_degree_bound`):**
   - Recursively constructs `parityClauses E target` and `tseitinCNF G σ`, proving every clause has width `deg(w)` (pure **3-SAT** for 3-regular graphs!) and `α` satisfies `tseitinCNF G σ` iff `∀ w < G.n, parityOf (G.inc w) α = σ w`.
   - Proves `sum_vertex_parities_even` via single-edge flips (`trunc k`), establishing unsatisfiability for every odd-charge vector `σ`, and exact double-counting `2 * G.m ≤ Δ * G.n` (`2 * G.m ≤ 3 * G.n` for 3-regular graphs).
2. **100% Constructive BSW Complexity & Boundary-Edge Forcing (`proper_subset_satisfiable`, `validDagFrom_medium_clause`, `boundary_edge_must_appear_in_clause`):**
   - Exact finite bitmask encodings (`toMask`, `bitAt`) make `ImpliesClause G σ S C` and `HasComplex G σ C k` computably decidable with **ZERO `Classical` axioms**.
   - Single-edge-flipping induction proves every proper vertex subset `|S| < n` of a connected graph is satisfiable, so the empty clause satisfies `¬ HasComplex G σ [] t` for all `t < n`.
   - Constructive Discrete Intermediate Value Theorem on `ValidDagProof` extracts a clause `C*` in every refutation with `HasComplex G σ C* (2 * t) ∧ ¬ HasComplex G σ C* t`.
   - For any minimal-cardinality implying set `S*` (`t < |S*| ≤ 2 * t`), every boundary edge `e ∈ ∂S*` MUST occur in `C*` (otherwise flipping ONLY edge `e` fixes the interior endpoint `w`, preserves `S* \ {w}`, and preserves `evalClause α C* = false`, contradiction).
3. **Theorem 1 (`tseitin_resolution_width_lower_bound`, `tseitin_no_narrow_refutation`):**
   - Every General DAG Resolution refutation `π` of `tseitinCNF G σ` over a connected graph with `boundaryCount G S ≥ W` on `t < |S| ≤ 2 * t` contains a clause of width `≥ W`, hence `¬ HasWidthRefutation (tseitinCNF G σ) (W - 1)`.
4. **Theorem 2 & 3 (`tseitin_expander_dag_resolution_lower_bound`, `tseitin_3sat_unconditional_exp_dag_resolution`):**
   - Composing Theorem 1 directly with `bsw_dag_size_width_tradeoff`: for every connected 3-regular `q`-expander (`q * W ≥ G.n`, `W ≥ 12`, odd charge `σ`), `tseitinCNF G σ` is an UNSAT **3-SAT** formula and EVERY General DAG Resolution refutation `π` satisfies the unconditional exponential size bound:
     $$\mathrm{size}(\pi) \cdot (12q - 1)^{\lfloor W/3 \rfloor} \ge (12q)^{\lfloor W/3 \rfloor} \quad \Longrightarrow \quad \mathrm{size}(\pi) \ge 2^{\Omega(n)}.$$
5. **Theorem 4 (`k4_tseitin_3sat_properties`, `k4_tseitin_3sat_width_ge_4`):**
   - Kernel-verified concrete 3-SAT witness on `K_4` (4 vertices, 6 edges, 16 clauses of width 3) proving every General DAG Resolution refutation MUST derive a clause of width `≥ 4`.

## Scientific Honesty & Boundary to Unrestricted Deterministic RAM 3-SAT

This result proves an **unconditional exponential (`2^{Ω(n)}`) lower bound for 3-SAT** in **General DAG Resolution** (which simulates all DPLL/CDCL SAT solvers without extended-resolution/symmetry-breaking/Gaussian-elimination rules). Tseitin formulas on expanders are solvable in polynomial time (`O(n^3)` / `O(n^ω)`) by Gaussian elimination over $\mathbb{F}_2$ on a deterministic RAM, so this landmark closes the Resolution proof-complexity front of Moonshot #3 without claiming an unconditional superlinear deterministic RAM lower bound for unrestricted 3-SAT.
