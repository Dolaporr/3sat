# Unconditional Exponential Separation Between Tree-Like (`DPLL`) and General DAG (`CDCL`) Resolution via `GT_n`

**Wave 18 — Batch 124 (Moonshot #3: Proof-Complexity Separation of `DPLL` vs `CDCL`, `84,102` cumulative pure Lean 4 lines!).**

Formalized 100% constructively in pure Lean 4.19.0 core (ZERO imports, ZERO Mathlib, ZERO Classical axioms, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO warnings) in [TreeVsDagResolutionExponentialSeparation.lean](../lean/TreeVsDagResolutionExponentialSeparation.lean) (`1,277` lines) and verified by [tree_vs_dag_resolution_separation_audit.py](../audits/tree_vs_dag_resolution_separation_audit.py).

## 1. Main Machine-Verified Results

1. **Constructive Pudlák–Impagliazzo (2000) Prover–Delayer Engine (`prover_delayer_leaves_ge_two_pow`):**
   - For any stateful Delayer maintaining an invariant `Inv` with potential `pot` (`pot = 0` at every falsified axiom leaf, `force` preserves `pot`, `defer` drops `pot` by at most `1`), **every** valid Tree-Like Resolution (`DPLL`) refutation `T` satisfies `2 ^ (pot σ0) ≤ T.leaves`.
2. **Exponential Tree-Like (`DPLL`) Lower Bound for `GT_n` (`gt_tree_resolution_exp_lb`):**
   - Constructs the **Antichain-Below-Chain Delayer `(A, L)`** (`A` = bottom antichain initially `List.range n`, `L` = top linear order initially `[]`) for the Ordering Principle `gtCNF n`:
     - Proves `gt_delayer_leaf_od`: no asymmetry or transitivity clause is ever falsified, and any falsified no-minimum clause forces `|A| ≤ 1` (`gtPot σ = 0`).
     - Proves `gt_delayer_step_od`: queries between `A` and `L` or within `L` are forced (`0` points); queries within `A` defer (`+1` point, moving one endpoint to the head of `L`).
   - **Theorem:** For every $n \ge 1$, **every** valid Tree-Like Resolution (`DPLL`) refutation $T$ of `gtCNF n` has **`T.leaves ≥ 2 ^ (n - 1)`**.
3. **Polynomial $O(n^3)$ General DAG (`CDCL`) Upper Bound (`gt_dag_resolution_poly_ub`):**
   - Explicitly builds Stålmarck's (1996) DAG Resolution refutation `buildGtDagProof n` deriving $C(k, j) = \bigvee_{i < k,\, i \neq j} x_{i, j}$ for $k = n$ down to $k = 1$, ending at $C(1, 0) = []$.
   - **Theorem:** For every $n \ge 1$, `buildGtDagProof n` is a valid General DAG Resolution refutation (`ValidDagRefutation`, soundness proved in `validDagRefutation_unsat`) of length **`≤ 2n^3 + 3n^2 + n`**.
4. **Combined Exponential Separation (`gt_tree_vs_dag_exponential_separation`, `sample_gt_separation_verified`):**
   - Simultaneously certifies `O(n^3)` DAG refutation size and `≥ 2^{n-1}` Tree-Like leaf count on `gtCNF n` (`GT_3` DAG `16`, `GT_4` DAG `38`; at `n = 20`: DAG `≤ 17,220` vs Tree-Like `≥ 524,288`).

## 2. Verification

- Lean 4.19.0 proof: [TreeVsDagResolutionExponentialSeparation.lean](../lean/TreeVsDagResolutionExponentialSeparation.lean) (`1,277` lines, exit `0`, zero warnings).
- Pure-Python audit (all 3 checks passed): [tree_vs_dag_resolution_separation_audit.py](../audits/tree_vs_dag_resolution_separation_audit.py).
