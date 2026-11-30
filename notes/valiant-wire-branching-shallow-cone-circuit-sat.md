# Moonshot #2: Valiant Wire-Branching Decomposition & Shallow-Cone `Circuit-SAT` Speedup

**Summary.** Bridges Batch 50 (Valiant's 1977 Depth-Reduction Lemma) with Batch 49 (Schöning/PPZ $K$-CSP speedups) and Moonshot #2 (`Circuit-SAT`), formalizing from first principles in pure Lean 4 the exact wire-cut-to-shallow-CSP reduction: cutting $m$ internal wires of a depth-$2^k$ fan-in-2 Boolean circuit decomposes `Circuit-SAT` soundly and completely into $2^m$ shallow-cone $K$-CSP instances ($K \le 2^{h'}$), strictly beating $2^n$ brute force whenever $2^m \cdot K^n < (K + 1)^n$.

## Main Machine-Checked Theorems (`lean/ValiantWireBranchingCircuitSat.lean`)

1. **Fan-In-2 Depth-to-Cone Bound (`fanin2_depth_cone_le_pow2`, `eval_eq_of_eq_on_coneVars`):**
   - Every depth-$h$ fan-in-2 subcircuit depends on at most $2^h$ input variables (`t.coneVars.length ≤ 2 ^ t.depth`).
2. **Wire-Cut Branching Soundness & Completeness (`wire_cut_consistent_iff_true_vals`, `wire_cut_branch_sound_and_complete`, `allBitVecs_length`):**
   - Under acyclicity of the $m$ cut wires, guessing a wire vector $v \in \{0, 1\}^m$ is consistent iff $v_j = \mathrm{evalWireVal}(C, x, j)$ for every $j < m$, yielding an exact disjoint decomposition into $2^m$ shallow-cone CSP instances.
3. **Exact Speedup Criterion & Concrete Witnesses (`valiant_csp_beats_2n_criterion`, `concrete_valiant_cut_speedup_depth2`, `concrete_valiant_cut_speedup_depth3`):**
   - $2^m \cdot (2K / (K+1))^n < 2^n \iff 2^m \cdot K^n < (K + 1)^n$.
   - Concrete exponential speedups: remaining depth $h' = 2$ ($K = 4, m \le n/4$) gives $512^{n/4} < 625^{n/4}$; remaining depth $h' = 3$ ($K = 8, m \le n/8$) gives $33554432^{n/8} < 43046721^{n/8}$.
4. **Valiant Depth-Reduction Budget Bridge (`valiant_budget_beats_threshold`):**
   - Links Batch 50's iterated cut budget $(k - r + 1) m \le r E$ directly to $\alpha m \le n$ whenever $\alpha r E \le (k - r + 1) n$.

## Artifacts
- Lean proof: `lean/ValiantWireBranchingCircuitSat.lean`
- Audit: `audits/valiant_wire_branching_circuit_sat_audit.py`
