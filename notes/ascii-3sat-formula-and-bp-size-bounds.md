# Formula and Branching-Program Size Bounds for Ordinary Encoded 3-SAT (Batch 159)

## Scope and Role in the Moonshot Campaign

Batch 159 (`lean/Ascii3SatFormulaAndBranchingProgramBounds.lean`, `1,832` pure Lean 4.19.0 core lines, zero imports, zero Mathlib, zero `Classical`, zero warnings) provides the complete constructive, from-first-principles kernel verification of `notes/formula-and-branching-program-size-of-sat.md`, establishing the nonuniform formula, circuit-depth, and deterministic/nondeterministic/parity branching-program lower bounds on physical ASCII DIMACS 3-SAT bits (`Ω(N^3 / (log^2 N log log N))` De Morgan leaves, `Ω(N^2 / log N)` full-basis leaves, `Ω(N^2 / log^2 N)` deterministic BP nodes, and `Ω(N^{3/2} / log N)` nondeterministic/parity BP nodes).

## Machine-Verified Theorems (`lean/Ascii3SatFormulaAndBranchingProgramBounds.lean`)

1. **Section 1 — Constructive Nečiporuk Counting Bounds for ALL Three Nonuniform Models & Circuit Unfolding**
   - **Deterministic Branching Programs (`DetBP`):**
     - `detBP_eval_eq_of_same_summary`: Formalizes outside-assignment chain contraction (`followOutside`) and proves that two outside assignments yielding the identical `(entry, next)` summary on the `k` block-query nodes induce the **exact same Boolean subfunction** on block `B`.
     - `detBP_summary_count_bound`: Pure-`Nat` pigeonhole + mixed-radix encoding proving `numSub ≤ (k + 2)^(2*k + 1)` (`Ω(N^2 / log^2 N)` total size).
   - **Nondeterministic & Parity Branching Programs (`GraphBP`):**
     - `blockReachEval_congr`, `blockParityEval_congr`, `graphBP_summary_count_bound`: Exact `(k + 1) × (k + 1)` outside-transfer matrix congruence for BOTH reachability and mod-2 accepting-path parity, proving `numSub ≤ 2^((k + 1)^2)` (`Ω(N^{3/2} / log N)` total size).
   - **Full-Basis Binary Formulas (`FullFormula`) & Circuit Depth Unfolding (`FanIn2Circuit`):**
     - `eval_simplifyFormula_exact`, `simplify_tags_len_and_lt4`, `simplify_setRootTag_eq_of_same_childTags`, `fullFormula_eval_eq_of_same_tags`, `fullFormula_subfunction_cap`: Constructive outside-assignment simplification collapsing zero-block subtrees and unary chains into a fixed-shape skeleton parameterized by EXACTLY `2 * L - 1` 2-bit unary tags (`< 4`), proving `numSub ≤ 4^(2 * L - 1) ≤ 2^(4 * L)` (`Ω(N^2 / log N)` over ALL 16 binary gates!).
     - `circuit_unfold_eval_exact` & `circuit_unfold_leaf_bound`: Proves unfolding any fan-in-2 shared-gate DAG circuit of depth `D` produces a formula with `leaves ≤ 2^D` computing the identical function (forcing depth `3 log₂ N - 2 log₂ log₂ N - log₂ log₂ log₂ N - O(1)`).

2. **Section 2 — Dense-List Collision / Distinctness Subfunction Lower Bound**
   - `collision_iff_mem_of_distinct_others`, `distinct_iff_not_mem_of_distinct_others`, `distinct_subsets_give_distinct_subfns`: Holding one record free while fixing the other `R - 1` records to distinct values `D` makes collision ≡ membership in `D` and distinctness ≡ nonmembership in `D`, so distinct `(R - 1)`-subsets give distinct subfunctions for BOTH SAT and UNSAT without needing nondeterministic complementation.
   - `dense_list_binom_lb`: Pure-`Nat` proof of `R^(R - 1) ≤ C(R^2, R - 1)` for ALL `R ≥ 1` (via `chooseNat_mul_fact_eq_falling` and `fallingFact_ge_pow_mul_fact`), giving `log₂ s_i ≥ (R - 1) log₂ R = Ω(R log R) = Ω(L)` per block.

3. **Section 3 — Exact Size-Preserving Projection Pullbacks**
   - `detBP_pullback_exact`, `graphBP_pullback_enabled_exact`, `nondetBP_pullback_exact`, `parityBP_pullback_exact`, `fullFormula_pullback_exact`: Pulling back along arbitrary copied-bit and constant-bit physical projections (`BitProj`) preserves exact evaluation, enabled transition graphs, reachability, AND mod-2 accepting-path parity at the **exact same nonsink node count `S`** (and non-increasing formula leaves).

4. **Section 4 — Andreev 3-Stage Chunk-Mask SAT Projection & 7-Ternary False-Anchor Padding**
   - `andreev_row_parity_chunks_exact`: Exact `h`-bit chunk-parity XOR decomposition for row parities.
   - `prefixMatch_unique`, `selectMaskBit_exact`, `andreev_chunk_mux_exact`: Exact binary prefix-match leaf uniqueness, simultaneous bit selection across all `h`-bit masks, and high-bit multiplexer recovering `table z` identically.
   - `seven_ternaries_force_all_false`, `padded_unit_clause_iff`, `padded_binary_clause_iff`: Exact equivalence of the 7-ternary false-anchor gadget forcing `(a0, a1, a2) = (false, false, false)` and preserving satisfiability when padding unit/binary clauses into proper 3-literal clauses on distinct variables.

## Independent Verification

- Audit: `audits/ascii_3sat_formula_and_bp_audit.py` — **ALL 4 CHECKS PASSED**.

## Honest Scope Distinction

These unconditional superlinear (`N^{3/2}`, `N^2`, `N^3`) size lower bounds hold for nonuniform formulas, shared-gate circuit depth, and deterministic/nondeterministic/parity bit-query branching programs on ordinary physical ASCII DIMACS 3-SAT files. They do **not** establish a superlinear time lower bound on an unrestricted deterministic word RAM, because a RAM reuses work words dynamically and can execute an `O(N)` path inside a large branching program.
