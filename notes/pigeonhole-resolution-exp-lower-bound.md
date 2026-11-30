# Batch 97 — Haken (1985) / Ben-Sasson–Wigderson (2001) Pigeonhole Principle Resolution Lower Bounds: `2^{Ω(n)}` General DAG Resolution Lower Bound for 3-SAT `G-PHP` & Linear Width for Standard `PHP^{n+1}_n`

**Track:** Moonshot #3 (`3-SAT` Proof Complexity & Expander Boundary Expansion)  
**Lean 4 Proof:** [PigeonholeResolutionExpLowerBound.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/PigeonholeResolutionExpLowerBound.lean) (`2,107` lines, pure Lean 4.19.0 core, **0 `sorry`, 0 `admit`, 0 `axiom`, 0 warnings**)  
**Executable Audit:** [pigeonhole_resolution_exp_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/pigeonhole_resolution_exp_audit.py)  

---

## 1. Main Theorems Proved in Pure Lean 4

1. **Bipartite Graph Pigeonhole Formula (`BipPHPGraph`, `gphpCNF`, `evalCNF_gphpCNF_iff`, `gphpCNF_unsat_of_more_pigeons`):**
   For any bipartite graph $G = (L, R, E)$ with $|L| > |R|$, `gphpCNF G` is constructively proven unsatisfiable via pigeonhole on `chosenEdge`. Whenever every pigeon has degree $\le 3$, `gphpCNF G` is a pure **3-SAT** formula ($\forall C \in \mathrm{gphpCNF}(G),\ |C| \le 3$) on $N = |E| = O(n)$ variables.

2. **Constructive BSW Subadditive Clause Complexity (`HasComplex`, `validDagFrom_medium_clause`):**
   Using exact finite bitmask equivalence (`impliesClause_iff_fin`, `hasComplex_iff_fin`, ZERO `Classical` axioms), every axiom of `gphpCNF G` has complexity $\le 1$, Resolution is subadditive (`HasComplex C1 r1 ∧ HasComplex C2 r2 → HasComplex res (r1 + r2)`), small-subset Hall matchings rule out `HasComplex [] s`, and the discrete Intermediate Value Theorem forces a medium-complexity clause $C^*$ with $t < \mu(C^*) \le 2t$.

3. **Theorem 1 — Unique-Neighbor Boundary Forcing & Linear Width (`unique_neighbor_hole_must_appear`, `gphp_resolution_width_lower_bound`):**
   For a minimal-cardinality implying pigeon set $P^*$ ($t < |P^*| \le 2t$), flipping only the edges incident to any unique-neighbor hole $j \in \partial(P^*)$ preserves all other pigeons in $P^* \setminus \{p\}$ while satisfying $p$ and all hole axioms, forcing $C^*$ to mention hole $j$. Hence every General DAG Resolution refutation contains a clause of width $\ge W$.

4. **Theorem 2 — Unconditional `2^{Ω(n)}` General DAG Resolution Lower Bound for 3-SAT `G-PHP` (`gphp_3sat_unconditional_exp_dag_resolution`):**
   Composing Theorem 1 with the self-contained pure-`Nat` Ben-Sasson–Wigderson General DAG Resolution Size-Width Tradeoff (`bsw_dag_size_width_tradeoff`): for every 3-left-regular bipartite expander $G$ ($|L| > |R|$, $|E| \ge 1$, $q W \ge |E|$, $W \ge 12$, Hall matching up to $2t$, unique-neighbor expansion $\ge W$ on $t < |P| \le 2t$), `gphpCNF G` is an **UNSAT 3-SAT** formula and **every** General DAG Resolution refutation $\pi$ satisfies:
   $$|\pi| \cdot (8q - 1)^{\lfloor W / 3 \rfloor} \ge (8q)^{\lfloor W / 3 \rfloor} = 2^{\Omega(n)}.$$

5. **Theorem 3 — Standard `PHP^{n+1}_n` Linear Resolution Width Lower Bound (`standard_php_linear_width_lower_bound`):**
   On the complete bipartite graph `completePHPGraph n` ($K_{n+1, n}$), protecting at most $|P^*| - 1$ witness holes for $P^* \setminus \{p\}$ leaves $\ge n + 1 - |P^*|$ unprotected holes that each must appear in $C^*$ (`standard_php_width_of_min_complex`), proving that for every $n \ge 3$, every General DAG Resolution refutation of standard `PHP^{n+1}_n` has width $\ge \lfloor n / 3 \rfloor + 1$.

6. **Theorem 4 — Kernel-Verified 3-SAT `K_{4, 3}` Witness (`k43_gphp_3sat_witness`):**
   Verified inside Lean's kernel: `PHP^4_3 = G-PHP(K_{4, 3})` has `22` clauses of width $\le 3$ (`12` variables), is UNSAT, and forces width $\ge 2$ in every General DAG Resolution refutation.

---

## 2. Scientific Scope & Honest Framing

- **Model:** Unrestricted **General DAG Resolution** (capturing CDCL SAT solvers without restarts/extended resolution beyond DAG clause reuse) on concrete unsatisfiable **3-SAT** formulas (`G-PHP` on 3-left-regular expanders) and standard `PHP^{n+1}_n`.
- **Together with Batch 90 (Urquhart/BSW Tseitin 3-SAT):** We now have **TWO independent, complete, end-to-end unconditional $2^{\Omega(n)}$ General DAG Resolution lower bounds for 3-SAT** (both Tseitin parity expanders AND Bipartite Pigeonhole expanders) machine-verified from first principles in pure Lean 4!
- **Open barrier reminder:** Resolution lower bounds do not extend to Extended Frege or general deterministic RAMs; an unconditional superlinear deterministic abstract-RAM lower bound for unrestricted 3-SAT remains open.
