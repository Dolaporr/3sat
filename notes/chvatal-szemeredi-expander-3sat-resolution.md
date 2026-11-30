# Batch 103 — Chvátal–Szemerédi (1988) / Ben-Sasson–Wigderson (2001) Unconditional `2^{Ω(n)}` General DAG Resolution Lower Bound for Sparse Boundary-Expanding `3-SAT`

**Track:** Moonshot #3 (3-SAT Proof Complexity — **3rd Independent Unconditional `2^{Ω(n)}` 3-SAT General DAG Resolution Lower Bound!**)  
**Lean 4 Proof:** [ChvatalSzemerediExpander3SatResolution.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/ChvatalSzemerediExpander3SatResolution.lean) (`2,398` lines, pure Lean 4.19.0 core, **0 `sorry`, 0 `admit`, 0 `axiom`, 0 warnings**)  
**Executable Audit:** [chvatal_szemeredi_expander_3sat_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/chvatal_szemeredi_expander_3sat_audit.py)  

---

## 1. Main Theorems Proved in Pure Lean 4

1. **Constructive Hypergraph Peeling Lemma (`peeling_satisfiable_of_boundary`):**
   If every nonempty nodup clause subset $T \subseteq \{0, \dots, |F| - 1\}$ of size $1 \le |T| \le s$ has at least one unique-occurrence boundary variable $v \in \partial_F(T)$ (`varDegIn F T v = 1`), then **EVERY subformula $S$ of size $\le s$ is constructively satisfiable** (by strong induction on $|S|$, peeling off the unique clause containing $v$ and setting $v$ to satisfy it — no Hall's Marriage Theorem required!).

2. **Decidable BSW Complexity, Discrete IVT & Boundary-Variable Forcing (`decHasComplex_eq_true_iff`, `validDagFrom_medium_clause`, `exists_min_implying_subset`, `boundary_var_must_appear_in_clause`):**
   Every General DAG Resolution refutation of an `(s, W)`-boundary-expanding `3-CNF` contains a medium-complexity clause $C^*$ with a minimum-size implying subset $S^*$ ($s/2 < |S^*| \le s$). Flipping any boundary variable $v \in \partial_F(S^*)$ forces $v$ to appear in $C^*$.

3. **Theorem 1 — Chvátal–Szemerédi / BSW Width Lower Bound (`chvatal_szemeredi_bsw_width_lower_bound`, `chvatal_szemeredi_bsw_width_lower_bound_W`):**
   Every General DAG Resolution refutation $\pi$ (with or without weakening) of any `(s, W)`-boundary-expanding `3-CNF` ($s \ge 2$) contains a clause of width **$\ge W$**.

4. **Self-Contained Pure-`Nat` BSW General DAG Size-Width Tradeoff (`bsw_dag_double_recursion`, `bsw_dag_size_width_tradeoff`):**
   Double induction on `(a, |activeVars|)` via `restrictProof_valid`, `liftProof_valid_from_axioms`, `combine_refutations_width`, and popular-literal pigeonhole (`exists_popular_lit_of`), proving $\pi.\mathrm{length} \cdot (2n - \max(w_0, d))^a \ge (2n)^a$.

5. **Theorem 2 — Unconditional `2^{Ω(n)}` General DAG Resolution Lower Bound for Sparse Boundary-Expanding `3-SAT` (`chvatal_szemeredi_bsw_3sat_exp_dag_resolution`):**
   For every UNSAT `3-CNF` $F$ on $n \ge 1$ variables satisfying `BoundaryExpander3SAT F n s W` with $s \ge 2$, $W \ge 12$, and linear boundary expansion $n \le q \cdot W$ ($q \ge 1$), EVERY General DAG Resolution refutation $\pi$ of $F$ satisfies:
   $$\pi.\mathrm{length} \cdot (8q - 1)^{W / 3} \ge (8q)^{W / 3} \qquad \left(= 2^{\Omega(n)}\right).$$

6. **Theorem 3 — Kernel-Verified Concrete Witness (`sample_expander_3sat_witness`):**
   Explicit 11-clause distinct-triple UNSAT `3-CNF` on $n = 6$ variables verified directly in Lean's kernel to satisfy `BoundaryExpander3SAT` with $s = 2, W = 2$, forcing width $\ge 2$ in every DAG refutation (audited with a live 34-step General DAG Resolution refutation having 0 boundary-forcing violations and $\mu(\square) = 11 > 2$).

---

## 2. Scientific Role & Honest Scope

- Completes a **trilogy of three independent, self-contained pure-Lean 4 unconditional `2^{Ω(n)}` General DAG Resolution lower bounds for `3-SAT`**:
  1. Batch 90: Urquhart / BSW Tseitin on 3-regular expanders.
  2. Batch 97: Haken / BSW sparse 3-left-regular bipartite expander Pigeonhole `G-PHP` (+ linear width for `PHP^{n+1}_n`).
  3. Batch 103: General Chvátal–Szemerédi / BSW sparse boundary-expanding `3-SAT` (the deterministic backbone of random `3-SAT` lower bounds!).
- **Honest scope:** Establishes an unconditional exponential lower bound for General DAG Resolution refutations of boundary-expanding 3-SAT formulas; superlinear deterministic abstract-RAM lower bounds for unrestricted 3-SAT remain open.
