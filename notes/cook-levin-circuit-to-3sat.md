# Batch 96 — Cook–Levin Theorem: Linear Tseitin `Circuit-SAT ≤_p 3-SAT` & Quadratic 1-Tape NTM Tableau Compilation to `3-SAT`

**Track:** Moonshot #1 (Complexity-Theoretic Foundations & `3-SAT` Completeness)  
**Lean 4 Proof:** [CookLevinCircuitTo3Sat.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/CookLevinCircuitTo3Sat.lean) (`1,980+` lines, pure Lean 4.19.0 core, **0 `sorry`, 0 `admit`, 0 `axiom`, 0 warnings**)  
**Executable Audit:** [cook_levin_circuit_to_3sat_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/cook_levin_circuit_to_3sat_audit.py)  

---

## 1. Main Theorems Proved in Pure Lean 4

1. **Linear-Size Tseitin Transformation (`tseitin3Sat_is3CNF`, `tseitin3Sat_clause_bound`, `tseitin3Sat_equisatisfiable`):**
   Every well-formed Boolean DAG circuit `(n, gates, outWire)` over `{const, not, and, or, xor}` compiles to a `3-CNF` formula `tseitin3Sat n gates outWire` of size $\le 4|C| + 1$ clauses (width $\le 3$) with exact bidirectional equisatisfiability:
   $$(\exists x,\ \mathrm{evalCirc}(C, x) = \mathrm{true}) \iff (\exists \alpha,\ \mathrm{evalCNF}(\alpha, \mathrm{tseitin3Sat}(C)) = \mathrm{true}).$$

2. **Shared-Wire Linear `exactlyOne` Gadget (`addExactlyOne_props`, `countTrue_range_eq_one_iff`):**
   Using DAG wire sharing (`seenW`, `dupW`), checking exact one-hotness over $m$ wires takes **exactly $3m + 4$ gates** (strictly linear in $m$, avoiding any $O(m^2)$ pairwise blowup — crucial to keep the head-position row constraint strictly $O(T^2)$ overall).

3. **Quadratic-Size Cook–Levin 1-Tape NTM to `3-SAT` Compilation (`cookLevin3Sat_is3CNF`, `cookLevin3Sat_quadratic_size`, `cook_levin_ntm_to_3sat`):**
   For every 1-tape nondeterministic Turing machine $M = (Q, A, \mathrm{trans})$, input $x$ (`∀ a ∈ x, a < A`), and step budget $T$:
   - `cookLevin3Sat M x T` is a valid `3-CNF` (`Is3CNF`, every clause has width $\le 3$).
   - Its clause count is strictly quadratic in $T + 1$:
     $$|\mathrm{cookLevin3Sat}(M, x, T)| \le 4\bigl((T + 1)^2 \cdot (3A + 3Q + \mathrm{localStepGateBound}(M) + 20) + 10\bigr) + 1 = O_{Q,A}(T^2).$$
   - Exact equisatisfiability (with constructive witness extraction in both directions via `runToInp` and `findUnique`):
     $$\mathrm{NTMAcceptsIn}(M, x, T) \iff \exists \alpha : \mathbb{N} \to \mathrm{Bool},\ \mathrm{evalCNF}(\alpha, \mathrm{cookLevin3Sat}(M, x, T)) = \mathrm{true}.$$

4. **Kernel-Verified Concrete NTM Witnesses (`sampleNTM_accepts_3sat_sat`, `sampleNTM_rejects_3sat_unsat`):**
   Verified end-to-end on the 2-state, 2-symbol machine `scanOneNTM` for both accepting (`x = [0, 1]`, `T = 2` -> `3-SAT` is SAT) and rejecting (`x = [0, 0]`, `T = 2` -> `3-SAT` is UNSAT) instances.

---

## 2. Role in the Superlinear `3-SAT` Moonshot Campaign

- **Bridges all three tracks:** Our Moonshot #1 space/time hierarchy & 1-tape TM lower bounds, Moonshot #2 `Circuit-SAT` / Williams algorithmic method, and Moonshot #3 `3-SAT` proof-complexity lower bounds all connect through `Circuit-SAT ≤_p 3-SAT` (linear-size) and `NTIME(T) ≤_p 3-SAT` (quadratic-size; $O(T \log T)$ via Pippenger–Fischer oblivious 2-tape simulation).
- **Honest complexity reminder:** This establishes `NP`-completeness of `3-SAT` via $O(T^2)$ 1-tape tableau compilation; obtaining a superlinear deterministic abstract-RAM lower bound directly for `3-SAT` remains an open frontier problem.
