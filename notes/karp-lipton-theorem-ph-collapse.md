# Batch 101 — Constructive Karp–Lipton Theorem (`NP ⊆ P/poly ⇒ Σ_2^p = Π_2^p = PH`) via `3-SAT` Decision-to-Search Self-Reducibility

**Track:** Moonshot #1 (Non-Uniform Circuit Complexity & Polynomial Hierarchy Foundations)  
**Lean 4 Proof:** [KarpLiptonTheoremPhCollapse.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/KarpLiptonTheoremPhCollapse.lean) (`1,132` lines, pure Lean 4.19.0 core, **0 `sorry`, 0 `admit`, 0 `axiom`, 0 warnings**)  
**Executable Audit:** [karp_lipton_theorem_ph_collapse_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/karp_lipton_theorem_ph_collapse_audit.py)  

---

## 1. Main Theorems Proved in Pure Lean 4

1. **Exact `3-CNF` Partial-Assignment Restriction (`evalCNF_substCNF`, `substCNF_is3CNF`, `substCNF_length_le`, `evalCNF_substPrefix`):**
   Substituting `v := b` into any `3-CNF` `F` produces a `3-CNF` with `(substCNF v b F).length ≤ F.length`, no fresh variables, and exact semantics `evalCNF α (substCNF v b F) = evalCNF (setVar α v b) F`.

2. **Theorem 1 — Constructive `3-SAT` Decision-to-Search Self-Reducibility (`satSearchFrom_complete`, `satSearch_never_fools`, `satSearchFrom_iff`):**
   - `satSearchFrom D start k F` makes exactly `k` adaptive queries to `D` (each on a `3-CNF` of size `≤ F.length`) and outputs a length-`k` bitstring.
   - If `D` correctly decides `3-SAT` up to `(start + k, F.length)`, `satSearchFrom` finds a valid witness whenever one exists.
   - **Self-Verifying Soundness (`satSearch_never_fools`):** For **EVERY** (even malicious/cheating) decider `D'`, passing `evalCNF` on the output of `satSearchFrom D'` unconditionally proves `∃ y ∈ {0, 1}^k`!

3. **Theorem 2 — Karp–Lipton Collapse `Π_2 = Σ_2` (`karp_lipton_sigma2_implies_pi2`, `karp_lipton_pi2_equiv_sigma2`):**
   Formalizes concrete Boolean DAG circuits (`BoolCircuit`) and a fixed-width polynomial `O(m · n)` bitstring codec (`encode3CNF`) for `(n, m)`-bounded `3-CNF`s. Under `HasPolyCircuitFor3SAT (n + k) F.length S` (`NP ⊆ P/poly`), every `Π_2` `3-SAT` sentence `∀ x ∈ {0, 1}^n, ∃ y ∈ {0, 1}^k, evalCNF (x ++ y) F = true` is **constructively equivalent** to the `Σ_2` sentence `∃ C : BoolCircuit, C.length ≤ S ∧ ∀ x, evalCNF (x ++ satSearch C x) F = true`.

4. **Theorem 3 — Full Polynomial Hierarchy Collapse (`exists_merge_sigma2`, `forall_merge_pi2`, `ph_collapse_to_sigma2_and_pi2`, `pi2_in_sigma2_implies_sigma2_in_pi2`):**
   Proves constructive quantifier-block merging, constructive Boolean-base negation (`Π_2 ⊆ Σ_2 ⇒ Σ_2 ⊆ Π_2`, zero Classical axioms!), and full inductive collapse: for **EVERY level `d ≥ 2`**, `Σ_d = Π_d = Σ_2 = Π_2 = PH`.

5. **Theorem 4 — Kernel-Verified Concrete Witness (`sample_karp_lipton_verified`):**
   Kernel-verified on the 6-clause `3-CNF` `y_0 = ¬x_0 ∧ y_1 = x_0 ⊕ x_1` (good decider passes all 4 inputs; cheating `const-true` circuit fails; NO circuit passes on UNSAT `y_0 ∧ ¬y_0`).

---

## 2. Scientific Role & Honest Scope

- Connects directly to Batch 96 (Cook–Levin `NTIME(T) ≤_p 3-SAT`), Batch 98 (Sipser–Gács–Lautemann `BPP ⊆ Σ_2^p ∩ Π_2^p`), and Batch 74/76 (Williams's `NEXP ⊈ P/poly` algorithmic lower-bound bridge).
- **Honest scope:** Establishes the unconditional conditional-collapse implication `NP ⊆ P/poly ⇒ PH = Σ_2^p = Π_2^p`; unconditional non-uniform circuit lower bounds for `NP` or superlinear deterministic abstract-RAM lower bounds for 3-SAT remain open.
