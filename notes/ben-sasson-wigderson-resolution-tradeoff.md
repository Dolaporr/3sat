# Batch 87 — First-Principles Pure-`Nat` Ben-Sasson–Wigderson (2001) Resolution Size-Width Tradeoff for `k`-CNF / 3-SAT

## Summary

In [BenSassonWigdersonResolutionTradeoff.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/BenSassonWigdersonResolutionTradeoff.lean) (pure Lean 4.19.0 core, **zero Mathlib, zero Classical axioms, zero real numbers, zero logarithms, zero `sorry`, zero `admit`, zero warnings**), we formalize **Ben-Sasson & Wigderson's (JACM 2001) Resolution Size-Width Tradeoffs** for **both Tree-Like AND General DAG Resolution** directly on raw `k`-CNF / 3-SAT proof semantics!

## Core Formalized Results

1. **Concrete `k`-CNF & Resolution Semantics (`ValidDagProof`, `dagProof_sound`):**
   - Formalized raw clauses, CNFs, Resolution + subsumption steps (`IsResStep`), chronological DAG proofs (`ValidDagProof`), and exact soundness (`dagProof_sound`: any refutation deriving `[]` proves $\forall x,\; \mathrm{evalCNF}(x, F) = \mathrm{false}$).
2. **Exact Constructive BSW Proof Surgery:**
   - `restrictProof_valid`: restricting any DAG proof $\pi$ of $F$ by literal $\ell$ yields a valid DAG proof $\pi|_\ell$ of $F|_\ell$ in which **every clause containing $\ell$ vanishes** and no clause increases in width.
   - `liftProof_valid`: any width-$\le w$ refutation of $F|_\ell$ lifts to a width-$\le w + 1$ derivation of the unit clause $[\neg\ell]$ from $F$.
   - `combine_refutations`: chaining a width-$\le w - 1$ refutation of $F|_\ell$ with a width-$\le w$ refutation of $F|_{\neg\ell}$ yields a width-$\le w$ refutation of $F$ (whenever $w_0 \le w$).
3. **Theorem A — Tree-Like Resolution Size-Width Tradeoff (`bsw_treelike_size_width`, `bsw_treelike_exp_lower_bound`):**
   - For every $w_0$-CNF $F$ and every tree-like Resolution refutation $T$ of $F$:
     $$\mathrm{treeSize}(T) \le 2^b \implies \mathrm{HasWidthRefutation}(F, w_0 + b).$$
   - Equivalently, if $F$ requires Resolution width $> w_0 + d$, every tree-like Resolution refutation has size **`treeSize T > 2 ^ d`**.
4. **Theorem B — General DAG Resolution Size-Width Tradeoff (`bsw_dag_size_width_tradeoff`, `bsw_3sat_linear_width_exp_size`):**
   - Via pure-`Nat` literal-frequency pigeonhole (`exists_popular_lit`: $2N \cdot \mathrm{countLit}(\pi_{\text{wide}}, \ell) \ge (d + 1) S$) and double induction on active variables and steps (`bsw_dag_narrow_recursion`):
     If a $w_0$-CNF $F$ on $N \ge 1$ variables requires Resolution width $> \max(w_0, d) + a$ ($1 \le d \le 2N$), then **every general DAG Resolution refutation $\pi$ of $F$** satisfies:
     $$|\pi| \cdot (2N - d)^a \ge (2N)^a.$$
   - **3-SAT Exponential Corollary (`bsw_3sat_linear_width_exp_size`):** For any 3-SAT formula ($w_0 = 3$) on $N \ge 16$ variables requiring Resolution width $> N / 2$, every general DAG Resolution refutation satisfies:
     $$|\pi| \cdot 14^{\lfloor N/4 \rfloor} \ge 15^{\lfloor N/4 \rfloor} = 2^{\Omega(N)}.$$

## Executable Audit & Honest Scope

- Executed [ben_sasson_wigderson_resolution_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/ben_sasson_wigderson_resolution_audit.py): verified concrete UNSAT `Cube(3)`, `PHP^4_3` (3-CNF on 12 vars), and `PHP^3_2` refutations, ran live BSW proof surgery (`restrict`/`lift`/`combine`) and constructive DAG width compression, and checked the 3-SAT exponential size growth table up to `N = 512`.
- **Model scope & barrier honesty:** Ben-Sasson–Wigderson yields unconditional exponential $2^{\Omega(N)}$ lower bounds for **CDCL / Resolution refutations of UNSAT 3-SAT** (whenever width is $\Omega(N)$, as for random 3-SAT and Tseitin formulas on expanders). Resolution is a specific propositional proof system (not general deterministic RAMs or Frege systems), so this does not resolve deterministic abstract-RAM time lower bounds for 3-SAT or $\mathrm{NP} \ne \mathrm{co\text{-}NP}$.
