# Batch 108 — Proof Complexity BEYOND Resolution: Grigoriev (1998) / BGIP (1999) Unconditional `Ω(n)` Polynomial Calculus Degree Lower Bound for `Tseitin(G, σ)` over `GF(3)`

**Track:** Moonshot #3 (Proof Complexity — Algebraic Proof Systems Beyond Resolution)  
**Lean 4 Proof:** [TseitinPolynomialCalculusDegreeBound.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/TseitinPolynomialCalculusDegreeBound.lean) (`1,204` lines, pure Lean 4.19.0 core, **0 `sorry`, 0 `admit`, 0 `axiom`, 0 warnings**)  
**Executable Audit:** [tseitin_polynomial_calculus_degree_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/tseitin_polynomial_calculus_degree_audit.py)

---

## 1. Breaking Strictly Beyond Resolution into Algebraic Proof Complexity

Following our complete trilogy of unconditional $2^{\Omega(n)}$ General DAG Resolution lower bounds for 3-SAT (Tseitin in Batch 90, Pigeonhole `G-PHP` in Batch 97, and Chvátal–Szemerédi/BSW boundary-expanding 3-SAT in Batch 103), **Batch 108** proves an unconditional linear degree lower bound in a **stronger algebraic proof system**: **Polynomial Calculus (`PC`) over $\mathbb{F}_3[x_1, \dots, x_m] / \langle x_e^2 - 1 \rangle$** ($\mathrm{char} = 3 \ne 2$)!

---

## 2. Main Machine-Verified Theorems (100% Constructive, Zero Axioms)

1. **Exact `GF(3)` Field & `F_2` Cut/Sign Algebra (`cut_xor`, `sgn_xor`, `tseitin_unsat_of_odd_charge`):**
   Proves $\partial(U_1 \mathbin{\Delta} U_2) = \partial U_1 \mathbin{\Delta} \partial U_2$, $\mathrm{sgn}_\sigma(U_1 \mathbin{\Delta} U_2) = \mathrm{sgn}_\sigma(U_1) \cdot \mathrm{sgn}_\sigma(U_2)$ in $\mathbb{F}_3$, and unconditional unsatisfiability of `Tseitin(G, σ)` whenever every edge has two endpoints and total charge is odd ($\mathrm{sgn}_\sigma(\mathbf{1}) = -1 \in \mathbb{F}_3$).
2. **Small-Cut Expansion & Computable Quotient Equivalence (`SmallCutExpander`, `small_cut_unique`, `small_cut_trans`, `findSmallCut_eq_some_iff`):**
   On any connected graph $G = (V, E)$ with $|V| \ge 4$ where every medium vertex cut ($|V|/3 \le |U| \le 2|V|/3$) satisfies $|\partial U| > 2d$, the relation $A \approx_d B \iff \exists U,\ 3|U| < |V| \wedge A \mathbin{\Delta} B = \partial U$ is a well-defined equivalence relation on monomials of degree $\le d$ with a **unique** small witness $U$, computed explicitly without any axiom of choice by `findSmallCut`.
3. **Grigoriev / BGIP Quotient-Class Functional (`classSum`, `classSum_axiom`, `classSum_add`, `classSum_scale`, `classSum_mulVar`, `pcProof_classSum_zero`):**
   Proves `classSum G σ A0 P = 0` for EVERY reference monomial $|A_0| \le d$ across ALL three `PC` rules — axioms `x_{δ(v)} - s_v`, arbitrary $\mathbb{F}_3$-linear combinations (immune to leading-term degree cancellation!), and variable multiplication `x_e * P` from $\deg(P) \le d - 1$ (via uniform representative shifting!).
4. **Main Theorem (`tseitin_pc_degree_lower_bound`):**
   Since `classSum G σ ∅ (polyOne nE) = 1 ≠ 0`, **NO Polynomial Calculus refutation of `Tseitin(G, σ)` over $\mathbb{F}_3$ can have degree $\le d$** (`¬ PCProof G σ hσLen d (polyOne nE)`). On any constant-degree (e.g., 3-regular `3-SAT`) expander family with edge expansion $\alpha > 0$, this forces $\deg_{\mathrm{PC}} > \alpha n / 6 = \Omega(n)$ (which by Impagliazzo–Pudlák–Sgall 1999 also implies $2^{\Omega(n)}$ PC monomial size!).
5. **Kernel-Verified Concrete Expander Witness (`k8_is_smallCutExpander`, `sample_k8_tseitin_pc_verified`):**
   Using the general list identity `pairDiffCount_eq_mul` ($|\partial U| = |U|(|V| - |U|)$ on $K_n$), verifies `SmallCutExpander k8Graph 7` ($|V| = 8, |E| = 28$, min medium cut $15 > 14 = 2 \cdot 7$), UNSAT, and `¬ PCProof k8Graph k8OddCharge _ 7 (polyOne 28)` inside the Lean 4 kernel.
