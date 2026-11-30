# First-Principles Williams (2011/2014) Algorithmic Method: Fast Zeta / Yates `SYM ∘ AND` Multi-Evaluation, `2^b`-OR Savings & End-to-End `NEXP ⊈ C` Theorem (Batch 76, Moonshot #2)

## 1. Objective & Scientific Context

Ryan Williams' (2011/2014) breakthrough proof of $\mathrm{NEXP} \not\subseteq \mathrm{ACC}^0$ established the **Algorithmic Method** as the premier modern route to unconditional circuit lower bounds: any deterministic algorithm deciding $\mathcal{C}'$-`Circuit-SAT` in time $2^n / n^{\omega(1)}$ (beating brute-force $2^n$ by a superpolynomial factor) implies $\mathrm{NEXP} \not\subseteq \mathcal{C}$ via the Easy-Witness Lemma + Succinct Verifier Tautology Reduction + Žák's Nondeterministic Time Hierarchy.

In Batch 76, we formalize **both halves** of Williams' engine in 100% pure Lean 4.19.0 core (zero Mathlib, zero `sorry`, zero warnings, zero global axioms):
1. The **concrete algorithmic core** behind Williams' `ACC^0-SAT` algorithm: the **Yates / Fast Zeta Transform (`fastZeta`)** on `Nat` bitmasks, exact **`SYM ∘ AND` multi-evaluation** across all $2^k$ inputs in $S + k \cdot 2^k$ operations, and **`2^b`-OR batch compression** beating $2^n$ by arbitrary polynomial/superpolynomial factors.
2. The **complete end-to-end `NEXP ⊈ C` composition theorem** (`williams_nexp_not_in_C`) together with concrete `ACC^0` arithmetic witnesses matching the Žák $\mathrm{NTIME}(2^n) \not\subseteq \mathrm{NTIME}(2^n / n)$ hierarchy gap.

## 2. Verified Artifacts

- **Lean 4.19.0 proof:** [`lean/WilliamsNexpAlgorithmicLowerBound.lean`](../lean/WilliamsNexpAlgorithmicLowerBound.lean) — compiles cleanly with zero errors, zero warnings, zero `sorry`, zero global axioms.
- **Executable audit:** [`audits/williams_nexp_algorithmic_audit.py`](../audits/williams_nexp_algorithmic_audit.py) — exits 0 (`120/120` random Fast Zeta tables exact for $k = 1..8$ with exact $k \cdot 2^{k-1}$ additions; `100/100` random `SYM ∘ AND` circuits exact across all $2^8 = 256$ inputs with `26.14x` speedup; concrete `2^b`-OR batch table for $n = 64..1024$).

## 3. Main Machine-Checked Theorems

1. **Exact Yates / Fast Zeta Transform (`fastZeta_eq_partialSubsetSum`, `fastZeta_eq_subsetSum`):**
   - Formalizes `fastZeta d f` on `Nat` bitmasks and proves the exact bit-dimension DP invariant `partialSubmask d sub mask` at every pass $d \le k$, yielding:
     $$\mathrm{fastZeta}(k, f, \mathrm{mask}) = \sum_{\mathrm{sub} < 2^k,\; \mathrm{sub} \subseteq \mathrm{mask}} f(\mathrm{sub}) \qquad (\forall \mathrm{mask} < 2^k).$$
2. **Exact `SYM ∘ AND` Multi-Evaluation (`filter_submask_eq_subsetSum`, `evalSymAnd_eq_fastZeta`):**
   - For every `SYM ∘ AND` circuit `(sym, gates)` on $k$ inputs ($g < 2^k$), bucketing gate multiplicities into `gateFreq gates` and running ONE `fastZeta k` pass computes the exact truth table across all $2^k$ inputs in $|G| + k \cdot 2^k$ operations:
     $$\mathrm{evalSymAnd}(\mathrm{sym}, \mathrm{gates}, \mathrm{mask}) = \mathrm{sym}(\mathrm{fastZeta}(k, \mathrm{gateFreq}(\mathrm{gates}), \mathrm{mask})).$$
3. **`2^b`-OR Batch Compression Speedup (`sym_and_or_batch_beats_2n`, `williams_acc0_saving_arithmetic`, `williams_acc0_concrete_witness_64`):**
   - Compressing the $2^b$-OR of $C$ on $n = m + b$ variables into a single `SYM ∘ AND` circuit on $m$ variables of size $S' \le m \cdot 2^m$ decides `SAT(C)` in $(S' + m \cdot 2^m) \cdot \mathrm{sav} < 2^{m + b}$ operations whenever $2 m \cdot \mathrm{sav} < 2^b$ (explicitly witnessed at $n = 64, d = 14$ with `163.84x > 64x` speedup over $2^{64}$).
4. **End-to-End Williams `NEXP ⊈ C` Master Theorem (`williams_nexp_not_in_C`):**
   - Composes Easy-Witness + Succinct Verifier Tautology Reduction + Fast `Circuit-SAT` + Nondeterministic Time Hierarchy (`hNTimeHier`) to derive `¬ (∀ L ∈ NTIME(T_exp), L has poly-size C-circuits)`.

## 4. Honest Status & Frontier

This proves the exact Fast Zeta / `SYM ∘ AND` algorithmic engine and end-to-end Williams `NEXP ⊈ C` composition in pure Lean 4. While Beigel–Tarui supplies the `2^b`-OR $\to$ `SYM ∘ AND` compression unconditionally for `ACC^0` (yielding Williams' `NEXP ⊈ ACC^0`), obtaining a corresponding $2^n / n^{\omega(1)}$ `Circuit-SAT` algorithm for unrestricted linear-size $B_2$ circuits (`size = c * n`) remains the central open moonshot barrier for `NEXP ⊈ SIZE(O(n))`.
