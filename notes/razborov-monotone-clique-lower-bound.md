# Batch 95 — Razborov (1985) / Alon–Boppana (1987) Exponential Monotone Circuit Lower Bound for `CLIQUE_{n, k}`

**Track:** Moonshot #2 (Circuit Lower Bounds & Approximation Method)  
**Lean 4 Proof:** [RazborovMonotoneCliqueLowerBound.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/RazborovMonotoneCliqueLowerBound.lean) (`3,760+` lines, pure Lean 4.19.0 core, **0 `sorry`, 0 `admit`, 0 `axiom`, 0 warnings**)  
**Executable Audit:** [razborov_monotone_clique_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/razborov_monotone_clique_audit.py)  

---

## 1. Main Theorems Proved in Pure Lean 4

1. **Zero-Loss Pure-`Nat` Binomial Ratio Bound (`choose_ratio_pow_le`):**
   For all $r \le k \le n$,
   $$n^r \binom{n - r}{k - r} \le k^r \binom{n}{k}.$$

2. **Constructive Erdős–Rado Sunflower Lemma (`erdos_rado_sunflower_lemma`):**
   For all $r \ge 2$, $w \in \mathbb{N}$, and any nodup family $\mathcal{F}$ of sorted subsets of size $\le w$ with $|\mathcal{F}| > w! (r - 1)^w$, there exists an $r$-sunflower $(P, K)$ inside $\mathcal{F}$ with $|P| = r$, $K \subseteq A$ for all $A \in P$, and pairwise disjoint petals $A \setminus K$.

3. **Exact Conditional Independence & Sunflower Coloring False-Positive Bound (`ext_count_disjoint_and`, `sunflower_coloring_fp_bound`):**
   Over partial-coloring extensions `extColorings c n fix`, predicates supported on disjoint vertex sets factorize **exactly**:
   $$|\{f : A(f) \land B(f)\}| \cdot |\Omega| = |\{f : A(f)\}| \cdot |\{f : B(f)\}|.$$
   Summing over all colorings of a sunflower core $K$ yields the exact pure-`Nat` false-positive bound for every $p$-sunflower $(P, K)$ of sets of width $\le \ell$:
   $$|\{f \in [c]^n : \mathrm{allDiff}(K, f) \land \forall U \in P,\ \neg\mathrm{allDiff}(U, f)\}| \cdot (c^\ell)^p \le c^n \cdot \bigl(c^\ell - (c - \ell)^\ell\bigr)^p.$$

4. **Gate-by-Gate Razborov Approximator (`approxCircuit_error_bounds`):**
   Every monotone DAG circuit $C$ of size $s = |C|$ admits a wire-by-wire DNF-of-cliques approximator of family size $\le M_{\lim} := \ell! (p - 1)^\ell$, preserving the Alon–Boppana canonical term-size invariant $|U| \in \{0\} \cup [2, \ell]$ (mapping cores of size $\le 1$ via `canonCore` to `[]` so `AND` introduces zero spurious false negatives), with union-bounded total errors:
   - Positive (False-Negative) bound over all $\binom{n}{k}$ positive $k$-cliques: $\mathrm{FN} \le s \cdot M_{\lim}^2 \cdot \binom{n - (\ell + 1)}{k - (\ell + 1)}$.
   - Negative (False-Positive) bound over all $c^n$ negative $(k-1)$-colorings: $\mathrm{FP} \cdot (c^\ell)^p \le s \cdot M_{\lim}^2 \cdot c^n \cdot \bigl(c^\ell - (c - \ell)^\ell\bigr)^p$.

5. **Master Dichotomy & Unconditional Exponential Lower Bound (`razborov_monotone_clique_master_bound`, `razborov_monotone_clique_exp_lower_bound`):**
   For every $\ell \ge 2$, with explicit polynomial parameters
   $$k = 2\ell^2 + 1,\qquad p = 8\ell^2 + 8\ell,\qquad n = 2 k \ell^2 p^2 = O(\ell^8),$$
   **every** monotone DAG circuit $C$ computing `CLIQUE_{n, k}` satisfies:
   $$|C| \ge 2^\ell = 2^{\Omega(n^{1/8})}.$$

---

## 2. Scientific Scope & Relation to 3-SAT / Non-Monotone Circuits

- **Model:** Unrestricted-depth **monotone** DAG Boolean circuits (`MonGate.edge`, `mOr`, `mAnd`, no `NOT` gates) computing the NP-complete graph problem `CLIQUE_{n, k}`.
- **Why this matters for Moonshot #2:** Together with our verified Håstad Switching Lemma (`AC^0` exponential lower bound, Batch 80), Polynomial Method (`AC^0[p]`, Batch 87), Williams Algorithmic Method (Batch 77), and Moser–Tardos constructive LLL (Batch 92), this completes the third classical pillar of unconditional circuit lower bounds inside our pure Lean 4 library.
- **Honest barrier reminder:** Razborov's approximation method relies fundamentally on monotonicity (Tardos 1988 showed an exponential gap between monotone and non-monotone circuit size, and Razborov 1989 proved the approximation method cannot establish super-quadratic bounds for general circuits with `NOT` gates). An unconditional superlinear deterministic abstract-RAM or general-circuit lower bound for unrestricted 3-SAT remains open.
