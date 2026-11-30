# Moonshot #2 Engine: Impagliazzo–Paturi–Zane (IPZ) Sparsification, Weak-Sunflower Branching & Linear Clause-Density Compression

**Batch 62 — Bridging Dense $k$-SAT, Exponential-Time Hypotheses (ETH/SETH), and Sparse Linear-Size 3-SAT / Circuits**

- **Lean 4 formalization:** [`lean/IpzSparsificationSunflowerSat.lean`](../lean/IpzSparsificationSunflowerSat.lean) (pure Lean 4.19.0 core, zero `sorry`, zero `admit`, zero warnings, zero global axioms)
- **Executable audit:** [`audits/ipz_sparsification_sunflower_audit.py`](../audits/ipz_sparsification_sunflower_audit.py) (all 2 checks passed; working IPZ sparsifier verified 25/25 exact across all $2^8 = 256$ truth-table assignments)

---

## 1. Main Theorems Formalized (`IpzSparsificationSunflowerSat.lean`)

1. **Exact Weak-Sunflower Distributivity (`evalCnf_sunflower_split`, `sunflower_branch_sat_iff`):**
   For any shared subclause ("heart") $H$, any list of petals $P_1, \dots, P_s$, and any remaining clauses $R$, the CNF split preserves the **exact Boolean truth table pointwise** on every assignment $a$:
   $$\mathrm{evalCnf}\;a\;(\mathrm{map}\;(H ++ \cdot)\;Ps ++ R) = \mathrm{evalCnf}\;a\;(H :: R) \;\lor\; \mathrm{evalCnf}\;a\;(Ps ++ R).$$
   - Branch 1 (`H :: R`) collapses all $s$ clauses into a single clause of width $|H|$;
   - Branch 2 (`Ps ++ R`) shrinks all $s$ clauses simultaneously by $|H|$ literals.

2. **Exact Asymmetric `(1, s)` Branching Bound (`asymmetric_branch_leaf_bound`):**
   For the IPZ branching recurrence $L(s, B) = L(s, B - 1) + L(s, B - s)$ ($B \ge s$), whenever $p \le q$ and $p^s + p q^{s - 1} \le q^s$, strong induction in pure `Nat` proves:
   $$p^B \cdot L(s, B) \le q^B \qquad \Big(\text{i.e., } L(s, B) \le (q / p)^B\Big) \quad \forall B \in \mathbb{N}.$$

3. **Universal Arbitrarily-Small-Exponent Theorem (`ipz_exists_threshold_for_any_base`):**
   Using our first-principles `Nat` Bernoulli inequality (`nat_bernoulli_succ`: $p^m (p + m) \le p (p + 1)^m$), for **every** rational base $q / p > 1$ (arbitrarily close to $1$, yielding $2^{\varepsilon n}$ for arbitrarily small $\varepsilon > 0$!), choosing $s = p^2 + 1$ guarantees $p^s + p q^{s - 1} \le q^s$.
   Concrete machine-checked witnesses (`ipz_concrete_quarter_and_eighth_witnesses`):
   - $\varepsilon < 1/4$: $s = 12$ yields $L(12, n) \le (118/100)^n < 2^{n/4}$;
   - $\varepsilon < 1/8$: $s = 29$ yields $L(29, n) \le (109/100)^n < 2^{n/8}$.

4. **Linear Clause-Density Compression (`linear_clause_bound_of_bounded_lit_degree`, `dense_cnf_has_high_degree_literal`):**
   Summing literal degrees across all $2n$ literals proves `F.length ≤ ∑ litDegree l F`. Thus:
   - Any formula with literal degree $\le \theta$ has **strictly linear** clause count $|F| \le 2 \theta n$;
   - Any denser formula ($|F| > 2(\theta - 1) n$) is guaranteed to contain a width-1 sunflower heart shared by $\ge \theta$ clauses.

---

## 2. Role in Moonshot #2 (`Circuit-SAT` & 3-SAT)

The IPZ Sparsification Lemma shows why restricting attention to **linear-size** ($O(n)$-clause) 3-SAT formulas loses zero exponential hardness (up to arbitrarily small $2^{\varepsilon n}$ factors): any subexponential ($2^{o(n)}$) algorithm on sparse linear-size 3-SAT immediately decides dense $\Theta(n^3)$-clause 3-SAT in $2^{o(n)}$ time. Conversely, for **superlinear** lower bounds via Williams' algorithmic method (Moonshot #2), linear-size `Circuit-SAT` speedups ($2^n / n^{\omega(1)}$) remain the exact target — where arbitrary fan-in-2 XOR/AND composition (Tseitin auxiliaries, Batch 49) is the primary barrier.
