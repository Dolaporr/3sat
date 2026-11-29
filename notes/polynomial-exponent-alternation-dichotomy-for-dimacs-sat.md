# Polynomial-exponent alternation dichotomy for DIMACS SAT (closing the quadratic and cubic dial)

The [alternation dichotomy for DIMACS SAT](alternation-dichotomy-for-dimacs-sat.md) establishes an unconditional dichotomy between \(O(N \log^a N)\)-time DIMACS SAT solvers and \(k\)-block alternating speedups of the \(n^2\)-clock diagonal \(J\), and lists as **Open Strengthening #2** (Section 4):

> *"A polynomial dial. SAT in \(N^c\) with \(J\) at clock \(n^\tau\), \(\tau > c^k\), would need a \(k\)-block speedup to \(n^{\tau/c^k}\), by the same clock recursion with \(H_j \approx H_{j-1}^c\). This needs the width accounting beyond \(n^3\) redone."*

This note completes that polynomial dial with full multi-limb and radix-trie width accounting, covering both standard Model R (\(w(n) = 12\lceil\log_2(n+2)\rceil\), valid for every \(\tau < 12\) — including the quadratic \(c=2\) target up to \(k=3\) and the cubic \(c=3\) target up to \(k=2\)) and arbitrary width parameter \(W > \tau\) in Model \(\mathrm{R}_W\) (\(w_W(n) = W\lceil\log_2(n+2)\rceil\)).

No unconditional lower bound on deterministic SAT time is claimed; this is an exact conditional/dichotomy bridge mapping the quadratic and cubic SAT targets to \(k\)-block alternating speedups.

---

## 1. Statements

**Model \(\mathrm{R}_W\).** The logarithmic-word RAM of [alternation-dichotomy-for-dimacs-sat.md](alternation-dichotomy-for-dimacs-sat.md) with word width \(w_W(m) := W\lceil\log_2(m+2)\rceil\) (\(W = 12\) is standard Model R). Put \(L := \lceil\log_2(n+2)\rceil\).

**The polynomial-clock diagonal \(J_\tau\).** For a rational \(\tau \ge 2\), an input \(x\) of \(n\) bits begins with a self-delimiting program prefix \(p\). Define \(J_\tau(x) = 1\) iff the deterministic program coded by \(p\), run on \(x\) at width \(w_W(n)\), rejects within \(\lfloor n^\tau \rfloor\) of its own steps. Thus \(J_\tau \in \operatorname{DTIME}_{\mathrm{R}_W}[O(n^\tau)]\), and any deterministic program halting within \(\lfloor n^\tau \rfloor\) steps on all sufficiently long inputs outputs \(1 - J_\tau(x)\) on every sufficiently long extension of its own prefix.

Write
\[
G_c(k) := \sum_{i=0}^{k-1} c^i =
\begin{cases}
k & \text{if } c = 1,\\
\dfrac{c^k - 1}{c - 1} & \text{if } c > 1.
\end{cases}
\]

**Theorem 1 (Polynomial-exponent alternation dichotomy).** *Fix rationals \(c \ge 1\) and \(a \ge 0\), an integer \(k \ge 1\), a width coefficient \(W \ge 12\), and a rational \(\tau\) satisfying \(c^k < \tau < W\). Then at least one of the following holds:*
- **\((\mathrm{I}_{c,a})\)** *No deterministic program of \(\mathrm{R}_W\) decides proper ASCII DIMACS 3-SAT (or even is correct on all rendered compilations \(F_{\mathrm{red}}\)) in \(O(N^c \log^a(N+2))\) steps.*
- **\((\mathrm{II}_{c,a,k,\tau})\)** *For every alternating program \(M\) of \(\mathrm{R}_W\), there is a valid prefix \(p\) such that no sequence of extensions \(x_1, x_2, \dots\) of \(p\) with \(|x_i| \to \infty\) has both \(\mathrm{Good}_k(M, x_i, J_\tau)\) for all \(i\) and*
  \[
  \frac{\bigl(n_i + s(x_i) + b(x_i)\bigr)^{c^k}\cdot L_i^{(3c + a)\,G_c(k)}}{n_i^\tau} \longrightarrow 0.
  \]

*Note on the physical width ceiling \(\tau < W\).* On an \(n\)-bit input in \(\mathrm{R}_W\), the entire physical address space has \(2^{w_W(n)} \approx n^W\) words. A driver running on an \(n\)-bit input cannot simulate an arbitrary \(n^\tau\)-step solver writing to \(\Theta(n^\tau)\) distinct cells once \(\tau > W\). Thus \(\tau < W\) is the exact physical addressability range of \(\mathrm{R}_W\). In standard Model R (\(W = 12\)), every \(\tau \in (c^k, 12)\) is supported without modifying the machine model.

**Corollary 1 (Worst-case class separations under quadratic and cubic SAT in standard Model R, \(W = 12\)).**
If \((\mathrm{I}_{c,0})\) fails in standard Model R (\(W = 12\)), then for every \(\varepsilon > 0\):
- **Quadratic SAT (\(c = 2, a = 0\)):**
  - \(k = 1\) (\(\tau \in (2, 12)\)): \(\operatorname{DTIME}_{\mathrm{R}}[n^\tau] \not\subseteq \operatorname{NTIME}_{\mathrm{R}}[n^{\tau/2}/L^{3+\varepsilon}]\) (e.g., at \(\tau = 4\): \(J_4\) has no \(O(n^2 / L^{3+\varepsilon})\) nondeterministic speedup).
  - \(k = 2\) (\(\tau \in (4, 12)\)): \(G_2(2) = 3\), \(\operatorname{DTIME}_{\mathrm{R}}[n^\tau] \not\subseteq \Sigma_2\operatorname{TIME}_{\mathrm{R}}[n^{\tau/4}/L^{11/2+\varepsilon}]\) (using \(b \le s \cdot w(n) = O(s L)\); e.g., at \(\tau = 8\), no \(O(n^2 / L^{5.5+\varepsilon})\) 2-block speedup of \(J_8\)).
  - \(k = 3\) (\(\tau \in (8, 12)\)): \(G_2(3) = 7\), \(\operatorname{DTIME}_{\mathrm{R}}[n^\tau] \not\subseteq \Sigma_3\operatorname{TIME}_{\mathrm{R}}[n^{\tau/8}/L^{25/4+\varepsilon}]\) (e.g., at \(\tau = 11\), no \(O(n^{11/8}/L^{6.25+\varepsilon})\) 3-block speedup of \(J_{11}\)).
- **Cubic SAT (\(c = 3, a = 0\)):**
  - \(k = 1\) (\(\tau \in (3, 12)\)): \(\operatorname{DTIME}_{\mathrm{R}}[n^\tau] \not\subseteq \operatorname{NTIME}_{\mathrm{R}}[n^{\tau/3}/L^{3+\varepsilon}]\) (e.g., at \(\tau = 6\): \(J_6\) has no \(O(n^2 / L^{3+\varepsilon})\) nondeterministic speedup).
  - \(k = 2\) (\(\tau \in (9, 12)\)): \(G_3(2) = 4\), \(\operatorname{DTIME}_{\mathrm{R}}[n^\tau] \not\subseteq \Sigma_2\operatorname{TIME}_{\mathrm{R}}[n^{\tau/9}/L^{5+\varepsilon}]\) (e.g., at \(\tau = 11\), no \(O(n^{11/9}/L^{5+\varepsilon})\) 2-block speedup of \(J_{11}\)).

---

## 2. Width accounting beyond \(n^3\) and proof of Theorem 1

Suppose \((\mathrm{I}_{c,a})\) fails via a deterministic solver \(S\) deciding \(F_{\mathrm{red}}\) in \(O(N^c \log^a(N+2))\) steps. Set \(A := 3 c + a\).

### 2.1 Multi-limb width ratio and \(2^{\lceil \varepsilon L \rceil}\)-way radix-trie simulation

At every recursion level \(j \in \{1, \dots, k\}\), the compiled \(U\)-instance \(y\) has length \(N_U \le n^\tau\), so by Lemma B of [alternation-dichotomy-for-dimacs-sat.md](alternation-dichotomy-for-dimacs-sat.md), its fixed-field ASCII DIMACS rendering \(\Phi(y) \in F_{\mathrm{red}}\) has bit-length
\[
N_{\mathrm{DIMACS}} = O\bigl(N_U \cdot L(N_U)^3\bigr) \le (n + 2)^R - 2 \qquad (R := \lceil \tau \rceil + 1)
\]
for all sufficiently large \(n\).

1. **Constant width ratio.** Since \(N_{\mathrm{DIMACS}} + 2 \le (n + 2)^R\), we have \(\lceil\log_2(N_{\mathrm{DIMACS}}+2)\rceil \le R \lceil\log_2(n+2)\rceil\), and therefore
   \[
   w_S := w_W(N_{\mathrm{DIMACS}}) \le R \cdot w_W(n).
   \]
   Representing each \(w_S\)-bit word of \(S\) as \(2 R = O_\tau(1)\) half-words of width \(w_W(n)/2\), every arithmetic, bitwise, shift, multiply, and Knuth Algorithm D division instruction of \(S\) executes in \(O(R^2) = O_\tau(1)\) native host instructions (following the multi-limb bookkeeping verified in [NativeBandWidthSimulation.lean](../lean/NativeBandWidthSimulation.lean)).
2. **Sub-linear fanout radix trie (avoiding the \(2^{w/2}\) overflow).** A naive \(2^{w_W(n)/2}\)-way radix trie allocates \(2^{w_W(n)/2} \approx n^{W/2}\) words per internal node, which would overflow \(2^{w_W(n)}\) as soon as \(\tau \ge W/2\) (e.g., \(\tau \ge 6\) in standard Model R). Instead, fix \(\varepsilon := (W - \tau)/3 > 0\) and set the radix digit width to \(b := \max(1, \lceil \varepsilon L \rceil)\), giving fanout \(F = 2^b \le 2 (n+2)^\varepsilon\) and **constant** trie depth
   \[
   d := \lceil w_S / b \rceil \le \left\lceil \frac{W R}{\varepsilon} \right\rceil + 1 = O_{W,\tau}(1).
   \]
   Over an entire simulation of \(T \le n^\tau\) steps of \(S\), at most \(d \cdot T + 1\) internal nodes are ever allocated, occupying
   \[
   (d \cdot T + 1) \cdot F = O_{W,\tau}\bigl(n^{\tau + \varepsilon}\bigr) < (n + 2)^W \le 2^{w_W(n)}
   \]
   native host words for all sufficiently large \(n\) (since \(\tau + \varepsilon = \tau + (W - \tau)/3 < W\)). Each memory read/write of \(S\) traverses \(d = O_{W,\tau}(1)\) levels, costing \(O_{W,\tau}(1)\) native host instructions.

Consequently, the native decider \(A_{\mathrm{dec}}\) decides any \(U\)-instance of length \(N_U \le n^\tau\) in
\[
T_A(N_U) = O_{S,W,\tau}\bigl(N_U^c \cdot L^{3c + a}\bigr) = O_{S,W,\tau}\bigl(N_U^c \cdot L^A\bigr)
\]
native host instructions at width \(w_W(n)\).

### 2.2 Iterated polynomial clock recursion and integer budget search

Define the verifier \(V\) and two-default driver \(D\) exactly as in [alternation-dichotomy-for-dimacs-sat.md](alternation-dichotomy-for-dimacs-sat.md) (Section 2), replacing the linear clock recursion \(H_j = K L^{3+a} H_{j-1}\) by the polynomial recursion:
\[
H_1 := K_1 P, \qquad H_{j+1} := K_{j+1} \cdot H_j^c \cdot L^A \quad (1 \le j < k).
\]
By induction on \(j\),
\[
H_j = \Theta_{S,W,\tau,j}\!\left(P^{c^{j-1}} \cdot L^{A \cdot G_c(j-1)}\right),
\]
and the root depth-\(k\) call to \(A_{\mathrm{dec}}\) (for each default \(d \in \{0, 1\}\)) costs
\[
T_k = O_{S,W,\tau,k}\!\left(H_k^c \cdot L^A\right) = O_{S,W,\tau,k}\!\left(P^{c^k} \cdot L^{A \cdot G_c(k)}\right).
\]
Write the rational exponents \(\tau / c^k = u / D_0\) and \(A \cdot G_c(k) / c^k = r / D_0\) over a common positive integer denominator \(D_0\). The driver \(D\) computes the truncation parameter
\[
P := \max\Bigl\{m \in \mathbb N : m^{D_0} \cdot L^r \le \lfloor \gamma^{D_0} \cdot n^u \rfloor\Bigr\}
\]
by binary search on \([0, \lfloor n^\tau \rfloor]\) in \(O(\tau \log n)\) comparisons, each using \(O(D_0) = O(1)\) multi-limb multiplications — total setup \(O(\operatorname{polylog} n) = o(n^\tau)\). Choosing \(\gamma > 0\) sufficiently small (depending on \(S, M, W, \tau, k\)) ensures that running the deterministic prefix of \(M\) (capped at \(P\) steps) plus both defaults \(d \in \{0, 1\}\) halts strictly within \(\lfloor n^\tau \rfloor\) native steps on all sufficiently large inputs.

On any sequence of extensions \(x_i\) of \(D\)'s own prefix \(p_D\) satisfying \(\mathrm{Good}_k(M, x_i, J_\tau)\) and
\[
\frac{(n_i + s(x_i) + b(x_i))^{c^k} \cdot L_i^{A \cdot G_c(k)}}{n_i^\tau} \longrightarrow 0,
\]
eventually \(n_i + |M| + s(x_i) + b(x_i) + 1 \le P(n_i)\), so no branch is truncated, both defaults agree with \(\mathrm{val}_M(x_i) = J_\tau(x_i)\), and \(D(x_i) = J_\tau(x_i)\). This contradicts the diagonal identity \(J_\tau(x_i) = 1 - D(x_i)\) on \(p_D\). \(\square\)

---

## 3. Verification and standard tests

- **Lean 4 formalization:** [PolynomialAlternationDichotomy.lean](../lean/PolynomialAlternationDichotomy.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings, formally proving `geomSum_identity`, `iterClock_closed_form`, `quadratic_milestones_exact`, `cubic_milestones_exact`, `width_ratio_bound`, `radix_trie_fits_modelRW`, and `poly_diagonal_refutes_speedup`.
- **Executable audit:** [polynomial_alternation_dichotomy_audit.py](../audits/polynomial_alternation_dichotomy_audit.py) verifies all 60 rational clock recursions across \(c \in \{1, 3/2, 2, 5/2, 3\}\), \(a \in \{0, 1/2, 1\}\), \(k \in \{1..4\}\), verifies the width ratio and \(2^{\lceil\varepsilon L\rceil}\)-way radix-trie capacity for all 6 quadratic/cubic milestones at \(n = 2^{20}, 2^{30}, 2^{40}\), and confirms exact integer binary-search agreement for \(P\) across 9 rational-exponent cases.
- **Standard tests:** Identical to [alternation-dichotomy-for-dimacs-sat.md](alternation-dichotomy-for-dimacs-sat.md): (a) no lower bound on a specific SAT family is claimed; (b) fails for 2-SAT at Lemma B (no quasilinear compile from \(U\) to 2-CNF); (c) fails to relativize to the packed oracle because plain 3-CNF cannot encode \(\Theta(n \log n)\)-bit oracle queries.
