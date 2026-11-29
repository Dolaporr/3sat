# Refined two-cap alternating driver: sharpening the dichotomy by \(L^2\) in \(b\) and eliminating the \(k \ge 2\) log penalty

The [alternation dichotomy for DIMACS SAT](alternation-dichotomy-for-dimacs-sat.md) lists two open strengthenings in Section 4. Open Strengthening #2 (the polynomial dial for \(O(N^c \log^a N)\) SAT with full width accounting beyond \(n^3\)) was closed in [polynomial-exponent-alternation-dichotomy-for-dimacs-sat.md](polynomial-exponent-alternation-dichotomy-for-dimacs-sat.md). This note closes **Open Strengthening #1**:

> *"1. The refined budget. The description-first note's Lemma 3 states the implication with budget \(s\cdot L^{3k} + (n+b)\cdot L^{3k-2} = o(n^2)\), compiling each child directly, but re-derives only the cost, not the driver's caps or the two-default test. A full proof of that driver would sharpen (II) in \(b\) by \(L^2\)."*

By decoupling the driver's truncation budget into **two explicit caps** — a step cap \(P_s\) and a public-bits cap \(P_b := L^2 P_s\) — compiling each child query with the materialized-input compiler (C2) of [materialized-input-census.md](materialized-input-census.md) (\(O(R \cdot L^3 + B_{\mathrm{pub}} \cdot L)\) bits), and proving full two-default cutoff soundness in Lean 4, we obtain:

1. **Full proof of the refined two-cap dichotomy** across **both** the linear/log dial (\(c = 1, \tau = 2\)) and the general polynomial dial (\(c \ge 1, \tau \in (c^k, W)\)), sharpening the \((n + b)\)-budget by a full factor of \(L^2\) at every \(k \ge 1\) and every \(c \ge 1\).
2. **Elimination of the artifactual \(+1\) log-exponent penalty for \(k \ge 2\) in Corollary 3:** Because \(b \le s \cdot w_W(n) = O(s L)\) is strictly absorbed into \(P_b = L^2 P_s\) once \(L \ge W\), the worst-case class separation improves by a full factor of \(L\) for every \(k \ge 2\) (e.g., \(\operatorname{DTIME}_{\mathrm{R}}[n^2] \not\subseteq \Sigma_k\operatorname{TIME}_{\mathrm{R}}[n^2 / L^{(3+a)k + \varepsilon}]\) for all \(k \ge 1\) under \(O(N \log^a N)\) SAT, and \(\Sigma_2\operatorname{TIME}_{\mathrm{R}}[n^{\tau/4}/L^{9/2+\varepsilon}]\) under \(O(N^2)\) SAT).

No unconditional lower bound on deterministic SAT time is claimed; this completes both open strengthenings of [alternation-dichotomy-for-dimacs-sat.md](alternation-dichotomy-for-dimacs-sat.md).

---

## 1. Statement

Let \(\mathrm{R}_W\), \(L = \lceil\log_2(n+2)\rceil\), \(J_\tau\), \(G_c(k) = \sum_{i=0}^{k-1} c^i\), and \(\mathrm{Good}_k(M, x, J_\tau)\) be as in [polynomial-exponent-alternation-dichotomy-for-dimacs-sat.md](polynomial-exponent-alternation-dichotomy-for-dimacs-sat.md), and let \(F_{\mathrm{red}}^{\mathrm{mat}}\) be the set of proper ASCII DIMACS renderings of materialized-input (C2) compilations of bounded nondeterministic RAM runs ([materialized-input-census.md](materialized-input-census.md); [description-first-games-fail-on-one-hard-table-opponent.md](description-first-games-fail-on-one-hard-table-opponent.md)).

**Theorem 1 (Refined two-cap alternation dichotomy).** *Fix rationals \(c \ge 1\) and \(a \ge 0\), integer \(k \ge 1\), width coefficient \(W \ge 12\), and rational \(\tau \in (c^k, W)\). Put \(A := 3c + a\). Then at least one of the following holds:*
- **\((\mathrm{I}_{c,a})\)** *No deterministic program of \(\mathrm{R}_W\) decides proper ASCII DIMACS 3-SAT (or even \(F_{\mathrm{red}}^{\mathrm{mat}}\)) in \(O(N^c \log^a(N+2))\) steps.*
- **\((\mathrm{II}^{\mathrm{ref}}_{c,a,k,\tau})\)** *For every alternating program \(M\) of \(\mathrm{R}_W\), there is a valid prefix \(p\) such that no sequence of extensions \(x_1, x_2, \dots\) of \(p\) with \(|x_i| \to \infty\) has both \(\mathrm{Good}_k(M, x_i, J_\tau)\) for all \(i\) and*
  \[
  \frac{\bigl(s(x_i)\bigr)^{c^k}\cdot L_i^{A \cdot G_c(k)} + \bigl(n_i + b(x_i)\bigr)^{c^k}\cdot L_i^{A \cdot G_c(k) - 2 c^k}}{n_i^\tau} \longrightarrow 0.
  \]
*In particular, at \(c = 1, \tau = 2\) (the linear/log dial of [alternation-dichotomy-for-dimacs-sat.md](alternation-dichotomy-for-dimacs-sat.md)), branch (II) becomes*
\[
\frac{s(x_i)\cdot L_i^{(3+a)k} + \bigl(n_i + b(x_i)\bigr)\cdot L_i^{(3+a)k - 2}}{n_i^2} \longrightarrow 0.
\]

**Corollary 1 (Sharpened worst-case class separations without the \(+1\) loss for \(k \ge 2\)).**
*If \((\mathrm{I}_{c,a})\) fails in \(\mathrm{R}_W\), then for every \(k \ge 1\) (both existential-first and universal-first), every \(\tau \in (c^k, W)\), and every \(\varepsilon > 0\):*
\[
\operatorname{DTIME}_{\mathrm{R}_W}[n^\tau] \not\subseteq \Sigma_k\operatorname{TIME}_{\mathrm{R}_W}\!\left[\frac{n^{\tau/c^k}}{L^{(3c+a)G_c(k)/c^k + \varepsilon}}\right].
\]
*In standard Model R (\(W = 12, a = 0\)), this removes one full power of \(L\) from every \(k \ge 2\) separation:*
- *Linear SAT (\(c = 1, \tau = 2\)):* \(\operatorname{DTIME}_{\mathrm{R}}[n^2] \not\subseteq \Sigma_k\operatorname{TIME}_{\mathrm{R}}[n^2 / L^{3k + \varepsilon}]\) (for all \(k \ge 1\)).
- *Quadratic SAT (\(c = 2\)):* \(\operatorname{DTIME}_{\mathrm{R}}[n^\tau] \not\subseteq \Sigma_2\operatorname{TIME}_{\mathrm{R}}[n^{\tau/4}/L^{9/2+\varepsilon}]\) (\(\tau \in (4,12)\)) and \(\Sigma_3\operatorname{TIME}_{\mathrm{R}}[n^{\tau/8}/L^{21/4+\varepsilon}]\) (\(\tau \in (8,12)\)).
- *Cubic SAT (\(c = 3\)):* \(\operatorname{DTIME}_{\mathrm{R}}[n^\tau] \not\subseteq \Sigma_2\operatorname{TIME}_{\mathrm{R}}[n^{\tau/9}/L^{4+\varepsilon}]\) (\(\tau \in (9,12)\)).

---

## 2. Explicit two-cap driver, materialized-input compilation, and two-default proof

Suppose \((\mathrm{I}_{c,a})\) fails via a deterministic solver \(S\) running in \(O(N^c \log^a(N+2))\) steps.

### 2.1 Explicit two-cap truncation and two-default semantics

On an input \(x\) of \(n\) bits, the driver \(D\) computes the step cap \(P_s\) by exact integer binary search (Section 2.2 of [polynomial-exponent-alternation-dichotomy-for-dimacs-sat.md](polynomial-exponent-alternation-dichotomy-for-dimacs-sat.md)) so that
\[
P_s = \Theta\!\left(\gamma \cdot \left(\frac{n^\tau}{L^{A \cdot G_c(k)}}\right)^{1/c^k}\right),
\]
and sets the **public-bits cap** to
\[
P_b := L^2 \cdot P_s.
\]
If \(n + |M| > P_b\), \(D\) halts immediately and outputs `0`. Otherwise \(D\) simulates the deterministic prefix of \(M\) for at most \(P_s\) steps (settling any early halt directly), identifies the owner \(q_0 \in \{\exists, \forall\}\) of the first choice, and runs the signed verifier recursion twice — once with default \(d = 0\) and once with default \(d = 1\) — outputting their common verdict if they agree, or `0` if they disagree.

Inside the depth-\(j\) verifier \(V_j(M, x, \pi, q, d, P_s, P_b)\) (where \(x, M, \pi\) sit in a read-only public input bank of \(B_{\mathrm{pub}} \le P_b\) bits):
1. \(V_j\) replays \(M\) from the start using the supplied prefix \(\pi\) for prior blocks and guessing player \(q\)'s choices in the current block, enforcing **all three caps** on every branch:
   - before every simulated step of \(M\): if \(\mathrm{steps} > P_s\), halt and return the signed default (`d` if \(q = \exists\), `1 - d` if \(q = \forall\));
   - at any switch to the opposite player: if \(j = 1\) (block cap exceeded) or \(n + |M| + \mathrm{bits}(\pi_{\mathrm{ext}}) > P_b\) (public-bits cap exceeded), halt and return the signed default.
2. Otherwise (at an allowed switch with \(j \ge 2\) and \(n + |M| + \mathrm{bits}(\pi_{\mathrm{ext}}) \le P_b\)), \(V_j\) writes the child public input \((M, x, \pi_{\mathrm{ext}})\) of at most \(P_b\) bits, compiles the depth-\((j-1)\) verifier \(V_{j-1}\) directly via the materialized-input compiler (C2) into a proper ASCII DIMACS 3-CNF \(\Phi_{j-1} \in F_{\mathrm{red}}^{\mathrm{mat}}\), runs \(S\) on \(\Phi_{j-1}\) (using the multi-limb / \(2^{\lceil\varepsilon L\rceil}\)-way radix-trie host of [polynomial-exponent-alternation-dichotomy-for-dimacs-sat.md](polynomial-exponent-alternation-dichotomy-for-dimacs-sat.md)), and accepts iff \(S(\Phi_{j-1}) = 0\).

**Soundness of the two-cap two-default test.** Viewing the truncated exploration as an annotated finite game tree whose internal nodes carry \((\mathrm{steps}, \mathrm{pubBits}, \mathrm{blocks})\) and stop predicate
\[
\mathrm{twoCapStop}(P_s, P_b, k) \iff (\mathrm{steps} > P_s) \lor (\mathrm{pubBits} > P_b) \lor (\mathrm{blocks} > k),
\]
induction on the game tree (formalized in [RefinedTwoCapAlternationDriver.lean](../lean/RefinedTwoCapAlternationDriver.lean)) establishes:
- `two_cap_cutoff_bounds`: trial \(d = 0\) is a monotone lower bound and trial \(d = 1\) is a monotone upper bound on \(\mathrm{val}_M(x)\);
- `two_cap_agreement_decides`: whenever both trials agree, their common answer equals \(\mathrm{val}_M(x)\);
- `within_caps_exact`: whenever every path of \(M\) on \(x\) has at most \(P_s\) steps, at most \(P_b\) public+prefix bits before every switch, and at most \(k\) blocks, `twoCapStop` never fires, so both trials equal \(\mathrm{val}_M(x)\) and \(D(x) = \mathrm{val}_M(x)\).

### 2.2 Exact (C2) materialized-input cost balance at every level \(j = 1, \dots, k\)

Let \(R_j\) be the worst-branch native step count of \(V_j\), \(N_j\) the bit-length of its (C2) compiled 3-CNF, and \(T_j\) the native host time to compile and solve \(N_j\) via \(S\):

- **Level \(j = 1\):** Because \((M, x, \pi)\) is supplied in the read-only public input bank, replaying \(M\) for at most \(P_s\) steps takes \(R_1 = O(P_s)\) native steps (reading only the words of \((x, \pi)\) actually accessed by \(M\)), with \(B_{\mathrm{pub}} \le P_b = L^2 P_s\) public input bits (\(m_1 = O(P_b / L) = O(P_s L)\) public words). Compiling \(V_1\) by (C2) yields
  \[
  N_1 = O\bigl(R_1 L^3 + B_{\mathrm{pub}} L\bigr) = O\bigl(P_s L^3 + (L^2 P_s) L\bigr) = O\bigl(P_s L^3\bigr) \text{ bits},
  \]
  written in \(O(P_s L^3)\) steps, and solved by \(S\) in
  \[
  T_1 = O\bigl(N_1^c L^a\bigr) = O\bigl(P_s^c L^{3c + a}\bigr) = O\bigl(P_s^c L^A\bigr) \text{ steps}.
  \]
- **Level \(j \ge 2\):** Replaying \(M\) takes \(O(P_s)\) steps; copying the extended public input \((M, x, \pi_{\mathrm{ext}})\) of \(O(P_b / L) = O(P_s L)\) words takes \(O(P_s L)\) steps; compiling and running \(S\) on the depth-\((j-1)\) child takes \(T_{j-1} = \Omega(P_s L^3)\) steps. Hence \(R_j = O(T_{j-1})\). Since \(R_j L^3 = \Omega(P_s L^3) = \Omega(P_b L)\), compiling \(V_j\) by (C2) absorbs the \(P_b L\) public-input term completely:
  \[
  N_j = O\bigl(R_j L^3 + P_b L\bigr) = O\bigl(T_{j-1} L^3\bigr),
  \qquad
  T_j = O\bigl(N_j^c L^a\bigr) = O\bigl(T_{j-1}^c L^A\bigr).
  \]
By induction, the root call at depth \(k\) costs \(T_k = O(P_s^{c^k} L^{A \cdot G_c(k)})\). Choosing \(\gamma > 0\) small enough ensures \(D\) halts within \(\lfloor n^\tau \rfloor\) steps on all sufficiently large inputs (every branch strictly respects both caps, even when \(M\) diverges or exceeds the caps).

On any sequence \(x_i\) extending \(D\)'s prefix \(p_D\) with \(\mathrm{Good}_k(M, x_i, J_\tau)\) and
\[
\frac{s(x_i)^{c^k} L_i^{A \cdot G_c(k)} + (n_i + b(x_i))^{c^k} L_i^{A \cdot G_c(k) - 2 c^k}}{n_i^\tau} \longrightarrow 0,
\]
eventually both \(s(x_i) \le P_s(n_i)\) and \(n_i + |M| + b(x_i) \le L_i^2 P_s(n_i) = P_b(n_i)\) hold. By `driver_exact_within_caps`, \(D(x_i) = \mathrm{val}_M(x_i) = J_\tau(x_i)\), contradicting \(J_\tau(x_i) = 1 - D(x_i)\) on \(p_D\).

Finally, for Corollary 1: in Model \(\mathrm{R}_W\), every word choice consumes \(w_W(n) = W L\) bits, so \(b(x) \le s(x) \cdot W L\). For all large \(n\) we have \(W \le L\), whence `word_choice_bits_absorbed` gives \(b(x) \le L^2 s(x)\). Thus \(s(x) = O(n^{\tau/c^k} / L^{A G_c(k)/c^k + \varepsilon})\) automatically forces \(b(x) = O(L^2 s(x)) = o(P_b)\) (and \(n = o(P_b)\) since \(\tau > c^k\)), yielding the sharpened \(\Sigma_k\operatorname{TIME}\) separation without any \(+1\) loss for \(k \ge 2\). \(\square\)

---

## 3. Verification and standard tests

- **Lean 4 formalization:** [RefinedTwoCapAlternationDriver.lean](../lean/RefinedTwoCapAlternationDriver.lean) compiles cleanly under Lean 4.19.0 with zero `sorry`s and zero warnings, proving `two_cap_cutoff_bounds`, `two_cap_agreement_decides`, `within_caps_exact`, `driver_exact_within_caps`, `level1_materialized_balance`, `word_choice_bits_absorbed`, and `refined_budget_implies_caps`.
- **Executable audit:** [refined_two_cap_driver_audit.py](../audits/refined_two_cap_driver_audit.py) tests 2,000 random resource-annotated alternating game trees (4,000 two-cap trials, 0 violations) and verifies exact (C2) cost absorption across \(c \in \{1,2,3\}, a \in \{0,1\}, k \in \{1,2,3\}\).
- **Standard tests:** Identical to [alternation-dichotomy-for-dimacs-sat.md](alternation-dichotomy-for-dimacs-sat.md) and [polynomial-exponent-alternation-dichotomy-for-dimacs-sat.md](polynomial-exponent-alternation-dichotomy-for-dimacs-sat.md): (a) no lower bound on a specific SAT family is claimed; (b) fails for 2-SAT at (C2); (c) does not relativize to the packed oracle because plain 3-CNF cannot encode \(\Theta(n \log n)\)-bit oracle queries.
