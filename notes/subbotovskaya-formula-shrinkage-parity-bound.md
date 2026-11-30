# First-Principles Pure-`Nat` Subbotovskaya (1961) Random-Restriction Formula Shrinkage & Unconditional $\Omega(n^{3/2})$ De Morgan Lower Bound for `PARITY` (Batch 75, Moonshot #3)

## 1. Objective & Scientific Context

Random restrictions and **formula shrinkage** ($\mathbb{E}[L(f|_\rho)] \le p^\Gamma L(f)$) form the foundation of modern superlinear formula lower bounds (Subbotovskaya $\Gamma = 3/2$, Andreev $\Omega(n^{5/2})$, Håstad $\Gamma = 2 - o(1) \implies \Omega(n^{3-o(1)})$, Tal $\Omega(n^{3-o(1)})$).

In Batch 75, we prove **Subbotovskaya's (1961) Shrinkage Lemma and unconditional $\Omega(n^{3/2})$ De Morgan formula lower bound for `PARITY`** **100% from first principles in pure `Nat`** — directly on raw De Morgan formula (`AND`, `OR`, literals) evaluation semantics, with zero real numbers, zero probability/measure theory, zero Stirling/factorials, zero Mathlib, zero `sorry`, and zero global axioms — obtaining the exact constant-$1$ inequality:
$$n^3 \le (\mathrm{leafSize}(\varphi))^2 \quad \Longleftrightarrow \quad \mathrm{leafSize}(\varphi) \ge n^{3/2} \quad (\forall n \ge 1).$$

## 2. Verified Artifacts

- **Lean 4.19.0 proof:** [`lean/SubbotovskayaFormulaShrinkage.lean`](../lean/SubbotovskayaFormulaShrinkage.lean) — compiles cleanly with zero errors, zero warnings, zero `sorry`, zero global axioms.
- **Executable audit:** [`audits/subbotovskaya_formula_shrinkage_audit.py`](../audits/subbotovskaya_formula_shrinkage_audit.py) — exits 0 (`250/250` random De Morgan formulas cleaned & verified exact across all $2^5 = 32$ inputs, `18` exact equality hits on 1-step shrinkage, explicit `PARITY` formulas for $n = 1..8$, and live greedy 1-step restriction trace from $n = 8 \to 1$).

## 3. Main Machine-Checked Theorems

1. **Subbotovskaya Cleaning Theorem (`exists_cleanDM`):**
   - By well-founded induction on `dmRank φ = 2 * leafSize φ + nodeCount φ`, every De Morgan formula $\varphi$ simplifies without increasing `leafSize` or `nodeCount` to a semantically equivalent `IsSubbClean` formula $\psi$ (no constant children, and whenever a child of an `and`/`or` gate is a literal $\ell(u)$, variable $u$ does not appear in its sibling subtree via $\ell \wedge r(\ell) \equiv \ell \wedge r(\mathrm{true})$ and $\ell \vee r(\ell) \equiv \ell \vee r(\mathrm{false})$).
2. **Exact 1-Step Subbotovskaya Shrinkage Averaging (`subbotovskaya_one_step_sum`, `exists_min_restriction`):**
   - For every `IsSubbClean` formula $\varphi$ with $\mathrm{leafSize}(\varphi) \ge 2$ on duplicate-free variable list $V$ ($|V| = k \ge 2$):
     $$\sum_{v \in V} \Big(\mathrm{leafSize}(\varphi|_{v=0}) + \mathrm{leafSize}(\varphi|_{v=1})\Big) \le (2k - 3)\,\mathrm{leafSize}(\varphi),$$
     with exact equality $4k - 6$ on every 2-literal gate (`sumRestrict_two_lits_and_eq`, `sumRestrict_two_lits_or_eq`).
   - By pure-`Nat` finite averaging (`exists_min_restriction`), some $(v \in V, b \in \{\mathrm{false}, \mathrm{true}\})$ satisfies:
     $$2k \cdot \mathrm{leafSize}(\varphi|_{v=b}) \le (2k - 3)\,\mathrm{leafSize}(\varphi).$$
3. **Pure-`Nat` Cubic Telescoping Inequality (`subbotovskaya_cubic_step`):**
   - For every $k \ge 2$, using the exact algebraic slack $(2k)^2(k-1)^3 - (2k-3)^2 k^3 = k^2(3k - 4) > 0$:
     $$(2k - 3)^2 k^3 \le (2k)^2 (k - 1)^3.$$
4. **Unconditional $\Omega(n^{3/2})$ Lower Bound for `PARITY` (`parity_demorgan_n_cubed_le_size_sq`, `parity_demorgan_beats_every_linear_c`):**
   - Stripping dummy outside variables (`stripOutsideAux`), cleaning, applying 1-step shrinkage, and inducting from $k = 1$ to $n$ proves **$n^3 \le (\mathrm{leafSize}(\varphi))^2$** for every $n \ge 1$ and every De Morgan formula $\varphi$ computing $\mathrm{PARITY}_n$ (or $\neg \mathrm{PARITY}_n$).
   - For every linear constant $c \in \mathbb{N}$, choosing $n = c^2 + 1$ unconditionally forces $c \cdot n < \mathrm{leafSize}(\varphi)$.

## 4. Honest Status & Boundary

This proves an **unconditional $\Omega(n^{3/2})$ superlinear lower bound** for `PARITY` over **De Morgan formulas** (`AND`, `OR`, literals). Note that over the full binary basis $B_2$ (which includes `XOR` gates), `PARITY` has linear formula size $n$; hence breaking linear size for `PARITY` depends crucially on the De Morgan basis, whereas Batch 72's Nečiporuk bound $\Omega(n^2/\log n)$ for Element Distinctness holds over the unrestricted full basis $B_2$.
