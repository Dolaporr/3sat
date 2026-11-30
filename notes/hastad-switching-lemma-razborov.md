# Batch 82 — Razborov's Canonical-Encoding Proof of Håstad's Switching Lemma in Pure `Nat`

## Summary

In [HastadSwitchingLemmaRazborov.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/HastadSwitchingLemmaRazborov.lean) (`1,905` lines, pure Lean 4.19.0 core, **zero Mathlib, zero Classical axioms, zero `sorry`, zero `admit`, zero warnings**), we formalize **Razborov's (1995) canonical-encoding proof of Håstad's (1986) Switching Lemma** completely constructively in `Nat` arithmetic, together with the **Simultaneous Multi-DNF Layer-Collapse Theorem** and the **Exact Parity Decision-Tree Depth Lower Bound**.

## Core Formalized Results

1. **Exact Finite Restriction Space `R(n, l)` (`allRestrictions`):**
   - `allRestrictions_length`: `|(allRestrictions n l)| = C(n, l) * 2^(n - l)` with exact no-duplicate enumeration (`allRestrictions_nodup`) and exact membership characterization (`mem_allRestrictions_iff`).
   - `allRestrictions_step_ratio` & `allRestrictions_ratio_le_pow`:
     $$|R(n, l - 1)| \cdot (n - l + 1) = |R(n, l)| \cdot (2l), \qquad |R(n, l - s)| \cdot (n - l + 1)^s \le |R(n, l)| \cdot (2l)^s.$$

2. **Canonical Decision Tree (`canDT`) & Exact Soundness (`canDT_sound`):**
   - Given any $w$-DNF $F$ on $n$ variables (`IsWDNF w n F`) and any restriction $\rho$, `canDT F ρ` repeatedly finds `firstAliveTerm ρ F` and queries all of its free variables in index order.
   - `canDT_sound`: for every assignment $x$ consistent with $\rho$, `evalDT x (canDT F ρ) = evalDNF x F`.

3. **Razborov's Canonical Encoder (`razEncodeFuel`) & Decoder (`razDec`):**
   - `razEnc_some_iff_depth`: `razEncodeFuel F l s ρ` succeeds iff `dtDepth (canDT F ρ) ≥ s`, extracting a target restriction $\rho^* \in R(n, l - s)$ (setting the $s$ queried variables to their **term-satisfying** polarities so `firstAliveTerm` is preserved block-by-block!) plus a length-$s$ advice trace `adv` of entries `(idx < w, bit, cont)` packed injectively into `[0, (4w)^s)`.
   - `razDec_razEnc`: **exact deterministic invertibility** `razDec F l ρ* adv = some ρ`!

4. **Håstad's Switching Lemma in Pure `Nat` (`hastad_switching_lemma_nat`):**
   For every $w$-DNF $F$ on $n$ variables ($w \ge 1$, $s \le l \le n$):
   $$|\mathrm{Bad}(F, n, l, s)| \le |R(n, l - s)| \cdot (4w)^s,$$
   $$|\mathrm{Bad}(F, n, l, s)| \cdot (n - l + 1)^s \le |R(n, l)| \cdot (8wl)^s.$$
   (In probabilistic terms for $p = l / n$: $\Pr_{\rho \sim R(n, l)}[\mathrm{DT}(\mathrm{canDT}(F, \rho)) \ge s] \le \left(\frac{8wl}{n - l + 1}\right)^s \approx (8pw)^s$.)

5. **Simultaneous Multi-DNF Layer Collapse & Parity Barrier:**
   - `switching_lemma_simultaneous_collapse`: whenever $|Fs| \cdot (8wl)^s < (n - l + 1)^s$, there exists a concrete restriction $\rho \in R(n, l)$ simultaneously collapsing **every** $F \in Fs$ to canonical decision-tree depth `< s`.
   - `parity_dt_depth_ge_free`: any decision tree computing `parityN n` on all inputs consistent with $\rho$ has depth `≥ starCount ρ` (linking directly to the $\mathrm{PARITY} \notin \mathrm{AC}^0$ exponential lower-bound engine).

## Executable Audit & Honest Scope

- Executed [hastad_switching_lemma_razborov_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/hastad_switching_lemma_razborov_audit.py): exhaustively verified restriction-space identities, `canDT_sound`, 100.00% exact Razborov encode/decode round-trip invertibility with 0 collisions across structured and seeded-random $w$-DNFs, both exact `Nat` Switching Lemma inequalities, simultaneous collapse, and the parity depth lower bound.
- **Model scope & barrier honesty:** Håstad's Switching Lemma governs constant-depth unbounded-fan-in Boolean circuits ($\mathrm{AC}^0$, e.g., $2^{\Omega(n^{1/(d-1)})}$ lower bounds for Parity) and connects to Williams's $\mathrm{AC}^0$ / `Circuit-SAT` algorithmic-method upper/lower-bound bridge; by Razborov–Rudich natural proofs, Switching-Lemma-based random restrictions alone do not extend past $\mathrm{AC}^0$ to unrestricted general-depth circuits or deterministic abstract-RAM 3-SAT.
