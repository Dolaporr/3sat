# Domino Attack #146 (Cycle #89 — Zero-Strawman Full Hypothesis `H34`): Ben-Or (`STOC 1983`) / Milnor–Thom `Ω(n log n)` Algebraic Decision Tree (`ADT`) Betti-Number Lower Bound (`n!` Weyl Chambers) vs `3-SAT ∈ DTIME_RAM(O(n))`

**Cycle Mode:** Locked **Zero-Strawman Full-Hypothesis → Falsify-Weakest-Link** Protocol (`H34` / `Chain 146`).
**Verification Script:** [`audits/domino_chain146_h34_ben_or_milnor_thom_adt_falsification.py`](../audits/domino_chain146_h34_ben_or_milnor_thom_adt_falsification.py) (**ALL AUDITS PASS**).

---

## 1. Full End-to-End Hypothesis `H34` (Zero-Strawman!)

> **Hypothesis `H34`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)` expander writes) because **`X → Y → Z`**:
> - **`X` (Ben-Or `STOC 1983` + Milnor–Thom `1964/1965` Topological `Ω(n log n)` LB):** Over `ℝ^n`, the Element Distinctness YES-region `W_n = ℝ^n \ ⋃_{i<j} {x_i = x_j}` has **`n!` disjoint Weyl-chamber connected components**, so Milnor–Thom Betti bounds force ANY Algebraic Decision Tree (`ADT`) deciding `ED_n` to have depth **`h ≥ Ω(log(n!)) = Ω(n log n)`**.
> - **`Y` (Transfer From `ADT` Topology to `O(log n)`-Word RAM `3-SAT`):** Under `3-SAT ∈ DTIME_RAM(O(n))`, Element Distinctness is solved in `O(n)` word-RAM steps, colliding with Ben-Or's `Ω(n log n)` lower bound.
> - **`Z` (Direct Contradiction):** `O(n)` vs `Ω(n log n)` ⇒ `3-SAT ∉ DTIME_RAM(O(n))`.

---

## 2. Explicit Weakest-Link Ranking

| Rank | Link | Likelihood of Being FALSE | Verdict |
|---:|:---|:---|:---|
| **#1 (Weakest)** | **`Y`** (Transferring continuous `ℝ^n` `ADT` topology lower bounds to discrete `O(log n)`-word RAMs) | **HIGHEST** — discontinuous word-RAM bit-extraction (`(x >> b) & (n - 1)`) solves `ED_n` in exact `16 n` word ops unconditionally (ZERO `3-SAT` needed!), AND even `O(n log n)` comparisons is `O(N)` in bit-length `N = 3 n log₂ n`! | **FALSIFIED (3 INDEPENDENT EXACT OBSTRUCTIONS!)** |
| #2 | **`X`** (`Ben-Or 1983` / `Milnor–Thom` `Ω(n log n)` `ADT` LB over `ℝ^n`) | ZERO — classic unconditional theorem | **TRUE** |
| #3 | **`Z`** (Contradiction from `X ∧ Y`) | ZERO — deductive | **TRUE** |

---

## 3. Ruthless Falsification of Link `Y`

1. **Exact `n!` Weyl-Chamber & Milnor–Thom Audit (`Audit 1`):** Verified exact `n!` chambers for `n = 2..6` (`2..720`) and exact degree-2 Betti depth LB `(log_3(n!) - n) / 2` (`61.4 → 11,595.9 = 2.83 n` at `n = 4096`).
2. **Constructive `16 n`-Op Word-RAM Element Distinctness (`Audit 2`, Kills `Y` Unconditionally!):** Implemented exact `3`-pass base-`n` radix-sort Element Distinctness over `U = [0, n³)` using discontinuous bit-shifts/masks (`(x >> shift) & (n - 1)`), verifying **`200/200` (`50/50` each across `n = 64, 256, 1024, 4096`) EXACT** in **`15.98–16.00 · n` word-RAM ops** (ZERO `log n` factor, ZERO `3-SAT` needed!).
3. **Input Bit-Length Linearity (`Audit 3`):** On `n` keys of `3 log₂ n` bits, input bit-length is `N = 3 n log₂ n`, so even `O(n log n)` comparison sorting is **`0.333 · N` (strictly linear `O(N)` in bit-length `N`)**!

---

## 4. Conclusion & Next Zero-Strawman Hypothesis (`H35` / `Chain 147`)

- **Verdict on `H34` (`Chain 146`):** **CLEANLY FALSIFIED (Link `Y` unconditionally refuted by `16 n` word-RAM radix sort & `N = Θ(n log n)` bit-length accounting!).**
- **Next Zero-Strawman Full Hypothesis (`H35` / `Chain 147` — Cycle #90):** **`OMv` Conjecture (`Henzinger–Krinninger–Nanongkai–Saranurak STOC 2015` `Ω(n^{3-ε})`) + `Chakraborty–Kamma–Larsen (STOC 2018)` `Ω(n²/log n)` Cell-Probe LB & `Larsen–Williams (SODA 2017)` Speedup vs `3-SAT ∈ DTIME_RAM(O(n))`!**
