# Domino Attack #143 (Cycle #87 — Zero-Strawman Full Hypothesis `H32`): Parallel `PRAM` Lower Bounds (`Cook–Dwork–Reischuk 1986` `Ω(log n)` `CREW-PRAM` + `Beame–Håstad 1989` `CRCW-PRAM`) & Brent's Principle vs `3-SAT ∈ DTIME_RAM(O(n))`

**Cycle Mode:** Locked **Zero-Strawman Full-Hypothesis → Falsify-Weakest-Link** Protocol (`H32` / `Chain 143`).
**Verification Script:** [`audits/domino_chain143_h32_pram_crew_crcw_falsification.py`](../audits/domino_chain143_h32_pram_crew_crcw_falsification.py) (**ALL AUDITS PASS**).

---

## 1. Full End-to-End Hypothesis `H32` (Zero-Strawman!)

> **Hypothesis `H32`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)` expander writes) because **`X → Y → Z`**:
> - **`X` (Unconditional `PRAM` Parallel-Depth Lower Bounds — `CDR 1986`, `DKR 1994`, `BH 1989`):** `Cook–Dwork–Reischuk (JACM 1986)` (tightened by `DKR 1994` to Fibonacci `F_{2t+1}`) unconditionally proves ANY `CREW-PRAM` (even with **unlimited processors & unlimited memory**) computing `OR_n` (hence `3-SAT`) requires `T_par ≥ 0.7202 · log₂ n = Ω(log n)` parallel steps; and `Beame–Håstad (JACM 1989)` proves `Ω(log n / log log n)` steps for `Parity_n` on `poly(n)`-processor `CRCW-PRAM`.
> - **`Y` (Translating `PRAM` Depth LBs to Sequential `3-SAT` RAMs):** Either **`(Y1)`** Brent's Principle multiplies `T_par = Ω(log n)` by `p = Ω(n)` processors into `Ω(n log n)` sequential RAM time, OR **`(Y2)`** `3-SAT ∈ DTIME_RAM(O(n))` collapses `PRAM` depth below `Ω(log n)`.
> - **`Z` (Direct Contradiction):** `Ω(n log n)` vs `O(n)` (or `o(log n)` vs `Ω(log n)`) ⇒ `3-SAT ∉ DTIME_RAM(O(n))`.

---

## 2. Explicit Weakest-Link Ranking

| Rank | Link | Likelihood of Being FALSE | Verdict |
|---:|:---|:---|:---|
| **#1 (Weakest)** | **`Y` (`Y1 ∨ Y2`)** (`Ω(log n)` `CREW-PRAM` depth ⇒ `Ω(n log n)` sequential time, OR `P = NP ⇒ P = NC`) | **HIGHEST** — Brent's principle bounds `T_seq ≤ Work = ∑ p_active(t) = n - 1` (NOT `p_max · T_par`!), and BOTH `OR_n` & `Parity_n` ALREADY run in `n - 1` sequential RAM ops! | **FALSIFIED (3 INDEPENDENT EXACT OBSTRUCTIONS!)** |
| #2 | **`X`** (`CDR 1986`, `DKR 1994`, `BH 1989` unconditional `PRAM` lower bounds) | ZERO — classic unconditional theorems | **TRUE** |
| #3 | **`Z`** (Contradiction from `X ∧ Y`) | ZERO — deductive | **TRUE** |

---

## 3. Ruthless Falsification of Link `Y = (Y1 ∨ Y2)`

1. **Exact `CDR (1986)` & `DKR (1994)` Recurrence Verification (`Audit 1`):** Confirmed exact `CDR` characteristic base `(5 + √21)/2 = 4.791288` (`T_par ≥ 0.4424 log₂ n`) and tight `DKR` Fibonacci base `φ² = (3 + √5)/2 = 2.618034` (`T_par ≥ 0.7202 log₂ n`).
2. **Constructive `O(n)`-Work, `log₂ n`-Depth `CREW-PRAM` & Brent Schedule (`Audit 2`, Kills `Y1`!):** Simulated exact `CREW-PRAM` binary trees on `n = 16, 64, 256, 1024, 4096` (`20/20` each = `100/100` exact for BOTH `OR_n` and `Parity_n`!):
   - Active processors decay geometrically `p_active(t) = n / 2^t`, yielding **EXACT total work `Work = n - 1 < n`** (NOT `n log₂ n`!) at depth `d = log₂ n`!
   - With `p = ⌈n / log₂ n⌉` processors, Brent's work-optimal schedule achieves **`p · T_par = 1.25 n` to `1.67 n` (strictly `O(n)`)**!
3. **Unconditional Refutation of `Y2` (`Audit 3`):** Both `CDR`'s `OR_n` and `Beame–Håstad`'s `Parity_n` ALREADY take `n - 1 = O(n)` sequential RAM ops unconditionally, proving `DTIME_RAM(O(n))` NEVER implies `o(log n)` `CREW-PRAM` or `o(log n / log log n)` `CRCW-PRAM` depth!

---

## 4. Conclusion & Next Grand Milestone Cycle (`Grand Milestone Cycle #88`: `H33` + **`50/50` Frontier Pure Lean 4 Theorems!**)

- **Verdict on `H32` (`Chain 143`):** **CLEANLY FALSIFIED (`Y1` & `Y2` both killed constructively!).**
- **Next Grand Milestone Cycle (Cycle #88 — `145` Chains Audited + `50/50` Frontier Pure Lean 4.19.0 Core Theorems!):**
  - **`H33` (`Chain 144`):** **Huang (`Annals of Math 2019`) Sensitivity Theorem (`s(f) ≥ √deg(f)`) & `BBCMW (1998)` Quantum Polynomial Method (`Q(f) ≥ deg(f) / 2`)** vs `3-SAT ∈ DTIME_RAM(O(n))`!
  - **`Core-H7` (`Chain 145`):** Pure Lean 4.19.0 core kernel verification of **`h31_mermin_peres_classical_unsat_bound`** & **`h32_crew_pram_tree_exact_linear_work`** in `DominoMinCutObstructions.lean` (**`50/50` FRONTIER PURE LEAN 4 THEOREMS!!**)!
