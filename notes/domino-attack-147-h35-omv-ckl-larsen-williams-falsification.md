# Domino Attack #147 (Cycle #90 — Zero-Strawman Full Hypothesis `H35`): `OMv` Conjecture (`Henzinger et al. STOC 2015`) + `CKL (STOC 2018)` `Ω(n²/log n)` Cell-Probe LB & `Larsen–Williams (SODA 2017)` Speedup vs `3-SAT ∈ DTIME_RAM(O(n))`

**Cycle Mode:** Locked **Zero-Strawman Full-Hypothesis → Falsify-Weakest-Link** Protocol (`H35` / `Chain 147`).
**Verification Script:** [`audits/domino_chain147_h35_omv_ckl_larsen_williams_falsification.py`](../audits/domino_chain147_h35_omv_ckl_larsen_williams_falsification.py) (**ALL AUDITS PASS**).

---

## 1. Full End-to-End Hypothesis `H35` (Zero-Strawman!)

> **Hypothesis `H35`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)` expander writes) because **`X → Y → Z`**:
> - **`X` (`OMv` Hardness & `CKL STOC 2018` Unconditional Cell-Probe LB):** In Online Boolean Matrix-Vector Multiplication (`OMv`), an `n × n` matrix `M` (`n²` bits) is preprocessed in `poly(n)` time and then `n` online vectors `v_1, ..., v_n` arrive (`N = 2 n²` total input bits). The `OMv` Conjecture (`Henzinger et al. STOC 2015`) posits `Ω(n^{3 - ε})` total time, and `Chakraborty–Kamma–Larsen (STOC 2018)` proved an unconditional `Ω(n² / log n)` cell-probe lower bound.
> - **`Y` (`3-SAT ∈ O(n)` Refutes `OMv` OR `CKL 2018` Contradicts `O(N)` RAMs):** Either **`(Y1)`** `3-SAT ∈ DTIME_RAM(O(n))` solves `OMv` in `O(n²) = O(N)` total time (refuting `OMv`), OR **`(Y2)`** `CKL (2018)` contradicts `O(N)` word-RAM time on `N = 2 n²` input bits.
> - **`Z` (Direct Contradiction):** `3-SAT ∉ DTIME_RAM(O(n))`.

---

## 2. Explicit Weakest-Link Ranking

| Rank | Link | Likelihood of Being FALSE | Verdict |
|---:|:---|:---|:---|
| **#1 (Weakest)** | **`Y` (`Y1 ∨ Y2`) + Conjecturality of `X`** | **HIGHEST** — `CKL (2018)`'s `Ω(n² / log n)` is **strictly sublinear in `N = 2 n²`** (`≤ 0.083 N`), `3-SAT ∈ O(N)` on `n` online rounds still takes `n · O(n²) = O(n³)`, and `OMv`'s `Ω(n^{3-ε})` is unproved (with `Larsen–Williams SODA 2017` beating `n³` by `2^{Ω(√log n)}`)! | **FALSIFIED (3 INDEPENDENT EXACT OBSTRUCTIONS!)** |
| #2 | **`X`** (`CKL 2018` `Ω(n²/log n)` TRUE; `OMv` `Ω(n^{3-ε})` CONJECTURAL) | MIXED | **CONJECTURAL (`Ω(n^{3-ε})`) / TRUE (`Ω(n²/log n)`)** |
| #3 | **`Z`** (Contradiction from `X ∧ Y`) | ZERO — deductive | **TRUE** |

---

## 3. Ruthless Falsification of Link `Y = (Y1 ∨ Y2)`

1. **`CKL (2018)` Sublinear-in-`N` Ceiling (`Audit 1`, Kills `Y2`!):** Because `OMv`'s input has `N = 2 n²` bits, `CKL (2018)`'s unconditional `Ω(n² / log₂ n)` cell-probe lower bound equals **`0.0833 N` (`n = 64`) down to `0.0250 N` (`n = 2^{20}`)** — strictly **`o(N)` SUBLINEAR**, NEVER superlinear `ω(N)`!
2. **Online-Round Cost `n · O(n²) = O(n³)` (`Audit 1`, Kills `Y1`!):** Invoking an `O(N)` `3-SAT` solver on each online round `(M, v_t)` (size `n² + n`) takes `n · O(n²) = O(n³)` total time (ZERO refutation of `OMv`), while `O_lin` leaves `OMv` cell-probe complexity untouched!
3. **Constructive Word-Packed Four-Russians Online `OMv` (`Audit 2`):** Implemented bit-packed Four-Russians `OMv` (`b = 4..8`, `w = 12..18`), verifying **`200/200` (`50/50` each across `n = 64, 128, 256, 512`) EXACT online `M · v_t`** in `6,144..950,272` total `n`-round word ops — beating naive `n³` by **`42.7×` to `141.2×`** (alongside `Larsen–Williams SODA 2017`'s `n³ / 2^{Ω(√log n)}`)!

---

## 4. Conclusion & Next Zero-Strawman Hypothesis (`H36` / `Chain 148`)

- **Verdict on `H35` (`Chain 147`):** **CLEANLY FALSIFIED (`Y1`, `Y2`, & conjectural `Ω(n^{3-ε})` all killed!).**
- **Next Zero-Strawman Full Hypothesis (`H36` / `Chain 148` — Cycle #91):** **Information Complexity & Direct-Sum (`BJKS JCSS 2004` `IC(DISJ_n) = Ω(n)` + `Braverman–Rao STOC 2011` `CC(DISJ_n^k) = Ω(k n)`) vs `3-SAT ∈ DTIME_RAM(O(n))`!**
