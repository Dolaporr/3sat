# Domino Attack #132 (Cycle #78 — Zero-Strawman Full Hypothesis `H23`): Boolean Fourier Analysis (`KKL 1988` + `Friedgut 1999` + `OSSS 2005` + `LMN / Tal 2017`) vs `SIZE(O(n log⁴ n))` & `DTIME_RAM(O(n))`

**Cycle Mode:** Locked **Zero-Strawman Full-Hypothesis → Falsify-Weakest-Link** Protocol (`H23` / `Chain 132`).
**Verification Script:** [`audits/domino_chain132_h23_boolean_fourier_osss_kkl_falsification.py`](../audits/domino_chain132_h23_boolean_fourier_osss_kkl_falsification.py) (**ALL AUDITS PASS**).

---

## 1. Full End-to-End Hypothesis `H23` (Zero-Strawman!)

> **Hypothesis `H23`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)` expander writes) because **`X → Y → Z`**:
> - **`X` (Friedgut `JAMS 1999` Sharp Threshold + Maximal Spectral Complexity of `3-SAT`):** At the critical clause density `α_c ≈ 4.267`, `3-SAT` exhibits a sharp threshold (`Friedgut 1999`), forcing high total influence, high Fourier degree, and high noise sensitivity.
> - **`Y` (Boolean Fourier & Influence Barriers — `LMN 1993` / `Tal 2017` / `CHRT 2018` / `OSSS 2005`):** Fourier tail bounds and the `OSSS` decision-tree influence inequality rule out `SIZE(O(n log⁴ n))` circuits and `O(n)`-time RAMs achieving maximal total influence, Fourier degree, `L_1` norm, and noise sensitivity.
> - **`Z` (Direct Contradiction):** `3-SAT` fails `SIZE(O(n log⁴ n))` / `DTIME_RAM(O(n))` ⇒ `3-SAT ∉ DTIME_RAM(O(n))`.

---

## 2. Explicit Weakest-Link Ranking

| Rank | Link | Likelihood of Being FALSE | Verdict |
|---:|:---|:---|:---|
| **#1 (Weakest)** | **`Y`** (Transferring Fourier tail / influence / `OSSS` bounds to unrestricted `SIZE(O(n log⁴ n))` or `O(n)` RAMs) | **HIGHEST** — `< n`-gate `B_2` circuits hit the **global maxima** of EVERY non-monotone Fourier metric, `≤ 5 n`-gate circuits hit the **global monotone maxima**, `OSSS` is capped at `≤ n`, and `Tal (2017)` goes vacuous at depth `d = 6`! | **FALSIFIED (4 CONSTRUCTIVE EXACT COUNTEREXAMPLES!)** |
| #2 | **`X`** (`Friedgut 1999` sharp threshold & high influence/noise sensitivity of critical `3-SAT`) | ZERO — classic theorem | **TRUE** |
| #3 | **`Z`** (Contradiction from `X ∧ Y`) | ZERO — deductive | **TRUE** |

---

## 3. Ruthless Falsification of Link `Y` (4 Constructive Exact Counterexamples)

### Counterexample 1: Non-Monotone Global Spectral Maxima in Exact `n - 1` `B_2` Gates (`Parity_n` & `IP_{2k}`)

Verified via exact Walsh–Hadamard Transform (`Audit 1`):
- **`Parity_n`** (`n - 1` `B_2` gates, `O(n)` RAM; checked `n = 4, 6, 8, 10`): hits the **absolute global maximum** of total influence **`I(Parity_n) = n.000`** (`100%` of ceiling `n`), concentrates **`100.000%` of spectral energy at top degree `n`** (`W^{=n} = 1.000000`), and achieves `NS_{1/n}(Parity_n) = 0.4463..0.4688 → (1 - e^{-2})/2 ≈ 0.4323`!
- **`IP_{2k}`** (`2k - 1 < n` `B_2` gates; checked `k = 2, 3, 4, 5`): has **exact flat Walsh–Hadamard spectrum `|f̂(S)| = 2^{-k}` on all `2^{2k}` subsets**, achieving the **exact Cauchy–Schwarz global maximum Fourier `L_1` norm `L_1(IP_{2k}) = 2^k = 2^{n/2}`** (`4.0, 8.0, 16.0, 32.0`) in `< n` gates!

### Counterexample 2: Monotone Global Spectral Maxima in `≤ 5 n` `B_2` Gates (`Maj_n` & `2n - 2` Strictly Monotone `RMaj_3`)

Even restricting to **monotone** functions (like monotone clause-addition `3-SAT`!):
- **`Maj_n` (Exact Global Maximum of Monotone Total Influence!):** By Harper's / Kruskal–Katona edge-isoperimetric theorem, EVERY monotone Boolean function `f: {0, 1}^n → {0, 1}` satisfies `I(f) ≤ I(Maj_n) = n · binom(n - 1, (n - 1)/2) / 2^{n - 1} ≈ √(2/π) · √n`. Built an explicit carry-save adder-tree `B_2` circuit for `Maj_n` and verified it exhaustively on **`32/32`, `128/128`, `512/512`, & `2,048/2,048` inputs (`n = 5, 7, 9, 11`)** in **`18, 28, 38, 46` gates (`3.60 n` to `4.22 n ≤ 5 n`)**, hitting exact `I(Maj_n) = 1.875, 2.1875, 2.46094, 2.70703`!
- **Recursive `Maj_3` (`RMaj_3` on `n = 3^d` bits):** Built the explicit **`2(n - 1)`-gate STRICTLY MONOTONE (`AND`/`OR` only!)** circuit (`Maj_3 = (a∧b) ∨ (c∧(a∨b))` in `4` gates/node), verifying **`8/8` (`n = 3`, `4` gates)** and **`512/512` (`n = 9`, `16` gates)** exactness and exact **`I(RMaj_3) = (3/2)^d = n^{0.369}`** (`1.50000`, `2.25000`)!

### Counterexample 3: Exact `OSSS (2005)` Linear Ceiling (`D(T) ≤ n`)

For **every** non-constant Boolean function `f: {0, 1}^n → {0, 1}`, `∑_{i=1}^n Inf_i(f) ≥ Var(f)` implies `max_i Inf_i(f) ≥ Var(f) / n`, so the `OSSS` lower bound ALWAYS obeys `Var(f) / max_i Inf_i(f) ≤ n` (verified on `100/100` random balanced `n = 8` functions: `max = 1.9394 ≤ 8`) — **strictly linear `O(n)`, NEVER superlinear `ω(n)`!**

### Counterexample 4: `LMN (1993)` / `Tal (2017)` `AC^0` Fourier-Tail Vacuity at Depth `d ≥ 6`

For `S = n log⁴ n` at `n = 2^{20}` (`log₂ S = 37.29`), Tal's sharp Fourier tail bound `2 · exp(-n / (log₂ S)^{d-1})` hits **`1.9711 ≥ 1.0` (`100%` VACUOUS!) ALREADY AT DEPTH `d = 6`**, collapsing completely on RAM-compiled circuits of depth `d = Θ(n)`!

---

## 4. Conclusion & Next Zero-Strawman Hypothesis (`H24` / `Chain 133`)

- **Verdict on `H23` (`Chain 132`):** **CLEANLY FALSIFIED (Link `Y` killed by 4 constructive exact counterexamples!).** Linear-size `B_2` circuits (`n - 1` to `≤ 5 n` gates) already saturate the absolute global maxima of ALL non-monotone and monotone Fourier / influence / `L_1` / noise-sensitivity metrics!
- **Next Zero-Strawman Full Hypothesis (`H24` / `Chain 133` — Cycle #79):** **Goldreich (`2000`) / Applebaum–Lovett (`STOC 2016`) `5`-Local `NC^0` `PRG` (`P_5 = x_1 ⊕ x_2 ⊕ x_3 ⊕ x_4 x_5`) & `Algorithmica` `OWF` Inversion vs `3-SAT ∈ DTIME_RAM(O(n))`!**
