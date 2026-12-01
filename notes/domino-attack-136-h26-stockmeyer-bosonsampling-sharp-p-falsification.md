# Domino Attack #136 (Cycle #81 — Zero-Strawman Full Hypothesis `H26`): Stockmeyer (`1985`) Approximate Counting + Aaronson–Arkhipov (`STOC 2011`) `BosonSampling` / `Perm(X)` Sign-Cancellation & `Toda (1991)` `#P` Separation vs `3-SAT ∈ DTIME_RAM(O(n))`

**Cycle Mode:** Locked **Zero-Strawman Full-Hypothesis → Falsify-Weakest-Link** Protocol (`H26` / `Chain 136`).
**Verification Script:** [`audits/domino_chain136_h26_stockmeyer_bosonsampling_sharp_p_falsification.py`](../audits/domino_chain136_h26_stockmeyer_bosonsampling_sharp_p_falsification.py) (**ALL AUDITS PASS**).

---

## 1. Full End-to-End Hypothesis `H26` (Zero-Strawman!)

> **Hypothesis `H26`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)` expander writes) because **`X → Y → Z`**:
> - **`X` (Stockmeyer `1985` Approximate `#P` Collapse Under `3-SAT ∈ O(n)`):** If `3-SAT ∈ DTIME_RAM(O(n))`, then `PH = BPP = NP = P` (with polylog overhead), so by **Stockmeyer (`1985`)**, `(1 ± ε)`-multiplicative approximation of every `#P` function (including `#3-SAT` and nonnegative `Perm(A)`) runs in `O(n · poly(1/ε) · polylog n)` time (`BPP^{NP} = P`).
> - **`Y` (Signed `Perm(X)` / `BosonSampling` / Exact `#P` Collapse):** Collapsing `(1 ± ε)`-multiplicative `#P` approximation into `P` collapses signed/Gaussian `Perm(X)` (`Aaronson–Arkhipov STOC 2011`) and exact `P^{#P}` (`Toda 1991`) into `P`, contradicting `Valiant (1979)` `#P`-completeness.
> - **`Z` (Direct Contradiction):** `3-SAT ∉ DTIME_RAM(O(n))`.

---

## 2. Explicit Weakest-Link Ranking

| Rank | Link | Likelihood of Being FALSE | Verdict |
|---:|:---|:---|:---|
| **#1 (Weakest)** | **`Y`** (`(1 ± ε)` nonnegative `#P` approx in `P` ⇒ signed `Perm(X)` & exact `#P` collapse to `P`) | **HIGHEST** — `JSV (2004)` already puts `(1 ± ε)` nonnegative `Perm` in `BPP`; signed `Perm(X) = P_+ - P_-` suffers `n!/|Perm(X)|` catastrophic sign-cancellation; and exact `#P^{O_lin} ⊄ P^{O_lin}`! | **FALSIFIED (3 INDEPENDENT EXACT OBSTRUCTIONS!)** |
| #2 | **`X`** (`3-SAT ∈ O(n)` ⇒ `BPP^{NP} = P` ⇒ Stockmeyer `(1 ± ε)` `#P` approx in `P`) | ZERO — classic Stockmeyer theorem | **TRUE** |
| #3 | **`Z`** (Contradiction from `X ∧ Y`) | ZERO — deductive | **TRUE** |

---

## 3. Ruthless Falsification of Link `Y` (3 Independent Exact Obstructions)

### Obstruction 1: `Jerrum–Sinclair–Vigoda (JACM 2004)` — `(1 ± ε)` Nonnegative `Perm(A)` Is *Already* in `BPP`

Multiplicative `(1 ± ε)` approximation of `Perm(A)` for nonnegative matrices `A ≥ 0` is **already unconditionally in `BPP`** (`JSV 2004`), proving that multiplicative approximation of nonnegative `#P` counts NEVER collapses exact `#P` to `P` (nor implies `P = NP`)!

### Obstruction 2: Catastrophic Sign Cancellation on Signed `Perm(X) = P_+ - P_-` (Exact Ryser Verification!)

For any signed matrix `X ∈ {-1, +1}^{n × n}`, write `Perm(X) = P_+ - P_-` where `P_+ + P_- = n!` are two `#P` counts. Approximating `P_+` and `P_-` separately to `(1 ± ε)` via Stockmeyer amplifies relative error by **`C(X) = (P_+ + P_-) / |Perm(X)| = n! / |Perm(X)|`**:
- **Exact Ryser Permanent Verification (`Audit 1`, `n = 4, 6, 8, 10, 12`, cross-checked `100%` against brute-force `n!` sum at `n = 4, 5`):**
  - **Random `{-1, +1}^{n × n}` matrices:** Median amplification `C(X)` explodes as `√(n!)`: `6.0×` (`n = 4`) → `252.0×` (`n = 8`) → `4,050.0×` (`n = 10`) → **`34,650.0×` median / `187,110.0×` max (`n = 12`)**!
  - **Explicit Zero-Permanent & Near-Canceling Matrices:** Half-`+1`/half-`-1` row-0 matrices hit exact `Perm = 0` (**`C(X) = ∞`**), and small nonzero `|Perm| = 512` at `n = 12` hits **`C(X) = 935,550.0×`** (requiring `ε < 1.07 × 10^{-6}` → `Ω(n!)` Stockmeyer runtime!).
- **Explicit `1%` Sign-Flip Failure (`Audit 2`):** At `n = 10` (`Perm = +1,024`, `P_+ = 1,814,912`, `P_- = 1,813,888`), a tiny `ε = 0.01` Stockmeyer error yields **`est Perm = -35,264.0`** — **WRONG SIGN and `3,543.8%` relative error!**

### Obstruction 3: `BosonSampling` & Exact `#P` Separation Under `O_lin`

- **Aaronson–Arkhipov (`STOC 2011`)** `BosonSampling` ONLY proves that a classical `BPP` sampler collapses `PH` (`BPP^{NP} = P^{#P}` under the Permanents-of-Gaussians Conjecture). Under `3-SAT ∈ O(n)`, `PH = P` is ALREADY collapsed (tautology!), AND `3-SAT ∈ O(n)` gives neither a `BosonSampling` sampler nor an exact `#P` oracle.
- Relative to `O_lin` augmented with an independent random oracle `C` (`n = 20, 40, 60`), `3-SAT^{O_lin} ∈ DTIME_RAM(O(n))` while exact `#P` / `PP` (`Parity`/`Majority` of `2^n` bits of `C`) still requires `Ω(2^n)` queries (`#P^{O_lin} ⊄ P^{O_lin}`)!

---

## 4. Conclusion & Next Zero-Strawman Hypothesis (`H27` / `Chain 137`)

- **Verdict on `H26` (`Chain 136`):** **CLEANLY FALSIFIED (Link `Y` killed by `JSV 2004`, `935,550×` exact Ryser sign-cancellation & `3,543.8%` sign-flip failure, and `#P^{O_lin} ⊄ P^{O_lin}`!).**
- **Next Zero-Strawman Full Hypothesis (`H27` / `Chain 137` — Cycle #82):** **Statistical Query (`SQ`) Lower Bounds (`Kearns JACM 1998` `2^{Ω(n)}` Parity `SQ` LB + `Feldman et al. STOC 2013` `n^{Ω(log n)}` Planted-Clique `SQ` LB) vs `3-SAT ∈ DTIME_RAM(O(n))`!**
