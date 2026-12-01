# Domino Attack #137 (Cycle #82 — Zero-Strawman Full Hypothesis `H27`): Statistical Query (`SQ`) Lower Bounds (`Kearns JACM 1998` + `Feldman et al. STOC 2013`) vs `3-SAT ∈ DTIME_RAM(O(n))`

**Cycle Mode:** Locked **Zero-Strawman Full-Hypothesis → Falsify-Weakest-Link** Protocol (`H27` / `Chain 137`).
**Verification Script:** [`audits/domino_chain137_h27_statistical_query_sq_falsification.py`](../audits/domino_chain137_h27_statistical_query_sq_falsification.py) (**ALL AUDITS PASS**).

---

## 1. Full End-to-End Hypothesis `H27` (Zero-Strawman!)

> **Hypothesis `H27`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)` expander writes) because **`X → Y → Z`**:
> - **`X` (Unconditional `SQ` Lower Bounds — `Kearns 1998` & `FGRVX 2013`):** Unconditionally, ANY Statistical Query (`SQ`) algorithm with tolerance `τ` learning `n`-bit parities requires `≥ (2^n - 1) · τ²` queries (`2^{Ω(n)}`, `Kearns JACM 1998` / `BFJKMR STOC 1994` `SQDIM = 2^n`), and solving Planted `k`-Clique (`k = n^{1/2 - ε}`) requires `n^{Ω(log n)}` `SQ`s (`Feldman et al. STOC 2013`).
> - **`Y` (Simulating `O(n)` `3-SAT` RAMs Inside `SQ`):** An `O(n)`-time `3-SAT` RAM solves Parity Learning and Planted `k`-Clique via reduction to `3-SAT`, transferring to a polynomial-query `SQ` algorithm.
> - **`Z` (Direct Contradiction):** `poly(n)` vs `2^{Ω(n)}` / `n^{Ω(log n)}` ⇒ `3-SAT ∉ DTIME_RAM(O(n))`.

---

## 2. Explicit Weakest-Link Ranking

| Rank | Link | Likelihood of Being FALSE | Verdict |
|---:|:---|:---|:---|
| **#1 (Weakest)** | **`Y`** (Transferring individual-sample RAM computation into the `SQ` oracle model) | **HIGHEST** — `P` itself ALREADY refutes `Y` unconditionally (`O(n³)` `𝔽_2` Gaussian elimination solves `n`-bit parity learning in `P` despite `SQ`'s `2^{Ω(n)}` LB!) | **FALSIFIED (3 INDEPENDENT EXACT OBSTRUCTIONS!)** |
| #2 | **`X`** (`Kearns 1998` Parseval `SQDIM = 2^n` & `FGRVX 2013` `n^{Ω(log n)}` `SQ` LBs) | ZERO — classic unconditional theorems | **TRUE** |
| #3 | **`Z`** (Contradiction from `X ∧ Y`) | ZERO — deductive | **TRUE** |

---

## 3. Ruthless Falsification of Link `Y` (3 Independent Exact Obstructions)

### Audit 1: Exact `BFJKMR (1994)` / `Kearns (1998)` Parseval `SQDIM = 2^n` Verification (Confirming `X` Is 100% True)
For any bounded `SQ` query `ϕ: {0, 1}^n × {-1, +1} → [-1, +1]`, `g(x) = (ϕ(x, +1) - ϕ(x, -1))/2` obeys Parseval's identity `∑_S ĝ(S)² = 𝔼[g²] ≤ 1`, capping the number of parities with `|ĝ(S)| ≥ τ` at `≤ ⌊1 / τ²⌋` and forcing `q ≥ (2^n - 1) · τ²` queries. Verified via exact WHT across `n = 4, 6, 8, 10` on `100` random bounded query functions (`0` violations of `∑ ĝ² ≤ 1` or `#{|ĝ| ≥ 0.25} ≤ 16`)!

### Obstruction 2: Unconditional Refutation of Link `Y` by `P` Itself (`O(n³)` Exact `𝔽_2` Gaussian Elimination!)
`n`-bit Parity Learning is **already unconditionally in `P`** via exact `𝔽_2` Gaussian elimination over `m = n + 20` individual samples `(a_i, ⟨a_i, x*⟩)`:
- **Constructive Verification (`Audit 2`):** Verified **`200/200` (`50/50` each across `n = 16, 32, 64, 128`) EXACT secret recovery** in `P` (`O(n³)`), whereas `SQ` at `τ = 2^{-10}` requires **`≥ 2^{108}` queries** at `n = 128` — proving **`P ⊄ SQ(poly)` UNCONDITIONALLY** (with zero `3-SAT` assumption)!

### Obstruction 3: `1`-Sample Parseval Attenuation (`≤ 2^{-n}`) vs Joint-Sample Exact Algebra (`100%` Signal)
Every `1`-sample `SQ` query has mean-squared signal `≤ 2^{-n}` averaged across all `2^n` secrets (`5.42 × 10^{-20}` at `n = 64`), whereas a RAM combines individual samples jointly (`a_1 ⊕ a_2 = e_j ⇒ x*_j = y_1 ⊕ y_2`, verified **`100/100` exact at `n = 64` with `1.000` deterministic signal**)!

---

## 4. Conclusion & Next Zero-Strawman Hypothesis (`H28` / `Chain 138`)

- **Verdict on `H27` (`Chain 137`):** **CLEANLY FALSIFIED (Link `Y` unconditionally refuted by `P ⊄ SQ(poly)` via `𝔽_2` Gaussian elimination!).**
- **Next Zero-Strawman Full Hypothesis (`H28` / `Chain 138` — Cycle #83):** **Time-Bounded Kolmogorov Symmetry of Information (`SoI`: `Hirahara FOCS 2018 / STOC 2022`, `Longpré–Watanabe 1995`) on `O(n)`-Time Bijections `(f(r), r)` vs `3-SAT ∈ DTIME_RAM(O(n))`!**
