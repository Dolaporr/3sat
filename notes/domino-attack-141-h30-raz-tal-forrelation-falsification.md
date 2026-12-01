# Domino Attack #141 (Cycle #85 — Zero-Strawman Full Hypothesis `H30`): Raz–Tal (`STOC 2019`) `BQP ⊄ PH` Forrelation Separation & Explicit `FWHT` Evaluation vs `3-SAT ∈ DTIME_RAM(O(n))`

**Cycle Mode:** Locked **Zero-Strawman Full-Hypothesis → Falsify-Weakest-Link** Protocol (`H30` / `Chain 141`).
**Verification Script:** [`audits/domino_chain141_h30_raz_tal_forrelation_falsification.py`](../audits/domino_chain141_h30_raz_tal_forrelation_falsification.py) (**ALL AUDITS PASS**).

---

## 1. Full End-to-End Hypothesis `H30` (Zero-Strawman!)

> **Hypothesis `H30`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)` expander writes) because **`X → Y → Z`**:
> - **`X` (Raz–Tal `STOC 2019` Unconditional `Forrelation` `BQP ⊄ PH` Oracle Separation):** Relative to the Raz–Tal Gaussian-correlated `Forrelation` oracle `(f, g) ∈ {-1, +1}^N × {-1, +1}^N` (`N = 2^n`), a `1`-query quantum (`BQP`) algorithm distinguishes `Forrelation` from uniform with advantage `Ω(1 / n)`, whereas every `AC^0` circuit of size `2^{poly(n)}` (capturing ANY `PH` machine querying `(f, g)`) has distinguishing advantage `≤ poly(n) / √N` (`BQP^A ⊄ PH^A`).
> - **`Y` (`Forrelation` / `BQP ⊄ PH` Collides With `3-SAT ∈ DTIME_RAM(O(n))`):** Either **`(Y1)`** `BQP ⊄ PH` contradicts `PH = NP = P` (from `3-SAT ∈ O(n)`), OR **`(Y2)`** instantiating `(f, g)` explicitly as a `2 N`-bit RAM input makes `Forrelation` defeat `O(N)`-time RAMs / `SIZE(O(N log⁴ N))` circuits.
> - **`Z` (Direct Contradiction):** `3-SAT ∉ DTIME_RAM(O(n))`.

---

## 2. Explicit Weakest-Link Ranking

| Rank | Link | Likelihood of Being FALSE | Verdict |
|---:|:---|:---|:---|
| **#1 (Weakest)** | **`Y` (`Y1 ∨ Y2`)** (`BQP ⊄ PH` collides with `PH = P`, OR explicit `Forrelation` defeats `SIZE(O(N log⁴ N))`) | **HIGHEST** — `BQP ⊄ PH` separates `BQP` *above* `PH` (coexisting with `P = NP = PH` under `O_lin ⊕ A_Forr`!), AND explicit `Forrelation` is solved EXACTLY in `N log₂ N + N` `FWHT` ops (`1,595×` below `N log⁴ N`)! | **FALSIFIED (3 INDEPENDENT EXACT OBSTRUCTIONS!)** |
| #2 | **`X`** (`Raz–Tal STOC 2019` `1`-query quantum vs `AC^0` Fourier-tail separation) | ZERO — landmark unconditional theorem | **TRUE** |
| #3 | **`Z`** (Contradiction from `X ∧ Y`) | ZERO — deductive | **TRUE** |

---

## 3. Ruthless Falsification of Link `Y = (Y1 ∨ Y2)` (3 Independent Exact Obstructions)

### Obstruction 1 (Kills `Y1`): Exact `O_lin ⊕ A_Forr` Oracle Compatibility
`BQP ⊄ PH` separates `BQP` *above* `PH` (like `PSPACE ⊄ PH` or `#P ⊄ PH`), **NOT** `NP` from `P`. Relative to the disjoint oracle `O_lin ⊕ A_Forr`, `3-SAT^{O_lin ⊕ A_Forr} ∈ DTIME_RAM(O(n))` (collapsing `P = NP = PH`) holds **simultaneously** with `BQP^{O_lin ⊕ A_Forr} ⊄ PH^{O_lin ⊕ A_Forr}`!

### Obstruction 2 (Kills `Y2`): Exact `O(N log N)` Classical `FWHT` Evaluation of Explicit `Forrelation` (`600/600` Exact!)
Given explicit `2 N`-bit `(f, g)` on a RAM tape, exact Forrelation `Φ(f, g) = (1 / N) · ⟨f, (1 / √N) H_n g⟩` is computed in **EXACTLY `N · log₂ N + N` arithmetic ops** via Fast Walsh–Hadamard Transform (`FWHT`):
- **Cross-check (`Audit 1a`):** `20/20` exact agreement (`err < 10^{-11}`) with brute-force `O(N²)` double sum at `N = 16, 64`.
- **Distinguishing Correlated Gaussian `Forrelation` vs Uniform (`Audit 1b`):** Across `N = 256, 1024, 4096`, `FWHT` achieves **`200/200` each (`600/600` total, `100.0%` exact separation!)** — `mean(Forr) = 0.6333, 0.6358, 0.6369` (matching theoretical `2/π = 0.63662`!) vs `mean(Unif) ≈ 0.00` — using **`53,248` ops at `N = 4096` (`1,595.1×` BELOW `N · log⁴ N`!)**!

### Obstruction 3: Sublinear Oracle-Query (`polylog N`) vs Full-Input RAM (`Ω(N)`) Chasm
Raz–Tal's `AC^0` lower bound (`≤ n^3 / √N = 4.66 × 10^{-7}` at `n = 80`) constrains ONLY `poly(log N)` oracle queries into an `N`-bit oracle, whereas an explicit RAM reads all `2 N` bits and evaluates `FWHT` in `O(N log N)`.

---

## 4. Conclusion & Next Zero-Strawman Hypothesis (`H31` / `Chain 142`)

- **Verdict on `H30` (`Chain 141`):** **CLEANLY FALSIFIED (`Y1` & `Y2` both killed!).**
- **Next Zero-Strawman Full Hypothesis (`H31` / `Chain 142` — Cycle #86):** **`MIP* = RE` (`Ji–Natarajan–Vidick–Wright–Yuen 2020`) & `Mermin–Peres` / `CHSH` Entangled-Value Gap vs `3-SAT ∈ DTIME_RAM(O(n))`!**
