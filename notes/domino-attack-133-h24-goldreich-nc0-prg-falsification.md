# Domino Attack #133 (Cycle #79 — Zero-Strawman Full Hypothesis `H24`): Goldreich (`2000`) / Applebaum–Lovett (`STOC 2016`) `5`-Local `NC^0` `PRG` (`P_5`) & `Algorithmica` `OWF` Inversion vs `3-SAT ∈ DTIME_RAM(O(n))`

**Cycle Mode:** Locked **Zero-Strawman Full-Hypothesis → Falsify-Weakest-Link** Protocol (`H24` / `Chain 133`).
**Verification Script:** [`audits/domino_chain133_h24_goldreich_nc0_prg_falsification.py`](../audits/domino_chain133_h24_goldreich_nc0_prg_falsification.py) (**ALL AUDITS PASS**).

---

## 1. Full End-to-End Hypothesis `H24` (Zero-Strawman!)

> **Hypothesis `H24`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)` expander writes) because **`X → Y → Z`**:
> - **`X` (Goldreich `2000` / Applebaum–Lovett `STOC 2016` `5`-Local `NC^0` `PRG` Linear `3-SAT` Reduction):** The Goldreich `5`-local predicate `P_5(x_1, ..., x_5) = x_1 ⊕ x_2 ⊕ x_3 ⊕ (x_4 ∧ x_5)` has **exact resiliency `r = 2`** and **exact algebraic immunity `AI(P_5) = 2`**, and defines a `5`-local stretching map `G: {0, 1}^n → {0, 1}^m` (`m = O(n)`) whose inversion reduces **linearly (`15 · m = O(n)` strict `3`-clauses!)** to `3-SAT` while unconditionally defeating `𝔽_2`-linear tests, deg-1 annihilators, and `2^{Ω(n)}` `SoS`/Resolution.
> - **`Y` (Local Resiliency + `AI = 2` + `OWF` Security Force Superlinear Inversion Time):** Any `O(n)`-time `3-SAT` RAM inverting `G(x)` violates `P_5`'s unconditional resiliency / algebraic-immunity / `OWF` (`HILL 1999`) barriers.
> - **`Z` (Direct Contradiction):** `3-SAT ∉ DTIME_RAM(O(n))`.

---

## 2. Explicit Weakest-Link Ranking

| Rank | Link | Likelihood of Being FALSE | Verdict |
|---:|:---|:---|:---|
| **#1 (Weakest)** | **`Y`** (Local resiliency `r = 2` + `AI = 2` ⇒ unconditional superlinear inversion time) | **HIGHEST** — we explicitly construct a `99.61%` `P_5` stretching `5`-local map inverted in `7.98 n` linear bit-ops (`200/200` exact!), while random-expander `OWF` security is strictly stronger than `P ≠ NP`! | **FALSIFIED (3 INDEPENDENT OBSTRUCTIONS!)** |
| #2 | **`X`** (`P_5` exact `r = 2`, `AI = 2`, & exact `15`-clause strict `3-CNF` gadget) | ZERO — exhaustively verified (`32/32`, `63/63`, `64/64`) | **TRUE** |
| #3 | **`Z`** (Contradiction from `X ∧ Y`) | ZERO — deductive | **TRUE** |

---

## 3. Ruthless Falsification of Link `Y` (3 Independent Obstructions)

### Audit 1 (Confirming `X` Is 100% True — Zero Strawman!)
- **Exact Resiliency `r = 2`:** Exhaustive `32`-input Walsh–Hadamard Transform of `P_5` confirms ALL **`16/16`** Fourier coefficients of degree `|S| ≤ 2` are **IDENTICALLY ZERO**!
- **Exact Algebraic Immunity `AI(P_5) = 2`:** Exhaustive check over all **`63`** nonzero affine polynomials `g(x) = c_0 ⊕ ∑ c_i x_i` confirms **ZERO** degree-1 annihilators of either `P_5` or `1 ⊕ P_5`!
- **Strict Linear `3-CNF` Reduction:** Exact `15`-clause strict `3-CNF` Tseitin gadget for `y = P_5(x_1..x_5)` verified **`64/64` exact** (`15 · m = O(n)` clauses for `m = O(n)` outputs).

### Obstruction 2 (Kills `Y` Constructively!): `O(n)`-Time Exact Inversion of a `99.61%` `P_5` Stretching `5`-Local Map (`200/200` Exact!)
Constructed an explicit stretching `5`-local map `G_inv: {0, 1}^n → {0, 1}^{2n}` (`n = 64, 128, 256, 512`) where **`2n - 4` of the `2n` outputs (`96.88% → 99.61%`!)** apply the **EXACT Goldreich `P_5` predicate** (`r = 2, AI = 2`), including `n` outputs evaluated on uniformly random `5`-tuples (expander stretch!):
- Verified **`200/200` (`50/50` each) EXACT secret recovery** (`x_rec == x_true` plus verification of all `n` expander `P_5` outputs) in **`7.81 n` to `7.98 n` strictly linear bit-ops** (`500..4,084` ops)!
- **Conclusion:** Local predicate resiliency `r = 2` and algebraic immunity `AI = 2` CANNOT by themselves force superlinear inversion time!

### Obstruction 3 (`Algorithmica` / `OWF` Conjecturality)
On random non-peelable expander hypergraphs, EVERY unconditional lower bound for Goldreich's `P_5` PRG (`Applebaum–Lovett 2016`, `KMOW STOC 2017`) applies ONLY to restricted models (`SoS`, `Resolution`, `AC^0`, low-degree polynomials). Unconditional `OWF`/`PRG` security strictly implies **`P ≠ NP`** (`OWF ⇒ P ≠ NP`), so assuming Goldreich's `P_5` cannot be inverted in `O(n)` is **strictly stronger than `P ≠ NP`** (circular!), and fails cleanly in Impagliazzo's `Algorithmica` (`O_lin`).

---

## 4. Conclusion & Next Milestone Cycle (`Milestone Cycle #80`: `H25` + `46/46` Pure Lean 4 Theorems!)

- **Verdict on `H24` (`Chain 133`):** **CLEANLY FALSIFIED (Link `Y` killed constructively & structurally!).**
- **Next Milestone Cycle (Milestone Cycle #80 — `135` Chains Audited + `46/46` Frontier Pure Lean 4.19.0 Core Theorems!):**
  - **`H25` (`Chain 134`):** **Polytope Extended Formulations (`Yannakakis 1991` + `Fiorini et al. STOC 2012` `2^{Ω(n)}` `LP` LB + `Rothvoss STOC 2014` `Matching` LB + `LRS STOC 2015` `SDP` LB)** vs `3-SAT ∈ DTIME_RAM(O(n))`!
  - **`Core-H5` (`Chain 135`):** Pure Lean 4.19.0 core kernel verification of **`h22_semantic_3cnf_identity_matrix`** & **`h23_osss_linear_query_ceiling`** (or **`h23_rmaj3_monotone_exact_size`**) in `DominoMinCutObstructions.lean` (**`46/46` frontier theorems!**)!
