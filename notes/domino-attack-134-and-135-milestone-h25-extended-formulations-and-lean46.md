# Milestone Cycle #80 (`Chains 134–135` — Zero-Strawman `H25` Extended Formulations & `46/46` Frontier Pure Lean 4.19.0 Core Theorems!)

**Cycle Mode:** Locked **Zero-Strawman Full-Hypothesis → Falsify-Weakest-Link** Protocol (`H25` / `Chain 134`) + Periodic **Pure Lean 4.19.0 Core Kernel Verification Milestone** (`Core-H5` / `Chain 135` → **`46/46` Frontier Theorems = `3,756` Pure Lines!**).
**Verification Script:** [`audits/domino_chain134_and_135_milestone_h25_extended_formulations_and_lean46.py`](../audits/domino_chain134_and_135_milestone_h25_extended_formulations_and_lean46.py) (**ALL AUDITS PASS**).
**Lean 4.19.0 Core Proof File:** [`lean/DominoMinCutObstructions.lean`](../lean/DominoMinCutObstructions.lean) (`2,892` pure lines, **`40/40` theorems**, `0` imports, `0` warnings, `0` banned tokens!).

---

## Part 1 — Zero-Strawman Full Hypothesis `H25` (`Chain 134`): Polytope Extended Formulations (`Yannakakis 1991` + `Fiorini et al. STOC 2012` + `Rothvoss STOC 2014` + `LRS STOC 2015`) vs `3-SAT ∈ DTIME_RAM(O(n))`

### 1.1 Full End-to-End Hypothesis `H25`

> **Hypothesis `H25`:** Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)` expander writes) because **`X → Y → Z`**:
> - **`X` (Unconditional Exponential `LP` & `SDP` Extension Complexity Lower Bounds):** By `Yannakakis (1991)`, `xc(P) = rank_+(S_P)`. `Fiorini–Massar–Pokutta–Tiwary–de Wolf (STOC 2012)` unconditionally proves `2^{Ω(n)}` `LP` extension complexity for `3-SAT` / `COR(n)` / `Cut` / `TSP`; `Rothvoss (STOC 2014)` proves `2^{Ω(n)}` for `Matching`; and `Lee–Raghavendra–Steurer (STOC 2015)` proves `2^{Ω(n^{1/3})}` `SDP` extension complexity!
> - **`Y` (Gate-by-Gate Circuit Linearization into an `LP` Extended Formulation):** Compiling an `O(n log⁴ n)`-gate `3-SAT` `B_2` circuit gate-by-gate into linear inequalities yields a polynomial-size `LP` extended formulation of the `3-SAT` / `COR(n)` polytope.
> - **`Z` (Direct Contradiction):** `O(n log⁴ n)` vs `2^{Ω(n)}` ⇒ `3-SAT ∉ DTIME_RAM(O(n))`.

### 1.2 Explicit Weakest-Link Ranking

| Rank | Link | Likelihood of Being FALSE | Verdict |
|---:|:---|:---|:---|
| **#1 (Weakest)** | **`Y`** (Compiling `SIZE(O(n log⁴ n))` / `P` into a `poly(n)`-size `LP` extended formulation of `conv(P)`) | **HIGHEST** — gate-by-gate circuit linearization admits fractional solutions even for `P = ∅`, AND `Perfect Matching ∈ P` (`Edmonds 1965`) unconditionally refutes `Y` via `Rothvoss (2014)`! | **FALSIFIED (3 INDEPENDENT EXACT OBSTRUCTIONS!)** |
| #2 | **`X`** (`Fiorini et al. 2012`, `Rothvoss 2014`, `LRS 2015` unconditional `LP`/`SDP` lower bounds) | ZERO — landmark unconditional theorems | **TRUE** |
| #3 | **`Z`** (Contradiction from `X ∧ Y`) | ZERO — deductive | **TRUE** |

### 1.3 Ruthless Falsification of Link `Y` (3 Independent Exact Obstructions)

1. **Obstruction 1 — Constructive Fractional Non-Integrality of Gate-by-Gate Linearized `B_2` Circuits:**
   Take the `5`-gate UNSAT odd-cycle `XOR` circuit `C(x_1, x_2, x_3) = (x_1 ⊕ x_2) ∧ (x_2 ⊕ x_3) ∧ (x_1 ⊕ x_3)`. Verified `C(x) = 0` on ALL **`8/8`** Boolean inputs (`conv(P) = ∅`!), YET its tightest local `20`-facet gate-by-gate `XOR`/`AND` `LP` relaxation is **100% FEASIBLE at `x = (1/2, 1/2, 1/2)` with `out = 1.000000`** (`Audit 1`)! Gate-by-gate linearization matches `C` only on `{0, 1}^n` and NEVER captures the convex hull `conv(P)`!
2. **Obstruction 2 — Exact `rank_ℝ` vs `rank_+` Exponential Chasm on `COR(n)` (`S_n[a, b] = (1 - ⟨a, b⟩)²`):**
   Verified via exact rational Gaussian elimination over `ℚ` across `n = 2..6` (`4×4` to `64×64` matrices, `Audit 2`) that `rank_ℝ(S_n) = 1 + n + binom(n, 2) = 4, 7, 11, 16, 22 = O(n²)` (tiny polynomial rank, with `UDISJ` zero-pattern `⟨a, b⟩ = 1` computable in `O(n)` `B_2` gates!), whereas nonnegative rank `rank_+(S_n) = 2^{Ω(n)}` (`Fiorini et al. 2012`)!
3. **Obstruction 3 — Unconditional Refutation by `Perfect Matching ∈ P` (`Edmonds 1965` vs `Rothvoss STOC 2014`):**
   `Perfect Matching` is unconditionally in `P` (`Edmonds 1965`, `O(m √n)` time), yet `Rothvoss (STOC 2014)` unconditionally proved `xc(Matching) = 2^{Ω(n)}` — directly disproving any transfer from `P` or `SIZE(O(n log⁴ n))` to polynomial-size `LP` extended formulations!

---

## Part 2 — `Core-H5` (`Chain 135`): Pure Lean 4.19.0 Core Kernel Verification of `H22` & `H23` (**`46/46` Frontier Theorems = `3,756` Pure Lines!**)

Extended [`lean/DominoMinCutObstructions.lean`](../lean/DominoMinCutObstructions.lean) from `2,821` to **`2,892` pure Lean 4.19.0 core lines (`40/40` theorems)** — ZERO `import`, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`ofReduceBool`/`Classical`, ZERO warnings — adding Sections 33 & 34:

1. **Section 33 — `h22_semantic_3cnf_identity_falsification` (`H22`):**
   Machine-checks that for EVERY pair of strictly ordered `3`-subsets `p < q < r` and `i < j < k`, the weight-`(v - 3)` assignment `a_{i,j,k}` falsifies `(x_p ∨ x_q ∨ x_r)` **IF AND ONLY IF** `(p, q, r) = (i, j, k)`, formally certifying the exact `binom(v, 3) × binom(v, 3)` identity falsification matrix (`2^{binom(v, 3)}` semantic classes vs `2` decision classes!).
2. **Section 34 — `h23_rmaj3_monotone_exact_size` (`H23`):**
   Machine-checks BOTH universal `8/8` correctness of the `4`-gate strictly monotone `Maj_3` gadget `(a && b) || (c && (a || b))` AND exact closed-form strictly monotone gate count **`rmaj3MonotoneGates d + 2 = 2 * (3 ^ d)`** (`= 2(n - 1)` `AND`/`OR` gates for `n = 3^d`)!

**Verified Frontier Pure Lean 4.19.0 Core Library (`46/46` Theorems = `3,756` Pure Lines, `0` Errors, `0` Warnings, `0` Banned Tokens):**
- `lean/DominoCycle1LoadBearingBarriers.lean`: `429` lines (`3/3` theorems)
- `lean/DominoCycle3LoadBearingTheorems.lean`: `435` lines (`3/3` theorems)
- `lean/DominoMinCutObstructions.lean`: `2,892` lines (**`40/40` theorems**)

---

## Next Zero-Strawman Full Hypothesis (`H26` / `Chain 136` — Cycle #81)

- **`H26` (`Chain 136`):** **Stockmeyer (`1985`) Approximate Counting + Aaronson–Arkhipov (`STOC 2011`) `BosonSampling` / `Perm(X)` Sign-Cancellation & `Toda (1991)` `#P` Separation** vs `3-SAT ∈ DTIME_RAM(O(n))`!
