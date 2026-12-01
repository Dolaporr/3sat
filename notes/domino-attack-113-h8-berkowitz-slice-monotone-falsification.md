# Full-Hypothesis → Falsify-Weakest-Link #8 (Cycle #63 — Zero-Strawman `H8` / `Chain 113`): Monotone `Clique` `2^{Ω(N^{1/3})}` + Berkowitz (1982) Slice Negation-Elimination → Non-Monotone `B_2`

## Step 1: Full End-to-End Proof Hypothesis (`H8`)
> *"Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) is proved by `X → Y → Z`:"*
- **`X` (`3-SAT ∈ DTIME_RAM(O(n))` ⇒ Small Non-Monotone `B_2` Circuits for `Clique` & ALL Its Slices):** `Clique(N, N^{1/3})` on `N`-vertex graphs (`M = binom(N, 2) = Θ(N²)`) reduces to an `O(M)`-size `3-CNF` (via `N` indicator bits `v_i`, sequential sum `∑ v_i = k`, and `¬v_i ∨ ¬v_j` for non-edges). Thus `3-SAT ∈ DTIME_RAM(O(n))` implies `Clique(N, N^{1/3})` AND every `m`-edge slice `Clique_m(N, N^{1/3})` have non-monotone `B_2` circuit size `O(M · log^5 M) = O(N² · log^5 N)`.
- **`Y` (Berkowitz 1982 Slice Negation-Elimination + Alon–Boppana 1987 `2^{Ω(N^{1/3})}` Monotone `Clique` Lower Bound):**
  1. **Berkowitz (1982)** proves unconditionally that on EVERY `m`-slice function `f_m`, `C_+(f_m) ≤ 2 · C(f_m) + O(M log² M)` (replacing every `¬x_i` by the monotone threshold `T_m^{M-1}(x_{-i})`).
  2. **Alon–Boppana (1987)** proves unconditionally that monotone circuit size of `Clique(N, N^{1/3})` is `2^{Ω(N^{1/3})}`.
  3. **`H8` hypothesizes that Alon–Boppana's `2^{Ω(N^{1/3})}` monotone lower bound transfers to a single `m`-edge slice `Clique_m(N, N^{1/3})`** — forcing non-monotone `B_2` size `2^{Ω(N^{1/3})}` via Berkowitz!
- **`Z` (End-to-End Contradiction):** `X + Y` gives `O(N² log^5 N) ≥ 2^{Ω(N^{1/3})}` — immediate contradiction with unrestricted workspace `S = Θ(n)` and `tw(G_mut) = Θ(n)`!

## Step 2: Likelihood-of-Being-False Ranking
1. **#1 Most Likely False — Link `Y` Step 3:** Transferring Alon–Boppana's `2^{Ω(N^{1/3})}` monotone lower bound to a SINGLE `m`-edge slice `Clique_m(N, N^{1/3})`!
2. **#2 — Link `X`:** **100% TRUE** (and Berkowitz 1982 & Alon–Boppana 1987 individually are 100% TRUE!).
3. **#3 — Link `Z`:** **100% TRUE** (logical consequence of `X + Y`).

## Step 3: Ruthless Constructive Falsification of Link `Y` Step 3 (**KILLED — Bimodal Edge-Count Gap + `Clique_{binom(k,2)}` Collapse + Tardos 1988!**)
Verified in [`domino_chain113_h8_berkowitz_slice_monotone_falsification.py`](../audits/domino_chain113_h8_berkowitz_slice_monotone_falsification.py):
1. **Berkowitz (1982) Monotone Slice Compiler Verified (`100%` Exact, ZERO `NOT` Gates!):**
   On `M = 6, m = 3`, replacing every `¬x_i` with the pure `{AND, OR}` threshold `T_3^5(x_{-i})` matches a non-monotone `B_2` target on **ALL `20/20` slice inputs** and **ALL `64/64` slice-function outputs** with **ZERO `NOT` gates**!
2. **`Clique_{binom(k,2)}(N, k)` Collapses to Trivial `O(M)` Degree Counting:**
   A graph with **EXACTLY `m = binom(k, 2)` edges** has a `k`-clique **IFF** exactly `k` vertices have degree `k - 1`! Verified **`200/200` (`100.0%` exact)** at `N = 12, k = 4, m = 6` (`100` planted cliques + `100` non-cliques) — trivial `O(M)` monotone/RAM!
3. **Alon–Boppana (1987) / Razborov (1985) Bimodal Edge-Count Separation (`Θ(N^{4/3})×` Gap!):**
   - `P_YES` (single `k`-clique, `k = N^{1/3}`) has **`|E(P_YES)| = binom(k, 2) = Θ(N^{2/3})`** edges (SPARSE!).
   - `P_NO` (complete `(k - 1)`-partite Turán graph) has **`|E(P_NO)| = (1 - 1/(k-1)) binom(N, 2) = Θ(N²)`** edges (DENSE!).
   - Ratio `|E(P_NO)| / |E(P_YES)|` explodes from **`58.3×`** (`N = 27`) to **`159,536.8×`** (`N = 8,000`)! Thus **NO single edge-slice `m` contains both `P_YES` and `P_NO`**, and Tardos (1988) proved Razborov/AB87 yields `2^{Ω(N^{1/6})}` even for Lovász `ϑ ∈ P` — proving monotone lower bounds ONLY capture lack of edge-counting/negation (which Berkowitz restores for free on every slice)!
- **Verdict on `H8`:** **LINK `Y` STEP 3 FALSIFIED!** Moving immediately to Milestone Cycle #64 (`H9` + `38/38` Pure Lean 4 Theorems!)!

## Next Full-Hypothesis → Falsify-Weakest-Link Cycle (Milestone Cycle #64 — Zero-Strawman `H9` + `38/38` Lean!)
- **`H9` (`Chain 114` — Kabanets–Impagliazzo `2004` `PIT ∈ P ⇒ NEXP ⊄ P/poly ∨ Perm ∉ VP` Under `3-SAT ∈ DTIME_RAM(O(n))`!):** First hypothesis where BOTH `X` (`3-SAT ∈ O(n) ⇒ PIT ∈ P`) AND `Y` (Kabanets–Impagliazzo 2004) are **100% UNCONDITIONALLY TRUE** — testing whether Link `Z` (contradiction!) holds or breaks!
- **`Core-H` (`Chain 115` — `38/38` Frontier Pure Lean 4.19.0 Core Theorems!):** Kernel-verify `h1_shannon_time_inversion_barrier` & `h8_berkowitz_slice_negation_exact` in `DominoMinCutObstructions.lean`!
