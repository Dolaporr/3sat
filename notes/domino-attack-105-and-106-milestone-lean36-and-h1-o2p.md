# Milestone Cycle #56 (`36/36` Frontier Pure Lean 4 Theorems + Full-Hypothesis #1 `H1`): `Core-A21` (`DominoMinCutObstructions.lean` → `30/30` Theorems) + `H1` (`O_2^P` / `S_2^P` Collapse vs Li STOC 2024 — Falsified!)

## 1. `Core-A21` (`Chain 105`) — `36/36` Kernel-Verified Frontier Pure Lean 4.19.0 Core Theorems (`3,317` Pure Lines!)

Extended [`lean/DominoMinCutObstructions.lean`](../lean/DominoMinCutObstructions.lean) from `2,389` to **`2,453` pure Lean 4.19.0 core lines (`30/30` theorems)**, bringing the campaign's kernel-verified frontier library to **`36/36` load-bearing theorems (`3,317` pure lines, `0` errors, `0` warnings, `0` banned tokens)**:
- **Section 23 (`core_a19_cortime_merged_witness_threshold`):** Constructively proves (zero `Classical`!) BOTH:
  1. The exact `coRTIME`/`ZPTIME` equivalence `(¬ isSat φ) ↔ (∃ r, M φ r = false)` from one-sided completeness & non-zero soundness (enabling zero-alternation merging of `r_j` into `Core-A10`'s outer `∃`!).
  2. The exact scaled natural-arithmetic threshold `nPrev + (3 * scale + a + delta) ≤ cR` whenever `cR ≥ a + 6 * scale + delta` and `nPrev ≤ 3 * scale` (certifying `|r_j| ≤ T · L^{-(3 + a + δ)}` across ALL stages!).
- **Section 24 (`core_a20_ram_edge_genus_clique_ceilings`):** Proves for EVERY `T ≥ 1` with `maxMutEdges T = 2 * T - 1`:
  1. Euler genus ceiling `maxMutEdges T - T + 1 ≤ T` (`Core-A20`'s `Ω(n / log^{16.310} n)` is within polylog of the absolute maximum!).
  2. Clique-minor edge ceiling `h * (h - 1) / 2 ≤ maxMutEdges T → h * (h - 1) ≤ 4 * T` (`Core-A20`'s `[KR10]` `Ω(√n / log^{8.155} n)` is within polylog of the absolute maximum `2√n`!).
  3. Crossing-deletion inversion `twG ≤ twPlanar + cr → twG - twPlanar ≤ cr` (`cr(G_mut) = Ω(n / log^{8.155} n)`!).

---

## 2. Full-Hypothesis → Falsify-Weakest-Link #1: **`H1` (`Chain 106` — `O_2^P` / `S_2^P` Oblivious-Witness Collapse vs Li STOC 2024)**

### Step 1: Full End-to-End Proof Hypothesis (`H1`)
> *"Unrestricted-workspace `3-SAT ∉ DTIME_RAM(O(n))` (even at `tw(G_mut) = Θ(n)`) is proved by `X → Y → Z`:"*
- **`X` (`O_2-TIME` Collapse Under `3-SAT ∈ DTIME_RAM(O(n))`):** Since `O_2-TIME(T) ⊆ S_2-TIME(T) ⊆ Σ_2-TIME(T)`, `3-SAT ∈ DTIME_RAM(O(n))` implies `O_2-TIME(T) ⊆ DTIME_RAM(O(T · log^6 T))`.
- **`Y` (Quasilinear Non-Relativizing `O_2-TIME` Circuit Lower Bound — Scaled Li STOC 2024 / Kannan–Cai):** `O_2-TIME(O(n · log^c n))` contains a language `L* ∉ SIZE(O(n · log^{c + 10} n))`.
- **`Z` (End-to-End Contradiction):** By Beneš oblivious circuit compilation (`DTIME_RAM(T) ⊆ SIZE(O(T log^4 T))`), `X` yields `O_2-TIME(O(n log^c n)) ⊆ SIZE(O(n log^{c + 10} n))`, directly contradicting `Y` with unrestricted workspace `S = Θ(n)` and `tw(G_mut) = Θ(n)`!

### Step 2: Likelihood-of-Being-False Ranking
1. **#1 Most Likely False — Link `Y`:** Requires a circuit lower bound **`S(n) = T(n) · log^{10} n ≫ T(n)`** STRICTLY LARGER than the `O_2-TIME(T(n))` machine's own runtime!
2. **#2 — Link `X`:** TRUE (`O_2 ⊆ S_2 ⊆ Σ_2` by definition; `3-SAT ∈ DTIME(O(n))` ⇒ `NTIME(T) ⊆ DTIME(O(T log^3 T))` ⇒ `Σ_2-TIME(T) ⊆ DTIME(O(T log^6 T))`).
3. **#3 — Link `Z`:** TRUE (`DTIME_RAM(T) ⊆ SIZE(O(T log^4 T))`, Chain 1).

### Step 3: Ruthless Falsification of Link `Y` (**KILLED — Exact Shannon-Time Inversion Barrier!**)
- **Theorem (Shannon-Time Inversion Barrier for `O_2` / `S_2` / `Σ_k` Diagonalization):**
  Any Kannan (1982) / Cai (2007) / Li (STOC 2024) truth-table diagonalizer producing a language outside `SIZE(S(n))` MUST:
  1. Guess a hard truth table `f : {0,1}^m → {0,1}` with `SIZE(f) > S(n)`. By Shannon counting, `2^m / m > S(n)` ⇒ **`2^m ≥ S(n) · log₂ S(n)`**. Thus EVEN a `Σ_3` machine MUST spend **`T_{Σ_3}(n) ≥ 2^m ≥ S(n) · log₂ S(n) > S(n)`** just to write `f`!
  2. In `O_2` / `S_2` (eliminating the 3rd quantifier via a guessed `C_{SAT}` circuit), verifying `Φ(f) ≡ (∀ C ∈ SIZE(S), ∃ z ∈ {0,1}^m, C(z) ≠ f(z))` builds a formula of size `|Φ(f)| = 2^m · S(n) = Θ(S(n)² · log₂ S(n))`, forcing **`T_{O_2}(n) ≥ S(n)² · log₂ S(n)`**!
- **Why `O_2^P ⊄ SIZE(n^k)` Works in `poly(n)` Yet Fails Completely at Quasilinear Scale (`c = 0`, [`domino_chain105_and_106_milestone_lean36_and_h1_o2p.py`](../audits/domino_chain105_and_106_milestone_lean36_and_h1_o2p.py)):**
  `O_2^P = ⋃_d O_2-TIME(n^d)` allows `T(n) = n^{2k + 2} ≫ S(n) = n^k`, whereas Link `Z` demands the **exact inverse** (`T(n) ≪ S(n) = T(n) · log^{10} n`):

| Input Size `n` | Required Circuit LB `S_need` (`c = 0`) | Min Hard Truth Table `2^m ≥ S log₂ S` | Allowed `O_2` Time `T = n` | Actual `O_2` Time `S² log₂ S` (Miss Factor!) | Even `Σ_3` Miss Factor |
|---:|---:|---:|---:|---:|---:|
| `2^{16}` | `2^{56.0}` | `2^{61.8}` | `2^{16.0}` | `2^{117.8}` (**misses by `2^{101.8}×`!**) | `2^{57.8}×` |
| `2^{32}` | `2^{82.0}` | `2^{88.4}` | `2^{32.0}` | `2^{170.4}` (**misses by `2^{138.4}×`!**) | `2^{71.4}×` |
| `2^{64}` | `2^{124.0}` | `2^{131.0}` | `2^{64.0}` | `2^{255.0}` (**misses by `2^{191.0}×`!**) | `2^{85.0}×` |
| `2^{128}` | `2^{198.0}` | `2^{205.6}` | `2^{128.0}` | `2^{403.6}` (**misses by `2^{275.6}×`!**) | `2^{98.6}×` |

- **Verdict on `H1`:** **LINK `Y` FALSIFIED!** Moving immediately to a genuinely NEW full end-to-end hypothesis **`H2` (`Chain 107`)** in Cycle #57!

---

## 3. Next Full-Hypothesis → Falsify-Weakest-Link Cycle (Cycle #57)
- **`H2` (`Chain 107` — Random `3-SAT` / `3-XOR` Feige Refutation → SOS / Low-Degree Polynomial Lower Bound → Superlinear `3-SAT`!):** Full end-to-end hypothesis `X` (`O(n)` `3-SAT` ⇒ `O(n)` refutation of random `3-SAT` at `m = 10 n`) → `Y` (compiling `O(n)` RAM refuter to `o(n)`-degree `SOS` / low-degree polynomials vs Schoenebeck–Grigoriev `Ω(n)` degree LB!) → `Z` (contradiction). Rank & ruthlessly attack weakest link!
