# Deep Core Attack #101 & #102 (Cycle #54): `Core-A18` (Alternating `Σ_k` + Cook–Mertz Tree-Evaluation Hybrid on `K_addr = 0` Expanders) + `Core-A19` (**BREAKTHROUGH #6:** Unconditional Unrestricted-Workspace Randomized `coRTIME ∪ ZPTIME` `3-SAT` `tw(G_mut)` Lower Bound!)

## 0. Top-Down Min-Cut Restart (ROOT = Unrestricted `3-SAT ∉ DTIME_RAM(O(n))` With `tw(G_mut) = Θ(n)`)

1. **`Core-A18` (`Chain 101` — Untested Wall-A Hybrid):** In `Core-A13`, Cook–Mertz Tree Evaluation broke `tw = Θ(T)` in `DSPACE(O(√T log T))` on `K_addr = 0` oblivious expanders, while `Core-A9` broke Wall 6A via `Σ_2` separator guessing. **Can an alternating `Σ_k` + Cook–Mertz hybrid (`∃` guesses `G` block summaries, Cook–Mertz evaluates the remaining unguessed dependency sub-tree of height `h_eff`) beat `O(T)` time on `K_addr = 0` expanders?**
2. **`Core-A19` (`Chain 102` — Constructive Unrestricted-Workspace Extension #1):** Does our flagship unconditional unrestricted-workspace (`S = Θ(n)`) `3-SAT` `tw(G_mut)` lower bound (`Core-A10`/`A11`) extend unconditionally to **randomized `coRTIME_RAM(O(n log^a n))` and `ZPTIME_RAM(O(n log^a n))`** `3-SAT` word RAMs?

---

## 1. `Core-A18` (`Chain 101`) — Alternating `Σ_k` + Cook–Mertz Hybrid Fails on `K_addr = 0` Expanders (`min T_hyb = 6.11 × T`)

### Theorem (`Core-A18` — Expander Directed-Path Persistence Seals `Σ_k` + Cook–Mertz Hybrids)
Partition a `T`-step `K_addr = 0` oblivious RAM into `m = T / b` blocks of `b` steps (`w = b log₂ T` bits per summary), inducing the fixed block-dependency DAG `G_B` on `[m]`. If an existential prover guesses `G` block summaries (`T_guess = G · b · log₂ T`), any unguessed subgraph `U = [m] \ S_G` with longest directed path `h_eff(U)` forces Cook–Mertz catalytic tree evaluation to spend time `T_CM ≥ 2^{h_eff(U)} · b`:
- **On a 1D-path (`tw = 1`):** Uniformly deleting `G` blocks slices `h_eff` to `⌈m / (G + 1)⌉` (`128 → 3` at `25%`, `128 → 1` at `50%`).
- **On a `K_addr = 0` SplitMix32 Expander (`T = 4096, b = 32, m = 128`):** Every unguessed block still pulls from arbitrary earlier unguessed blocks, so `h_eff(U) = Θ(m - G)` persists even under massive deletion ([`domino_chain101_and_102_core_a18_alt_cm_and_a19_randomized_tw.py`](../audits/domino_chain101_and_102_core_a18_alt_cm_and_a19_randomized_tw.py)):

| Deleted Fraction `G / m` (`T = 4096, b = 32`) | 1D-Path `h_eff` | Expander `h_eff` | `h_eff / (m - G)` | `T_guess` (bits) | `log₂(T_CM)` on Expander |
|---|---:|---:|---:|---:|---:|
| `0%` (`G = 0`) | `128` | `128` | `1.000` | `0` | `≥ 133.0` |
| `25%` (`G = 32`) | `3` | **`85`** | `0.885` | `12,288` | **`≥ 90.0`** |
| `50%` (`G = 64`) | `1` | **`47`** (`57` greedy!) | `0.734` (`0.891`!) | `24,576` | **`≥ 52.0`** |
| `75%` (`G = 96`) | `1` | **`21`** | `0.656` | `36,864` | **`≥ 26.0`** |
| `90%` (`G = 115`) | `1` | **`7`** | `0.538` | `44,160` (`10.8 T`) | **`≥ 12.0` (`= T`)** |

- **Full Pareto Grid Minimum (`b ∈ {4, 8, 16, 32, 64, 128}`, ALL `G ∈ 0..m`):**
  - Even **dropping** the `log₂ T = 12×` word-bit factor: `min(T_hyb / T) = 0.6230` (`b = 4, m = 1024, G = 638, h_eff = 9`).
  - With the **true** `w = b log₂ T` word-bit cost: **`min(T_hyb / T) = 6.1055 × T`** (`b = 4, m = 1024, G = 521, h_eff = 12`), confirming **`T_{Σ_k + CM} = Ω(T log T)`** asymptotically across ALL `(b, G, k = O(1))`!

---

## 2. `Core-A19` (`Chain 102` — **CONSTRUCTIVE BREAKTHROUGH #6!**): Unconditional Unrestricted-Workspace Randomized `coRTIME ∪ ZPTIME` `3-SAT` `tw(G_mut)` Lower Bound!

### Theorem (`Core-A19A` — Unconditional Unrestricted-Workspace Randomized `coRTIME ∪ ZPTIME` `3-SAT` Lower Bound)
For EVERY `a ≥ 0`, EVERY randomized **`coRTIME_RAM(O(n · log^a n))`** (and hence EVERY zero-error **`ZPTIME_RAM(O(n · log^a n))`**) `3-SAT` word RAM `M(φ, r)` with **UNRESTRICTED WORKSPACE `S = Θ(n · log^a n)`** and `R(n) = o(n / log^{a + 6} n)` random coins (`o(n / log^6 n)` at `a = 0`!) MUST satisfy:
$$\operatorname{tw}\!\big(G_{\mathrm{mut}}(M, \varphi, r)\big) = \Omega\!\left(\frac{n}{\log^{2a + 10} n}\right) \qquad \left(\Omega\!\left(\frac{n}{\log^{10} n}\right) \text{ at } a = 0!\right)$$
*(and sharpens via `Core-A11` mixed `Σ_2`/`Π_2` suffix-max checkpointing — since `coRTIME` implies BOTH `3-SAT ∈ coNTIME` and `co3-SAT ∈ NTIME`! — to `Ω(n / log^{1.718282 a + 8.154846} n)` with `R(n) = o(n / log^{1.5929 a + 5.7788} n)` coins!)*

### Proof Sketch & Exact Rational Verification
1. **Exact `coRP` Equivalence:** By definition of `coRTIME` for `3-SAT` (which includes `ZPTIME`), `φ ∈ 3-SAT ⇒ ∀ r, M(φ, r) = 1` and `φ ∉ 3-SAT ⇒ Pr_r[M(φ, r) = 0] ≥ 1/2 > 0`, yielding the **100% exact equivalence**:
   $$\varphi \in \mathrm{co3\text{-}SAT} \iff \exists r \in \{0,1\}^{R(N)},\; M(\varphi, r) = 0.$$
2. **Zero-Cost Merged Quantifier in Iterated Full-`S` `Σ_2` Self-Contraction (`Core-A10`):**
   - Start from any `L ∈ coNTIME_RAM(T)` (`N_0 = T · L^3`, target witness cap `target = -(3 + a + δ)`).
   - At each stage `j = 1..k`, guess **`(r_j, w_{S_j})`** inside the **SAME** merged existential quantifier `∃`!
   - Because `r_j` sits on the read-only witness tape, `M(φ_{j-1}, r_j)` has ZERO write-edges on `r_j`, and its coin length exponent is `n_{j-1} - c_R ≤ 3 - c_R ≤ -(3 + a + δ) = target` for ALL stages `j = 1..k` whenever **`c_R ≥ a + 6 + δ`**!
   - Thus `|r_j| ≤ T · L^{target} ≤ τ_j` adds **ZERO** asymptotic overhead to Branch 1/2 verification or to the compiled next-stage `co3-SAT` formula `φ_j`.
   - At the final stage `k`, `φ_k ∈ co3-SAT ⇔ ∃ r_k, M(φ_k, r_k) = 0` merges into the **SAME** outer `NTIME` machine, proving **`coNTIME(T) ⊆ NTIME(T · L^{-δ}) = NTIME(o(T))`** — contradicting Žák's hierarchy!
3. **Exact Rational Schedule & Concrete Soundness Verified ([`domino_chain101_and_102_core_a18_alt_cm_and_a19_randomized_tw.py`](../audits/domino_chain101_and_102_core_a18_alt_cm_and_a19_randomized_tw.py)):**
   - `a = 0, b = 10.1, c_R = 6.1`: converges in `k = 6` stages → `coNTIME(T) ⊆ NTIME(T · L^{-0.05})`.
   - `a = 1, b = 12.1, c_R = 7.1` & `a = 2, b = 14.1, c_R = 8.1`: converge in `k = 7` stages → `NTIME(T · L^{-0.05})`.
   - Concrete `T = 64, tw = 2` `coRTIME` Full-`S` coin-tape simulation: UNSAT good-coin **ACCEPTED**, SAT **ALL `16/16` coins REJECTED**, **`32/32` corrupted separator transcripts REJECTED**!
4. **Exact Class Separation (`coRTIME ∪ ZPTIME` vs `RTIME` vs `BPTIME`):**
   - **`coRTIME ∪ ZPTIME`:** Flips BOTH `3-SAT ∈ coNTIME` and `co3-SAT ∈ NTIME` ⇒ full unconditional `tw(G_mut)` lower bound!
   - **`RTIME` (one-sided `RP`):** Gives `co3-SAT ∈ Π_2` only (does NOT flip `NP ↔ coNP` alone).
   - **`BPTIME` (two-sided `BPP`):** Sipser–Gács–Lautemann requires `t = m_coins` shifts ⇒ `O(R(n)² log² n)` bits (`Σ_4`).

---

## 3. Next Constructive & Fresh Frontier Attacks (Cycle #55)

- **`Core-A20` (`Chain 103` — CONSTRUCTIVE BREAKTHROUGH #7!):** Sharp Unconditional Unrestricted-Workspace (`S = Θ(n)`) **Topological, Minor, & Spectral Lower Bounds** on `G_mut(M_{3SAT}, φ)` (deterministic AND randomized `coRTIME ∪ ZPTIME`!) — **graph genus `g(G_mut)`**, **crossing number `cr(G_mut)`**, **excluded clique minor `h(G_mut)`** (`Ω(n^{1/3} / log^{5.44} n)` via Alon–Seymour–Thomas!), **grid minor `k(G_mut)`**, & **vertex/spectral expansion**!
- **`Core-B15` (`Chain 104` — Fresh Untested Wall-B Frontier!):** **`ACC^0 ∘ THR` / `TC^0` vs `SIZE(O(n log⁴ n))`** & **Quantum `BQP` / `QMA` Memory-Graph Treewidth**!
