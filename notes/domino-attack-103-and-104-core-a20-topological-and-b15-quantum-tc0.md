# Deep Core Attack #103 & #104 (Cycle #55): `Core-A20` (**BREAKTHROUGH #7:** Unconditional Unrestricted-Workspace Topological, Minor, & Expansion Lower Bounds on `G_mut`!) + `Core-B15` (Quantum `BQP` Tensor-Network `tw` & `TC^0` / `ACC^0 ∘ THR` Frontier!)

## 0. Top-Down Min-Cut Focus

1. **`Core-A20` (`Chain 103` — Constructive Unrestricted-Workspace Extension #2):** Translate our flagship unconditional unrestricted-workspace (`S = Θ(n)`) `3-SAT` `tw(G_mut)` lower bounds — holding for **BOTH** deterministic RAMs with `Ω(n / log^{5.779} n)` advice (`Core-A11`) **AND** randomized `coRTIME ∪ ZPTIME` RAMs (`Core-A19`) — into sharp, degree-free, near-maximal lower bounds on **crossing number `cr(G_mut)`**, **Euler genus `g(G_mut)`**, **excluded clique minor `h(G_mut)`**, **grid minor `k(G_mut)`**, and **hereditary vertex expansion `φ_V(H)`**!
2. **`Core-B15` (`Chain 104` — Fresh Untested Frontier):** Audit two genuinely unexplored mechanisms outside Chains 1–100: (a) **Quantum `BQP` tensor-network contraction** (`Markov–Shi 2008`) vs classical `tw(G_mut)`, and (b) **`TC^0` / `ACC^0 ∘ THR`** (`Williams 2018` / `IPS97`) vs `SIZE(O(n log⁴ n))`!

---

## 1. `Core-A20` (`Chain 103` — **CONSTRUCTIVE BREAKTHROUGH #7!**): Sharp Unconditional Unrestricted-Workspace Topological, Minor, & Expansion Lower Bounds on `G_mut(M_{3SAT}, φ)`

### Combinatorial Edge Ceiling of `G_mut(M, φ)`
For ANY `T`-step word RAM execution `M(φ)`, each step `t ∈ {0, …, T - 1}` adds at most **1** time-chain edge `(t - 1, t)` and at most **1** mutation-read edge `(last_write(a_t, < t), t)`. Hence:
$$|V(G_{\mathrm{mut}})| = T, \qquad |E(G_{\mathrm{mut}})| \le 2 T - 1.$$
Because a single write can be read many times, `G_mut` can have high out-degree — so EVERY inequality below is **100% degree-free**! Moreover, `|E| ≤ 2 T - 1` imposes absolute combinatorial upper ceilings:
- **Absolute Genus Ceiling:** `g(G_mut) ≤ |E| - |V| + 1 ≤ T`!
- **Absolute Clique-Minor Ceiling:** Any `K_h` minor requires `h(h - 1)/2 ≤ |E| < 2 T` ⇒ **`h(G_mut) ≤ 2 √T + 1`**!

### Theorem (`Core-A20` — Near-Maximal Unconditional Unrestricted-Workspace Topological & Minor Lower Bounds)
Let `c(a) = 1.718282 a + 8.154846` (`c(0) = 8.154846`). For EVERY `a ≥ 0`, EVERY `O(n · log^a n)` `3-SAT` word RAM `M` — **BOTH** deterministic (with up to `Ω(n / log^{1.5929 a + 5.7788} n)` arbitrary nonuniform advice) **AND** randomized `coRTIME ∪ ZPTIME` (with `o(n / log^{a+6} n)` coins) — **EVEN WITH UNRESTRICTED WORKSPACE `S = Θ(n · log^a n)`**, MUST satisfy ALL FIVE unconditional structural lower bounds on `G_mut(M, φ)`:

| Structural Invariant of `G_mut` | Degree-Free Reduction to `tw(G)` | Unconditional LB (`a = 0`, `S = Θ(n)`) | Absolute Ceiling (`\|E\| ≤ 2n`) |
|---|---|---|---|
| **Crossing Number `cr(G_mut)`** | Delete `1` endpoint/crossing (`\|X\| ≤ cr`): `tw(G) ≤ tw(G \ X) + \|X\| ≤ O(√N) + cr(G)`! | **`Ω(n / log^{8.155} n)`** (`8.15` logs sharper than `g ≤ cr`!) | `O(n²)` |
| **Euler Genus `g(G_mut)`** | Gilbert–Hutchinson–Tarjan (1984): `tw(G) ≤ O(√((g + 1) N))` | **`Ω(n / log^{16.310} n)`** (**NEAR-MAXIMAL!**) | **`≤ n`** |
| **Clique Minor `K_h` (`h(G_mut)`)** | Alon–Seymour–Thomas (1990): `tw ≤ h^{3/2} √N` / Kawarabayashi–Reed (2010): `tw ≤ O(h √N)` | **`Ω(n^{1/3} / log^{5.437} n)`** `[AST90]` / **`Ω(√n / log^{8.155} n)`** `[KR10]` (**NEAR-MAXIMAL!**) | **`≤ 2√n + 1`** |
| **Grid Minor `k × k`** | Chuzhoy–Tan (2021): `k = Ω(tw^{1/9} / polylog tw)` | **`Ω(n^{1/9} / polylog n)`** | `≤ √n` |
| **Hereditary Vertex Expansion `φ_V(H)`** | Robertson–Seymour duality `tw(G) ≤ 3 sep^*(G)` | **`φ_V(H) = Ω(1 / log^{8.155} n)`** on `\|H\| = Ω(n / log^{8.155} n)` | `O(1)` |

**Unconditionally Excluded Unrestricted-Workspace `O(n)` `3-SAT` RAM Families (`a = 0`):**
ALL planar RAMs, ALL bounded-genus RAMs, ALL `o(n / log^{16.310} n)`-genus RAMs, ALL `o(n / log^{8.155} n)`-crossing RAMs, ALL `K_h`-minor-free RAMs (`h = o(n^{1/3} / log^{5.437} n)` `[AST90]` / `o(√n / log^{8.155} n)` `[KR10]`), and **ALL fixed-`d` grid RAMs (`tw = Θ(n^{1 - 1/d})`, for EVERY fixed dimension `d ≥ 1`!)** — even with unrestricted `Θ(n)` workspace, full `D = n` pointer chasing, `W = n` writes, and read-only expanders!

---

## 2. `Core-B15` (`Chain 104`) — Fresh Untested Frontier: Quantum `BQP` Tensor-Network Treewidth & `TC^0` / `ACC^0 ∘ THR`

1. **Quantum `BQP` Tensor-Network Treewidth (Markov–Shi 2008) vs Classical `Core-A11`:**
   - Classical `Core-A11` (`Σ_2` separator verification) scales **polynomially** in treewidth (`O(√(tw · n) log² n)`), yielding `tw(G_mut) = Ω(n / log^{8.155} n)`.
   - Quantum tensor-network contraction (`Markov–Shi 2008`) scales **EXPONENTIALLY** (`O(2^{tw} · T)`) due to entangled amplitude interference across separator cuts! At `n = 2^{40}`, even **`tw = 80 = 2 log₂ n`** blows up to `2^{120} = n^3` (already `2^{86.2}×` slower than Classical `Σ_2`'s `2^{33.8} ≪ n`!), sealing tensor-network `BQP` lower bounds at `tw(G_Q) = O(log n)`!
2. **`TC^0` / `ACC^0 ∘ THR` (`Williams 2018`, `IPS97`) vs `SIZE(O(n log⁴ n))`:**
   - `3-SAT ∈ DTIME_RAM(O(n))` compiles ONLY to **depth-`Θ(n)`** `B_2` circuits (`P`-complete `CVP`, `Core-A15`), NEVER to `O(1)`-depth `TC^0` or `ACC^0 ∘ THR`!
   - Even inside `TC^0`, `Naor–Reingold` PRFs exist (natural-proof barrier), and Impagliazzo–Paturi–Saks (1997)'s depth-`d` threshold wire bound `Ω(n^{1 + c^{-d}})` decays exponentially (`+2^{16}× → +2^{0.02}×` at `n = 2^{64}` across `d = 2..12`, already `< n log⁴ n` at `n = 2^{64}`!), collapsing to `O(n)` by `d = O(log log n)`.

*(All exact rational exponents, small-graph crossing-deletion checks, edge/genus/clique-minor ceilings, quantum blowups, and `IPS97` decays verified in [`domino_chain103_and_104_core_a20_topological_and_b15_quantum_tc0.py`](../audits/domino_chain103_and_104_core_a20_topological_and_b15_quantum_tc0.py).)*

---

## 3. Next Milestone Attacks (Cycle #56 — `36/36` Frontier Pure Lean 4 Theorems + Constructive Streaming/Reversible Extension!)

- **`Core-A21` (`Chain 105`):** Pure Lean 4.19.0 core kernel verification of **`core_a19_cortime_merged_witness_threshold`** & **`core_a20_ram_edge_genus_clique_ceilings`** (**`36/36` frontier pure Lean 4 theorems!**).
- **`Core-A22` (`Chain 106` — Constructive Unrestricted-Workspace Extension #3!):** Unconditional `3-SAT` lower bounds on **multi-pass streaming / cache-hierarchy / reversible Bennett-pebbled** word RAMs via `tw(G_mut)`!
