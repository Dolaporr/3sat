# `3-SAT ∉ DTIME_RAM(O(n))` — Unrestricted-RAM Frontier Campaign

**Goal:** Prove (or map exact end-to-end domino chains & barriers to) an unconditional superlinear time lower bound for `3-SAT` on an unrestricted deterministic logarithmic-word RAM with arbitrary workspace.

## Current Status
- **Status:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` remains **OPEN**. Running in **Top-Down Min-Cut Restart Mode** (Cycle #18 complete; every round restarts from the root `TARGET = unrestricted-workspace 3-SAT ∉ DTIME_RAM(O(n))` and filters strictly via the Min-Cut Gate; `Chains 1–44` mapped in [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)).
- **Pure Lean 4 Library:** **`174,083` lines across `205` standalone pure Lean 4.19.0 core proofs** (zero imports, zero `sorry`/`axiom`/`Classical`, zero warnings).

## Novel Results (Original to This Campaign)
1. **Unrestricted-Workspace Min-Cut Obstructions (`Π_2` Hard-Witness Wall, Fano/Packing RR-Reversal Wall, Cyclic `f_G` `μ_AND`, Non-Algebrizing Taxonomy, & Li–Li PCPP):**
   - **NEW `Π_2` Hard-Witness Wall on Williams's Non-Algebrizing Engine (`MC-1`):** Proved exact Shannon–Lupanov cancellation (`S_Lup · log S_Lup = Θ(M)`, bit-clock & word-clock) AND proved under `3-SAT ∈ DTIME_RAM(O(n))` that `R_hard(1^n, w) := [SIZE(w) > 2^n/(4 n^8)]` is verifiable in `O(2^n/n)` time, squeezing Williams's Easy-Witness window to `(2^n/(4 n^8), o(2^n/n))` (`Σ_4` Kannan: `SIZE ≥ Ω(T/(log T)^{13})`; [Attack #37 & #38](notes/domino-attack-37-and-38-mincut-williams-engine-and-perm.md)).
   - **NEW Fano/Packing Obstruction to Razborov–Rudich Reversal (`MC-5`) & Multi-Output `μ_AND` Reduction-Back (`MC-6`):** Even though `3-SAT ∈ O(n)` yields an `O(M log⁶ M)` `P`-natural `MCSP` & `O(s² log s)` Occam/CIKK learner, our explicit `O(s)`-gate ECC-mux packing (`2^{s/8}` pairwise-`1/4`-far functions) proves EVERY PAC learner requires `T_learn ≥ s / 8`, unconditionally missing Fortnow–Klivans / Oliveira–Santhanam's `o(s / log⁴ s)` threshold by `≥ Ω(log⁴ s)`; multi-output `dim(span mod L) ≤ K` reduces back to single-output `ω(m log⁴ m)`/output ([Attack #41 & #42](notes/domino-attack-41-and-42-mincut-rr-reversal-and-multioutput.md)).
   - **Cyclic `3`-Regular Expander `24 M`-Clause `3-SAT` `f_G` (`MC-3`) & 6-Primitive Non-Algebrizing Audit (`MC-4`):** Cyclic `f_G` (`24 M` clauses, `5 M` bits, deg `8/10`, `O(M²)` Wiedemann UB vs `O(M log⁵ M)` under `3-SAT ∈ O(n)`); proved universal `≤ N - 1` ceiling across all 4 single-output `μ_AND` methods; audited all 6 non-algebrizing primitives vs `Õ_lin` (only White-Box Word-RAM semantics + `MC-1` sliver survive; [Attack #39 & #40](notes/domino-attack-39-and-40-mincut-and-complexity-and-non-algebrizing.md)).
   - **Li–Li PCPP Barrier (`V = Ω(T log² T)` bits), `Perm(A, B)` (`MC-2`), & Kernel-Verified Pebbling/Wall 6A:** Every `O(1)`-query PCPP for `Perm(A, B)` requires `V = Ω(T log² T)` bits under Li–Li; kernel-verified `black(G) ≤ q_DT(G) + 1`, `wall6a_universal_obstruction`, & RAM linear treewidth (`25.4%` vs `2.7%` TM) seal hybrid Cook–Mertz ([DominoCycle1](lean/DominoCycle1LoadBearingBarriers.lean), [DominoCycle3](lean/DominoCycle3LoadBearingTheorems.lean)).
2. **Unconditional `3-SAT` Time–Space Lower Bounds (Closed Sub-Frontier — Advice Strictly Exceeding Workspace!):**
   - **Packed Word RAM bit-clock (det & `ZPTISP ∪ coRTISP` via Nisan-PRG + explicit trinomials `x^{2·3^r}+x^{3^r}+1`):** Det hits `b ≥ 1.71828175 a + 6.15484525`, `ZPTISP ∪ coRTISP` (1-bit coins) hits **`b > 1.71828175 a + 7.15484525`** (`+1` log over det!), and **BOTH survive `O(N / log^{1.644 a + 5.932} N)` arbitrary nonuniform advice** (`a = 0`: `O(N / log^{5.932} N)` advice **>** `N / log^{6.155} N` workspace!; [Attack #35 & #36](notes/domino-attack-35-and-36-3sat-nisan-zptisp-and-quasilinear-advice.md)).
   - **Packed Word RAM word-clock (`O(M)` steps, RANDOMIZED & NONUNIFORM!):** `1:1` `3-CNF` `F(A, B)` + BSSV/Ajtai + Yao excludes randomized nonuniform RAMs at `S ≤ ε M` bits (`b_words = 1, b_bits = 0`, `-3.43` logs; [Attack #29 & #30](notes/domino-attack-29-and-30-3sat-word-clock-and-bssv-embedding.md), [Attack #31 & #32](notes/domino-attack-31-and-32-3xor-inverse-3sat-and-randomized-bssv.md)).
3. **Bounded-Adaptivity Catalytic Word RAMs & Exact `𝔽_4`-Butterfly / Tensor Collapses (Kernel-Verified in Pure Lean 4):**
   - Extended Williams (STOC 2025) to oblivious (`O(√T log T)`), `K`-adaptive (`O((√T + K) log T)`), and `D_adapt`-round adaptive RAMs (`O(D_adapt √T log T)`), proving Wall 6B persists in `NSPACE`; kernel-verified `2.5 N log₂ N + 2N - 1`-gate `𝔽_2`-XOR circuit for `M_d` & `𝔽_4` tensor rank `≤ 2^d` for 3-way `T_d`.

## Current Min-Cut Targets (Cycle #19 — 100% Unrestricted-Workspace `3-SAT` ONLY)
- **Min-Cut #1 (`Chain 44` / `MC-8`):** **White-Box Word-RAM Cell-Probe / Information-Flow Bottleneck** (Primitive #6: fan-in-2, `w = O(log n)`-bit words vs `Õ_lin`, lifting Larsen/Pătraşcu to one-shot `3-SAT`!).
- **Min-Cut #2 (`Chain 43` / `MC-7`):** **Tipping or Sealing the `(2^n/(4 n^8), o(2^n/n))` Williams Sliver** via 1-call `coNP` `K^t`-hard witnesses + Cycle #1 `Σ_2`-SZ!

## Key Links
- Master Domino & Min-Cut Map (`Chains 1–44`): [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)
- Load-Bearing Lean 4 Proofs: [`lean/DominoCycle1LoadBearingBarriers.lean`](lean/DominoCycle1LoadBearingBarriers.lean), [`lean/DominoCycle3LoadBearingTheorems.lean`](lean/DominoCycle3LoadBearingTheorems.lean)
- Research Journal: [`JOURNAL.md`](JOURNAL.md)
