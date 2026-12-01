# `3-SAT ∉ DTIME_RAM(O(n))` — Unrestricted-RAM Frontier Campaign

**Goal:** Prove (or map exact end-to-end domino chains & barriers to) an unconditional superlinear time lower bound for `3-SAT` on an unrestricted deterministic logarithmic-word RAM with arbitrary workspace.

## Current Status
- **Status:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` remains **OPEN**. Running in **Full-Chain Domino Attack Mode** (Cycle #6 complete; `Chains 1–22` mapped with explicit `D_1 → ... → 3-SAT` links and zero hidden jumps in [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)).
- **Pure Lean 4 Library:** **`174,083` lines across `205` standalone pure Lean 4.19.0 core proofs** (zero imports, zero `sorry`/`axiom`/`Classical`, zero warnings) — reserving new Lean proofs strictly for load-bearing live-chain dependencies.

## Grand Unified Barrier Diagnosis (Across All 20 Audited Chains)
Every live end-to-end chain to `3-SAT ∉ DTIME_RAM(O(n))` reduces to **two** archetypes, both now pinpointed against the classical complexity barriers ([Attack #19 & #20](notes/domino-attack-19-and-20-live-archetypes-and-grand-barriers.md)):
1. **Live Archetype A (Uniform Speedup — MUST BE NON-ALGEBRIZING):** Needs `DTIME_RAM(T) ⊆ NSPACE(T / 2^{ω(√(log T log log T))}, T^{O(1)})` or non-pebbling `Σ_k` speedup beating `(log T)^{3k}`. Calibrated oracle `O_lin` (`Õ_lin`, `O(n)` time & `Ω(n)` space) refutes **every** relativizing & algebrizing proof; RAM linear treewidth (`25.4%` balanced separator vs `2.7%` TM) + `wall6a_universal_obstruction` kills **every** hybrid Cook–Mertz height compression!
2. **Live Archetype B (Superlinear `NP` Circuits — MUST BE NON-NATURAL):** Needs `OV / k-Clique / 3-SAT ∉ SIZE(O(n log⁴ n))` (beating Li–Yang `3.1 n` by `ω(log⁴ n)`). Single-variable gate elimination hits an exact `O(1)`/var = `O(n)` ceiling (`85.0%` of butterfly gates survive fixing `n/2` inputs), and `O(n log n)`-size PRFs block `P`-natural proofs.

## Key Frontier Results (Cycles #1–#6)
- **Unconditional SAT Time–Space Bands:** **`b ≥ 1.71828175 a + 6.15484525`** on packed word RAMs (within `3.2×10^{-5}` of mixed-checkpoint floor) and **`b ≥ 1.71828175 a + 4.43656350`** on multitape TMs (`-1.7183` logs via Pippenger–Fischer; `Σ_4` PPST still trails `(log T)^8` by `6.8×10^{37}×`).
- **Oblivious-RAM `O(√T log T)` Space + Kernel-Verified Barriers:** Single-word Cook–Mertz simulates oblivious RAMs in `O(√T log T)` bits ([Attack #6](notes/domino-attack-6-cook-mertz-oblivious-ram-and-wall6a.md)), yet **`wall6a_universal_obstruction`**, **RAM Edge-Conservation** (`81.4%` dense clique at `b = √T`), **RAM linear treewidth (`25.4%`)**, **`blackPebble_le_dymondTompa_succ`**, **`mod3_inner_product_computed_by_f4_butterfly`**, **`mod3_3way_tensor_exact_f4_rank`**, DRG-padding, Li–Li, PTE pigeonhole, Lupanov tightness, and Sumcheck's trace-oracle wall seal Chains 1–20 ([DominoCycle1](lean/DominoCycle1LoadBearingBarriers.lean), [DominoCycle3](lean/DominoCycle3LoadBearingTheorems.lean)).
- **Algebraic Circuit/Comm Spin-Off (Retired from `3-SAT` at `D_3/D_4`):** 10-line unconditional Sidon proof for `M_sq` over `𝔽_{3^d}` (`rk_{𝔽_3} ≤ O(d²)`, every `1`-rectangle area `≤ (1+√2)² N^{1.7685}`, `rank_+ ≥ Ω(N^{0.2315})`, `L ⊕ S` residual `21.3%`; [Attack #16–#18](notes/domino-attack-16-and-17-18-tm-frontier-msq-and-downstream-audit.md)).

## What's Next (Cycle #7 — Active Now: Simultaneously Non-Algebrizing & Non-Natural Frontier!)
- **Chain 21:** Audit `Avoid` (`O(S log^6 S)`), `MKtP`, Chen–Tell (2021), and Korten (2021) under `3-SAT ∈ DTIME_RAM(O(n))`.
- **Chain 22:** Audit non-algebrizing Dinur/BSS quasilinear `PCP`s + `Gap-3-SAT ∈ DTIME_RAM(O(n))` + `O(n polylog n)` Stockmeyer approximate counting!

## Key Links
- Master Domino Map: [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)
- Load-Bearing Lean Proofs: [`lean/DominoCycle1LoadBearingBarriers.lean`](lean/DominoCycle1LoadBearingBarriers.lean), [`lean/DominoCycle3LoadBearingTheorems.lean`](lean/DominoCycle3LoadBearingTheorems.lean)
- Research Journal: [`JOURNAL.md`](JOURNAL.md)
