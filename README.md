# `3-SAT ∉ DTIME_RAM(O(n))` — Unrestricted-RAM Frontier Campaign

**Goal:** Prove (or map exact end-to-end domino chains & barriers to) an unconditional superlinear time lower bound for `3-SAT` on an unrestricted deterministic logarithmic-word RAM with arbitrary workspace.

## Current Status
- **Status:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` remains **OPEN**. Running in **Full-Chain Domino Attack Mode** (Cycle #5 complete; `Chains 1–20` mapped with explicit `D_1 → ... → 3-SAT` links and zero hidden jumps in [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)).
- **Pure Lean 4 Library:** **`174,083` lines across `205` standalone pure Lean 4.19.0 core proofs** (zero imports, zero `sorry`/`axiom`/`Classical`, zero warnings) — reserving new Lean proofs strictly for load-bearing live-chain dependencies.

## The ONLY Two Live End-to-End Archetypes Standing (After Auditing All 18 Chains)
1. **Live Archetype A (Uniform Speedup — Chains 9 / 14 / 16 / 20):** Prove `DTIME_RAM(T) ⊆ NSPACE(T / 2^{ω(√(log T log log T))}, T^{O(1)})` (beating Wall 6A & RAM Edge-Conservation) OR non-pebbling `DTIME_RAM(T) ⊆ Σ_k TIME_RAM(o(T / (C log³ T)^k))`.
2. **Live Archetype B (Superlinear `NP` Circuit Lower Bound — Chains 18 / 19):** Prove `OV`, `k-Clique`, or `3-SAT ∉ SIZE(O(n log⁴ n))` (beating Li–Yang `3.1 n` by `ω(log⁴ n)`).

## Key Frontier Results (Cycles #1–#5)
- **Full-Chain Downstream Audit (Cycle #5):** Honestly retired `M_NL_det` & `M_sq` (Chains 10/13/17) as **circuit/communication spin-offs** (`D_3` broken: `3-SAT ∈ O(n)` does not put `M v mod 2` in `O(N)`; `D_4` broken: RAM ≠ log-depth XOR) — while proving a **10-line unconditional theorem** for `M_sq(x, y) = [Tr_{𝔽_{3^d}/𝔽_3}((X+1)(Y+1) + α(X+1)²(Y+1)²) = 0]`: `rk_{𝔽_3} ≤ O(d²)` yet every `1`-rectangle satisfies `|X'|·|Y'| ≤ (1+√2)² N^{1.7685}` (`rank_+ ≥ Ω(N^{0.2315})`, `L ⊕ S` residual `21.3%`). Also killed `[AB = C mod 3]` at `D_4` via Freivalds `O(d²)` randomized RAM ([Attack #16–#18](notes/domino-attack-16-and-17-18-tm-frontier-msq-and-downstream-audit.md)).
- **Unconditional SAT Time–Space Bands:** **`b ≥ 1.71828175 a + 6.15484525`** on packed word RAMs (within `3.2×10^{-5}` of mixed-checkpoint floor) and **`b ≥ 1.71828175 a + 4.43656350`** on multitape TMs (`-1.7183` logs via Pippenger–Fischer; `Σ_4` PPST still trails `(log T)^8` by `6.8×10^{37}×` at `T = 2^{65536}`).
- **Oblivious-RAM `O(√T log T)` Space + Kernel-Verified Barriers:** Single-word Cook–Mertz simulates oblivious RAMs in `O(√T log T)` bits ([Attack #6](notes/domino-attack-6-cook-mertz-oblivious-ram-and-wall6a.md)), yet **`wall6a_universal_obstruction`** kills ALL `2^{Ω(h)}`-time Cook–Mertz via Savitch, **RAM Edge-Conservation** shows `b=√T` blocks form an `81.4%` dense clique (`12.5×` denser than TM's `3.2%`, killing PPST/HPV), and **`blackPebble_le_dymondTompa_succ`**, **`mod3_inner_product_computed_by_f4_butterfly`**, **`mod3_3way_tensor_exact_f4_rank`**, DRG-padding, Li–Li, PTE pigeonhole, Lupanov tightness, and Sumcheck's trace-oracle wall seal Chains 1–15 ([DominoCycle1](lean/DominoCycle1LoadBearingBarriers.lean), [DominoCycle3](lean/DominoCycle3LoadBearingTheorems.lean)).

## What's Next (Cycle #6 — Active Now)
- **Chain 19 (Live Archetype B):** Audit gate-elimination ceilings (`3n/4n/5n` barrier) on `OV` / `k-Clique` / `3-SAT` and test whether `P`-uniformity gives extra leverage over nonuniform `SIZE`.
- **Chain 20 (Live Archetype A):** Audit Miller–Reif height compression vs RAM DAG treewidth (`Ω(T / log T)`) and non-relativizing `DTIME(T)` speedups targeting Wall 6A's polynomial-time regime!

## Key Links
- Master Domino Map: [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)
- Load-Bearing Lean Proofs: [`lean/DominoCycle1LoadBearingBarriers.lean`](lean/DominoCycle1LoadBearingBarriers.lean), [`lean/DominoCycle3LoadBearingTheorems.lean`](lean/DominoCycle3LoadBearingTheorems.lean)
- Research Journal: [`JOURNAL.md`](JOURNAL.md)
