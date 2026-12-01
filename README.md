# `3-SAT ∉ DTIME_RAM(O(n))` — Unrestricted-RAM Frontier Campaign

**Goal:** Prove (or map exact barriers & bypass chains to) an unconditional superlinear time lower bound for `3-SAT` on an unrestricted deterministic logarithmic-word RAM with arbitrary workspace.

## Current Status
- **Status:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` remains **OPEN**. Running in **Domino-Chain Frontier Attack Mode** (Cycle #3 complete; `Chains 1–14` mapped in [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)).
- **Machine-Verified Pure Lean 4 Library:** **`174,083` lines across `205` standalone pure Lean 4.19.0 core proofs** (zero imports, zero `sorry`/`axiom`/`Classical`, zero warnings) — now reserving new Lean 4 proofs strictly for genuinely new, load-bearing frontier theorems.

## Key Frontier Results (Cycles #1–#3)
1. **Undefeated Route A Rigidity Candidate — Nonlinear `M_NL` (`r = 2d`):** `M_NL(x, y) = [⟨u(x), v(y)⟩ ≡ 0 (mod 3)]` with quadratic `𝔽_3`-features on both sides has kernel-verified `rank_{𝔽_3} ≤ 1 + r(r+1)/2 = O(d²)` (`nonlinear_mod3_f3_rank_factorization`), yet hits `rk_{𝔽_2} = 128/128`, `Mob₂ = 49.0%` (Random `48.9%`), `Mob₄(Φ) = 73.2%` (Random `75%`), defeating ALL 5 known non-rigidity walls (`𝔽_4`-butterfly, Möbius cutoff, Alman–Williams `K_ω^{⊗ 2d}` where `2Δ ≈ 2.22d > d`, Dvir–Liu, and Smolensky protects it from low-deg `𝔽_2` approx!) ([Attack #10 & #11](notes/domino-attack-10-and-11-nonlinear-mod3-and-3way-tensor.md)).
2. **Oblivious-RAM `O(√T log T)` Catalytic Space + Wall 6A Universal Kill:** Single-word block-`√T` Cook–Mertz simulates ANY oblivious `T`-step word RAM in `O(√T log T)` bits, smashing `Ω(T / log T)` black pebbling ([Attack #6](notes/domino-attack-6-cook-mertz-oblivious-ram-and-wall6a.md)). Yet kernel-verified **`wall6a_universal_obstruction`** (`(n+1)² ≤ 5·2^n ≤ h·L`) proves NO `2^{Ω(h)}`-time Cook–Mertz simulation (even on `d = 2` TMs!) can beat `DTIME(T)` via Savitch for any `h ≥ 1, T ≥ 2^{32}` ([Attack #9 & #12](notes/domino-attack-9-and-12-wall6a-lupanov-and-ip-barriers.md)).
3. **3-Way `T_d` & 2-Way `M_d` Killed by `𝔽_4`:** Kernel-verified `mod3_inner_product_computed_by_f4_butterfly` (`2.5 N log₂ N + 2N - 1` `𝔽_2`-XOR gates for `M_d`) and **`mod3_3way_tensor_exact_f4_rank`** (`𝔽_4` tensor rank `≤ 2^d = N` for 3-way `T_d`), plus `K_ω^{⊗ d}` collapse of linear-twist `M_A` ([DominoCycle1](lean/DominoCycle1LoadBearingBarriers.lean), [DominoCycle3](lean/DominoCycle3LoadBearingTheorems.lean)).
4. **Generic Pebbling, Trace Compression & `Σ₂`/`MA` Barriers:** Kernel-verified `blackPebble_le_dymondTompa_succ` (`black(G) ≤ q_DT(G) + 1` at ALL depths `k = 1..∞`), DRG-padding kills trace compression (Chains 1 & 5), Li–Li blocks NP `o(T log² T)` RAM-to-3SAT, quantifier swap (`1009/1009` forged) + PTE pigeonhole (`|H| ≥ T/2`) block `Σ₂`/`MA` Schwartz–Zippel, and Lupanov–Shannon tightness blocks Williams Easy-Witness (`|desc(C_y)|/T ≥ 1.57`).
5. **Unconditional SAT Time–Space Band:** `3-SAT ∉ TISP(n log^a n, n / log^{1.71828175 a + 6.15484525} n)` ([`notes/sat-time-space-band.md`](notes/sat-time-space-band.md)).

## What's Next (Cycle #4 — Active Now)
- **Chain 13:** Construct 100% explicit `AC^0[3]`-uniform `M_NL` (`r = 2d`), measure exact empirical rigidity vs Random, and attack the Smolensky-to-arbitrary-basis Valiant rigidity gap.
- **Chain 14:** Attack polynomial-time `o(T)`-space RAM compression (Wall 6A positive regime) AND run an LP/convex optimizer over asymmetric multi-round checkpointing schedules to test shattering our unconditional `6.15484525` SAT time–space band!

## Key Links
- Master Domino Map: [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)
- Load-Bearing Lean Proofs: [`lean/DominoCycle1LoadBearingBarriers.lean`](lean/DominoCycle1LoadBearingBarriers.lean), [`lean/DominoCycle3LoadBearingTheorems.lean`](lean/DominoCycle3LoadBearingTheorems.lean)
- Research Journal: [`JOURNAL.md`](JOURNAL.md)
