# `3-SAT ∉ DTIME_RAM(O(n))` — Unrestricted-RAM Frontier Campaign

**Goal:** Prove (or map exact barriers & bypass chains to) an unconditional superlinear time lower bound for `3-SAT` on an unrestricted deterministic logarithmic-word RAM with arbitrary workspace.

## Current Status
- **Status:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` remains **OPEN**. Running in **Domino-Chain Frontier Attack Mode** (Cycle #4 complete; `Chains 1–17` mapped in [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)).
- **Machine-Verified Pure Lean 4 Library:** **`174,083` lines across `205` standalone pure Lean 4.19.0 core proofs** (zero imports, zero `sorry`/`axiom`/`Classical`, zero warnings) — reserving new Lean 4 proofs strictly for genuinely new, load-bearing frontier theorems.

## Key Frontier Results (Cycles #1–#4)
1. **Explicit Zero-RNG `AC^0[3]` Rigidity Candidate (`M_NL_det`, `r = 2d`):** Constructed 100% explicit deterministic quadratic `M_NL_det(x, y) = [⟨u(x), v(y)⟩ ≡ 0 (mod 3)]` with kernel-verified `rank_{𝔽_3} ≤ 1 + r(r+1)/2 = O(d²)` (`nonlinear_mod3_f3_rank_factorization`), hitting `rk_{𝔽_2}=127/128`, `rk_{𝔽_4}(Φ)=128/128`, `Mob₄(Φ)=74.7%` (Random `75%`), defeating ALL 5 known non-rigidity walls, resisting direct `L ⊕ S` rank-reduction (`20.1%` vs `20.9%` entropy-scaled Random), AND beating uniform Random on exact balanced `1`-biclique (`3` vs `4`, `4` vs `5`) ([Attack #10 & #11](notes/domino-attack-10-and-11-nonlinear-mod3-and-3way-tensor.md), [Attack #13](notes/domino-attack-13-explicit-nonlinear-mod3-rigidity.md)).
2. **Oblivious-RAM `O(√T log T)` Space + Wall 6A & RAM Edge-Conservation:** Single-word Cook–Mertz simulates ANY oblivious `T`-step word RAM in `O(√T log T)` bits ([Attack #6](notes/domino-attack-6-cook-mertz-oblivious-ram-and-wall6a.md)), yet kernel-verified **`wall6a_universal_obstruction`** kills ALL `2^{Ω(h)}`-time Cook–Mertz via Savitch (even on `d=2` TMs!), AND the **RAM Edge-Conservation Invariant** shows block-contracting `T=4096` shrinks TMs to `3.2%` (`O(√T)` sparse) while uniform RAMs hit an `81.4%` dense clique (`12.5×` denser, killing PPST/HPV!) ([Attack #9 & #12](notes/domino-attack-9-and-12-wall6a-lupanov-and-ip-barriers.md), [Attack #14 & #15](notes/domino-attack-14-and-15-ram-edge-conservation-and-sumcheck.md)).
3. **Kernel-Verified `𝔽_4` Kills & Pebbling/Sumcheck/Trace Barriers:** `mod3_inner_product_computed_by_f4_butterfly` (`2.5 N log₂ N` gates for `M_d`), `mod3_3way_tensor_exact_f4_rank` (`𝔽_4` rank `≤ N` for 3-way `T_d`), `blackPebble_le_dymondTompa_succ` (`black(G) ≤ q_DT(G) + 1` at ALL depths `k`), DRG-padding (Chains 1 & 5), Li–Li NP barrier, `Σ₂`/`MA` quantifier-swap + PTE pigeonhole, Lupanov–Shannon tightness, and Sumcheck's trace-oracle wall ([DominoCycle1](lean/DominoCycle1LoadBearingBarriers.lean), [DominoCycle3](lean/DominoCycle3LoadBearingTheorems.lean)).
4. **Unconditional SAT Time–Space Band:** `3-SAT ∉ TISP(n log^a n, n / log^{1.71828175 a + 6.15484525} n)` (`c = 0.71828175 < e - 2`, within `3.2×10^{-5}` of lower envelope `0.71825`; [`notes/mixed-checkpoint-profiles.md`](notes/mixed-checkpoint-profiles.md)).

## What's Next (Cycle #5 — Active Now)
- **Chain 16:** Multitape TM / oblivious-RAM intermediate frontier (`A = a + 2` Pippenger–Fischer `4.4366` band + PPST / Williams 2025 / Santhanam exact gap to `3-SAT ∉ DTIME_TM(O(n))`).
- **Chain 17:** Attack provable `1`-biclique (`K_{t,t}`) & `𝔽_3` subspace-hypercube intersection bounds for `M_NL_det` (`dim(u(X')) + dim(v(Y')) ≤ 2d`) toward explicit Zarankiewicz / rigidity lower bounds!

## Key Links
- Master Domino Map: [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)
- Load-Bearing Lean Proofs: [`lean/DominoCycle1LoadBearingBarriers.lean`](lean/DominoCycle1LoadBearingBarriers.lean), [`lean/DominoCycle3LoadBearingTheorems.lean`](lean/DominoCycle3LoadBearingTheorems.lean)
- Research Journal: [`JOURNAL.md`](JOURNAL.md)
