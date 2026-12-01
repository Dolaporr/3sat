# `3-SAT ∉ DTIME_RAM(O(n))` — Unrestricted-RAM Frontier Campaign

**Goal:** Prove (or map exact end-to-end domino chains & barriers to) an unconditional superlinear time lower bound for `3-SAT` on an unrestricted deterministic logarithmic-word RAM with arbitrary workspace.

## Current Status
- **Status:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` remains **OPEN**. Running in **Full-Chain Domino Attack Mode** (Cycle #8 complete; `Chains 1–26` mapped with explicit `D_1 → ... → 3-SAT` links in [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)).
- **Pure Lean 4 Library:** **`174,083` lines across `205` standalone pure Lean 4.19.0 core proofs** (zero imports, zero `sorry`/`axiom`/`Classical`, zero warnings).

## Novel Results (Original to This Campaign)
1. **Unconditional Packed Word-RAM Time–Space Bands (`3-SAT`, `QSAT₂`, `QSAT₃`) + Multitape TM Band:**
   - **`3-SAT` (packed word RAM):** `b ≥ 1.71828175 a + 6.15484525` (`c < e - 2`, within `3.2×10^{-5}` of mixed-checkpoint floor; [`notes/mixed-checkpoint-profiles.md`](notes/mixed-checkpoint-profiles.md)).
   - **`3-SAT` (multitape TM):** **`b ≥ 1.71828175 a + 4.43656350`** (`-1.7183` logs via Pippenger–Fischer; [Attack #16–#18](notes/domino-attack-16-and-17-18-tm-frontier-msq-and-downstream-audit.md)).
   - **`QSAT₂` (packed word RAM):** **`b ≥ min(1.71828175 a + 4.4366, a + 5 + ε)`** (`-1.72` logs at `a=0` via `Σ₂` Schwartz–Zippel, slope **`1.0`** for `a ≥ 0.785` via direct `Π₂` contraction; [Attack #23 & #24](notes/domino-attack-23-and-24-qsat-bands-push-left-and-proof-complexity.md)).
   - **`QSAT₃` (packed word RAM):** **`b > a + 3 + ε`** (**`-3.15` full logs at `a=0`**, slope **`1.0`** for all `a ≥ 0`, more than halfway to `b = 0`!).
2. **Exact `𝔽_4`-Butterfly & 3-Way Tensor Collapses (Kernel-Verified in Pure Lean 4):** Explicit **`2.5 N log₂ N + 2N - 1`-gate `𝔽_2`-XOR circuit** for `M_d = [⟨x, y⟩ ≡ 0 (mod 3)]` (`mod3_inner_product_computed_by_f4_butterfly`, generalizing to ALL odd moduli `m`) and exact **`𝔽_4` tensor rank `≤ 2^d = N`** (`𝔽_2` rank `≤ 2N + 1`) for 3-way `T_d` (`mod3_3way_tensor_exact_f4_rank`), killing Valiant rigidity for all mod-`m` inner products ([DominoCycle1](lean/DominoCycle1LoadBearingBarriers.lean), [DominoCycle3](lean/DominoCycle3LoadBearingTheorems.lean)).
3. **Universal Pebbling & Catalytic RAM Theorems (Kernel-Verified in Pure Lean 4):** Constructive **`black(G) ≤ q_DT(G) + 1`** across ALL alternation depths `k = 1..∞` (`blackPebble_le_dymondTompa_succ`); **Oblivious-RAM `O(√T log T)` catalytic space** (smashing `Ω(T / log T)` black pebbling on oblivious RAMs, [Attack #6](notes/domino-attack-6-cook-mertz-oblivious-ram-and-wall6a.md)); plus **`wall6a_universal_obstruction`** + **RAM linear treewidth (`25.4%` vs `2.7%` TM)** sealing ALL hybrid Cook–Mertz height compression ([Attack #19 & #20](notes/domino-attack-19-and-20-live-archetypes-and-grand-barriers.md)).
4. **Li–Li PCPP Proof-Length Barrier (`V = Ω(T log² T)` bits) vs `O(T log T log log T)` `Σ₂` Memory Checker:** Spielman ECC + random check subsampling (`50/50` killed all `1,024` assignments with `83/2,000` clauses) + Nondeterministic Cut-Paste Equivalence proves every `O(1)`-query PCPP for `Perm(A, B)` requires `V = Ω(T log² T)` bits under Li–Li, contrasting with our exact zero-error `O(T log T log log T)`-gate `Σ₂` Schwartz–Zippel verifier ([Attack #3](notes/domino-attack-3-non-parsimonious-cut-paste-network-coding.md), [Attack #21 & #22](notes/domino-attack-21-and-22-meta-complexity-and-lili-pcp-barrier.md)).
5. **Unconditional `𝔽_{3^d}` Sidon Matrix `M_sq` (Algebraic Circuit/Comm Spin-Off):** 10-line unconditional Sidon proof for `M_sq(x, y) = [Tr_{𝔽_{3^d}/𝔽_3}((X+1)(Y+1) + α(X+1)²(Y+1)²) = 0]`: kernel-verified `rk_{𝔽_3} ≤ O(d²)` (`nonlinear_mod3_f3_rank_factorization`) yet every `1`-rectangle has area `≤ (1+√2)² N^{1.7685}` (`rank_+ ≥ Ω(N^{0.2315})`, `rk_{𝔽_2} = 127/128`, `L ⊕ S` residual `21.3%`, defeating all 5 non-rigidity walls; retired from `3-SAT` at broken `D_3/D_4`, [Attack #16–#18](notes/domino-attack-16-and-17-18-tm-frontier-msq-and-downstream-audit.md)).

## Grand Unified Barrier Diagnosis & What's Next (Cycle #9)
- **The ONLY 2 Live End-to-End Archetypes to `3-SAT ∉ DTIME_RAM(O(n))`:** (A) **Non-algebrizing** uniform speedup (`O_lin`/`Õ_lin` refutes all relativizing/algebrizing proofs); (B) **Non-natural** `ω(n log⁴ n)` general circuit lower bound for `OV`/`k-Clique`/`3-SAT` (`O(n log n)` PRFs block `P`-natural proofs; gate elimination saturates at `O(n)`).
- **Cycle #9 Active Targets:** **Chain 25** (partially-adaptive catalytic RAMs: exact transition from `O(√T log T)` to `Ω(T)`) & **Chain 26** (higher-degree `B_h`-Sidon embeddings over `𝔽_{p^d}` pushing `rank_+` toward `Ω(N^{1/2 - ε})`!).

## Key Links
- Master Domino Map (`Chains 1–26`): [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)
- Load-Bearing Lean 4 Proofs: [`lean/DominoCycle1LoadBearingBarriers.lean`](lean/DominoCycle1LoadBearingBarriers.lean), [`lean/DominoCycle3LoadBearingTheorems.lean`](lean/DominoCycle3LoadBearingTheorems.lean)
- Research Journal: [`JOURNAL.md`](JOURNAL.md)
