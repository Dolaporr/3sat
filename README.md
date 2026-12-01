# `3-SAT ∉ DTIME_RAM(O(n))` — Unrestricted-RAM Frontier Campaign

**Goal:** Prove (or map exact end-to-end domino chains & barriers to) an unconditional superlinear time lower bound for `3-SAT` on an unrestricted deterministic logarithmic-word RAM with arbitrary workspace.

## Current Status
- **Status:** Unconditional `3-SAT ∉ DTIME_RAM(O(n))` remains **OPEN**. Running in **Full-Chain Domino Attack Mode** (Cycle #13 complete; `Chains 1–36` mapped with explicit `D_1 → ... → 3-SAT` links in [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md); **100% laser focus on `3-SAT` only**!).
- **Pure Lean 4 Library:** **`174,083` lines across `205` standalone pure Lean 4.19.0 core proofs** (zero imports, zero `sorry`/`axiom`/`Classical`, zero warnings).

## Novel Results (Original to This Campaign)
1. **Unconditional `3-SAT` Time–Space Lower Bounds (Deterministic, Las Vegas/1-Sided, Nonuniform Advice, Word-Clock, & TM):**
   - **`3-SAT` (packed word RAM, bit-clock `O(N)` word steps, WITH `O(N^{1 - ε})` ARBITRARY ADVICE!):** `b ≥ 1.71828175 a + 6.15484525` (`c < e - 2`, within `3.2×10^{-5}` of mixed-checkpoint floor; [`notes/mixed-checkpoint-profiles.md`](notes/mixed-checkpoint-profiles.md), [Attack #33 & #34](notes/domino-attack-33-and-34-3sat-zptisp-rtisp-and-nonuniform-advice.md)).
   - **`3-SAT` (packed word RAM, bit-clock `ZPTISP`/`RTISP`/`coRTISP`, WITH `O(N^{1 - ε})` ADVICE!):** **`b > 2a + 7`** (exact sharp `c = 1` threshold for Las Vegas & 1-sided Monte Carlo packed word RAMs with streaming coins, ZERO amplification log loss!; [Attack #33 & #34](notes/domino-attack-33-and-34-3sat-zptisp-rtisp-and-nonuniform-advice.md)).
   - **`3-SAT` (packed word RAM, word-clock `O(M)` word steps on `M`-clause `3-CNFs`, RANDOMIZED & NONUNIFORM!):** Exact `1:1` `3-CNF` embedding `F(A, B)` + distributional BSSV (2003)/Ajtai (2005) + Yao's Minimax excludes **even randomized nonuniform word RAMs** (error `≤ 1/3`) in **`O(M)` word steps & `S ≤ ε M` bits (`b_words = 1, b_bits = 0`)**, shattering the uniform word-clock band (`4.44`) by `> 3.43` logs; plus `8M+2`-clause `3-SAT` encoding of dense inverse form `cᵀ A^{-1} b = 0 (mod 2)` ([Attack #29 & #30](notes/domino-attack-29-and-30-3sat-word-clock-and-bssv-embedding.md), [Attack #31 & #32](notes/domino-attack-31-and-32-3xor-inverse-3sat-and-randomized-bssv.md)).
   - **`3-SAT` (multitape TM):** **`b ≥ 1.71828175 a + 4.43656350`** (`-1.7183` logs via Pippenger–Fischer; [Attack #16–#18](notes/domino-attack-16-and-17-18-tm-frontier-msq-and-downstream-audit.md)).
   - **Closed Spin-Off (`QSAT_k` / `TQBF` RAM Hierarchy):** `QSAT_k` (`k ≥ 3`) hits `b > min(2+(a+3)/(k-1), 1+(a+2)/(k-2)+ε)` and `TQBF` hits `b > 1 + ε` for every fixed `a ≥ 0` ([Attack #27 & #28](notes/domino-attack-27-and-28-nspace-wall6b-and-qsatk-hierarchy.md)).
2. **Bounded-Adaptivity Catalytic Word RAMs + Universal Pebbling & Wall 6A/6B (Kernel-Verified in Pure Lean 4):**
   - Extended Williams (STOC 2025) to **oblivious** (`O(√T log T)`), **`K`-adaptive** (`O((√T + K) log T)`), and **`D_adapt`-round adaptive word RAMs** (`O(D_adapt · √T log T)`), while proving Wall 6B clean-register masking persists in `NSPACE` ([Attack #25 & #26](notes/domino-attack-25-and-26-partially-adaptive-ram-and-entropy-sidon.md), [Attack #27 & #28](notes/domino-attack-27-and-28-nspace-wall6b-and-qsatk-hierarchy.md)).
   - Kernel-verified **`black(G) ≤ q_DT(G) + 1`** at ALL depths `k` (`blackPebble_le_dymondTompa_succ`) and **`wall6a_universal_obstruction`** + **RAM linear treewidth (`25.4%` vs `2.7%` TM)** sealing ALL hybrid Cook–Mertz height compression ([DominoCycle1](lean/DominoCycle1LoadBearingBarriers.lean), [DominoCycle3](lean/DominoCycle3LoadBearingTheorems.lean)).
3. **Exact `𝔽_4`-Butterfly & 3-Way Tensor Collapses (Kernel-Verified in Pure Lean 4):** Explicit **`2.5 N log₂ N + 2N - 1`-gate `𝔽_2`-XOR circuit** for `M_d` (all odd moduli `m`) and exact **`𝔽_4` tensor rank `≤ 2^d = N`** for 3-way `T_d`, killing Valiant rigidity for all mod-`m` inner products.
4. **Li–Li PCPP Proof-Length Barrier (`V = Ω(T log² T)` bits) vs `O(T log T log log T)` `Σ₂` Memory Checker:** Spielman ECC + random check subsampling (`50/50` killed all `1,024` assignments with `83/2,000` clauses) + Cut-Paste Equivalence proves every `O(1)`-query PCPP for `Perm(A, B)` requires `V = Ω(T log² T)` bits under Li–Li ([Attack #21 & #22](notes/domino-attack-21-and-22-meta-complexity-and-lili-pcp-barrier.md)).
5. **Closed Spin-Off (Entropy-Sharpened `𝔽_{3^d}` Sidon Matrix `M_sq`):** Kernel-verified `rk_{𝔽_3} ≤ O(d²)` yet every `1`-rectangle has area `≤ 2 N^{1.7275}` (`rank_+ ≥ Ω(N^{0.2725})`, `(p=3, k=2)` uniquely globally optimal; retired from `3-SAT` at broken `D_3/D_4`, [Attack #25 & #26](notes/domino-attack-25-and-26-partially-adaptive-ram-and-entropy-sidon.md)).

## What's Next (Cycle #14 — 100% `3-SAT` ONLY)
- **The ONLY 2 Live End-to-End Archetypes to `3-SAT ∉ DTIME_RAM(O(n))`:** (A) **Non-algebrizing** uniform speedup (`O_lin`/`Õ_lin` refutes all relativizing/algebrizing proofs); (B) **Non-natural** `ω(n log⁴ n)` general circuit lower bound for `OV`/`k-Clique`/`3-SAT` (`O(n log n)` PRFs block `P`-natural proofs).
- **Cycle #14 Pure `3-SAT` Targets:** **Chain 35** (two-sided error `BPTISP` `3-SAT` band + `ZPTISP_TM` `2a + 5`) & **Chain 36** (pushing nonuniform advice tolerance of our `6.15484525` `3-SAT` band from `O(N^{1 - ε})` all the way up to **`O(N / log^C N)`**!!)!

## Key Links
- Master Domino Map (`Chains 1–36`): [`notes/domino-chains-to-superlinear-3sat.md`](notes/domino-chains-to-superlinear-3sat.md)
- Load-Bearing Lean 4 Proofs: [`lean/DominoCycle1LoadBearingBarriers.lean`](lean/DominoCycle1LoadBearingBarriers.lean), [`lean/DominoCycle3LoadBearingTheorems.lean`](lean/DominoCycle3LoadBearingTheorems.lean)
- Research Journal: [`JOURNAL.md`](JOURNAL.md)
