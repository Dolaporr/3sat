# Superlinear 3-SAT Time on Unrestricted RAMs

**Goal:** Prove (or map the exact barriers to) an unconditional superlinear time lower bound (`ω(n)`) for explicit 3-SAT on an unrestricted deterministic logarithmic-word RAM with arbitrary workspace.

**Current status:** Still **open** — nothing here proves `3-SAT ∉ DTIME_RAM(O(n))` unconditionally. We operate in **Domino-Chain Frontier Attack Mode** ([Master Domino Map](notes/domino-chains-to-superlinear-3sat.md)), maintaining **10 complete end-to-end chains** (`Chains 1–10`) and aggressively attacking the single missing domino in each chain (backed by our **173,648-line** zero-import pure Lean 4.19.0 library, `204` standalone proofs, zero warnings).

---

## Domino-Chain Frontier Results (Cycles #1–#2: Chains 1–8 Attacked → Chains 9–10 Active)

- **Chains 1 & 5 — Unary & SAT-Trace Hard-Table Compression (KILLED by DRG + DRG-Padding):** Deterministic `det_exp` DRG retains `0.70 T` depth & `0.92 T` cones after `T/(2 log₂ T)` cuts (`s + q = Ω(M / log M)` in RO/`O(1)`-word-crypto); padding any `O(n)` SAT solver `S` with `det_exp` kills solver-specific trace compression too ([Attack #1](notes/domino-attack-1-unary-hard-table-drg-barrier.md), [Attack #5 & #8](notes/domino-attack-5-drg-padding-and-chain8-quantifier-swap.md)).
- **Chains 2 & 6 — Generic Pebbling & Cook–Mertz on RAMs (OBLIVIOUS RAMs CRACKED; WALL 6A BLOCKS LINEAR-SAT → Chain 9):** Kernel-verified `blackPebble_le_dymondTompa_succ` (`black(G) ≤ q_DT(G) + 1`) caps ALL generic DAG pebbling at `Ω(T / log T)` ([Attack #2](notes/domino-attack-2-pebbling-black-simulation-and-cook-mertz-wall.md)). Single-word block-`√T` Cook–Mertz breaks this on **oblivious word RAMs** (`O(√T log T)` bits!), **yet Wall 6A** proves `(T/h) · 2^{√(h log b log log T)} > T` for EVERY `h ∈ [1, T]` because Cook–Mertz's `2^h` time exceeds Savitch/linear-SAT's `2^{o(log² T / log log T)}` threshold ([Attack #6](notes/domino-attack-6-cook-mertz-oblivious-ram-and-wall6a.md)).
- **Chains 3 & 8 — Non-Parsimonious RAM-to-3SAT & `Σ₂` Schwartz–Zippel (NP BLOCKED by Li–Li; `Σ₂` BLOCKED by Quantifier Order):** Cut-Paste Equivalence forces `Ω(T log² T)` gates for NP verifiers of `B = π(A)` under Li–Li ([Attack #3](notes/domino-attack-3-non-parsimonious-cut-paste-network-coding.md)); `Σ₂` Schwartz–Zippel achieves `O(T log T log log T)` gates, but swapping `∃ τ ∀ r` to `∀ r ∃ τ` is broken `100%` by a 1-line linear forgery while `∀ τ ∃ r` fails to flip `NTIME → coNTIME` ([Attack #5 & #8](notes/domino-attack-5-drg-padding-and-chain8-quantifier-swap.md)).
- **Chains 4 & 7 — Route A Mod-`m` Linear Forms (KILLED by `𝔽_4`-Butterfly & `K_ω^{⊗ d}` → Chain 10):** Kernel-verified `mod3_inner_product_computed_by_f4_butterfly` gives an explicit `2.5 N log₂ N + 2N - 1`-gate `𝔽_2`-XOR circuit for `M_d` (all odd `m` via `𝔽_{2^{ord_m(2)}}`, [Attack #4](notes/domino-attack-4-f4-butterfly-collapse-and-multi-output-ab-mod3.md)). Twisted `M_A = [xᵀ A y ≡ 0 (mod 3)]` hits full `rank_{𝔽_2} = 2^d - 1` (`127/128` vs `rank_{𝔽_3} = 29`) & `30.3%` dense Möbius spectrum, yet still embeds into `2^d × 3^d` `K_ω^{⊗ d}` (Alman–Williams non-rigid, [Attack #7](notes/domino-attack-7-twisted-mod3-and-nonlinear-embedding.md)).

---

## Established Core Separations & Library Highlights

- **Unconditional unrestricted-RAM separations:** `A_RAM ∉ DTIME_RAM[o(N log log N)]` ([note](notes/dymond-tompa-pebbling-and-named-writer-game.md)); record time–space band `SAT ∉ TimeSpace(n log^a n, n / log^{1.718a + 6.155} n)` ([note](notes/alternating-native-speedup-and-checkpoint-tables.md)); `Ω(N / log² N)` nonlinear word steps on every guarded-SAT file via exact `ℤ[ω]` Fourier analysis ([note](notes/nonlinear-guarded-sat-and-private-handoffs.md)).
- **Verified proof library:** `204` standalone pure Lean 4.19.0 proofs (`173,648` lines, zero imports/warnings), including Valiant 1977 depth reduction + Möbius non-rigidity, 3-way `𝔽_2` slice-rank multiplicativity, constructive Beneš permutation routing, and all 7 structural barriers `(a)–(g)`. Frozen 6-instruction archive at `97.10%` ([ledger v22](notes/moonshot-campaign-master-ledger-v22.md)).

---

## What's Next (Domino Attack Cycle #3 — Chains 9, 10, & New Chain 11!)

1. **Chain 10 (Route A — Nonlinear-Embedded Mod-3 `M_NL(x, y) = [⟨u(x), v(y)⟩ ≡ 0 (mod 3)]` with `r = 2d` quadratic features):** Escapes `2^d × 3^d` Kronecker embedding (`9^d = N^{3.17} ≫ N`) while keeping `rank_{𝔽_3} = O(d²)` — stress-test exact `𝔽_2` vs `𝔽_3` rank, submatrix rank, and empirical rigidity!
2. **Chain 9 (Simultaneous Time–Space / Williams Circuit-Analysis Speedup):** Attack whether `3-SAT ∈ DTIME_RAM(O(n))` + Williams's Easy-Witness / `CAPP` / Circuit-SAT framework yields a stronger contradiction than Savitch's `2^{√(log T log log T)}`!
3. **Chain 11 (Brand-New Route — Polynomial / Algebraic-Circuit / Branching-Program Translation):** Hunt for a brand-new chain bypassing ALL of DRG, Li–Li, generic pebbling, and Kronecker non-rigidity!

---

## Repository & Verification

- **Master Frontier Map:** [notes/domino-chains-to-superlinear-3sat.md](notes/domino-chains-to-superlinear-3sat.md) · **Layout:** [notes/](notes), [lean/](lean), [audits/](audits), [JOURNAL.md](JOURNAL.md).
- **Verify layout & links:** `python3 tools/check.py --skip-run` · **Verify any Lean proof:** `lean lean/<File>.lean` (Lean 4.19.0, zero external libraries).
