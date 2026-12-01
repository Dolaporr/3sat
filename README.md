# Superlinear 3-SAT Time on Unrestricted RAMs

**Goal:** Prove (or map the exact barriers to) an unconditional superlinear time lower bound (`ω(n)`) for explicit 3-SAT on an unrestricted deterministic logarithmic-word RAM with arbitrary workspace.

**Current status:** Still **open** — nothing here proves `3-SAT ∉ DTIME_RAM(O(n))` unconditionally. We now operate in **Domino-Chain Frontier Attack Mode** ([Master Domino Map](notes/domino-chains-to-superlinear-3sat.md)), mapping complete end-to-end chains to `3-SAT ∉ DTIME_RAM(O(n))` and attacking the single missing domino in each chain with rapid experiments, proofs, and targeted Lean 4 verification (on top of our **173,648-line** zero-import pure Lean 4.19.0 library, `204` standalone proofs, zero warnings).

---

## Domino-Chain Frontier Results (Cycle #1: Chains 1–4 Attacked → Chains 5–7 Spawned)

- **Chain 1 — Unary Hard-Table Compression (BLOCKED by DRG / RO Barrier → Chain 5):** Deterministic `O(1)`-step unary RAM (`det_exp` / DRSample) achieves `e = ⌊T / (2 log₂ T)⌋` cuts leaving `0.70 T` depth and `0.92 T` backward cones, forcing `s + q = Ω(M / log M) ≫ M / (log M)^B` in RO / `O(1)`-word-crypto models ([Attack #1](notes/domino-attack-1-unary-hard-table-drg-barrier.md)).
- **Chain 2 — Generic Pebbling & Alternation Speedup (BLOCKED → Chain 6):** **Kernel-verified new theorem (`blackPebble_le_dymondTompa_succ`)** proves EVERY winning Dymond–Tompa 2-person pebble strategy (for ANY alternation depth `k = 1..∞`!) simulates as a pure deterministic black pebbling using `≤ q_DT(G) + 1` pebbles, capping ALL generic DAG pebbling at `Ω(T / log T)` (PTC 1977) — losing by `≥ (log T)^{3k-1}`! Cook–Mertz breaks `T / log T` space but hits a `b^{T/b}` time wall ([Attack #2](notes/domino-attack-2-pebbling-black-simulation-and-cook-mertz-wall.md)).
- **Chain 3 — Non-Parsimonious `o(T log² T)`-Gate RAM-to-3SAT (BLOCKED for NP by Li–Li; CRACKED for `Σ₂`):** Proved Nondeterministic Cut-Paste Equivalence showing ANY non-parsimonious NP circuit verifying `B = π(A)` induces an undirected `k`-pairs network code (`k = Tw`, distance `≥ log₂(Tw) - 4`), forcing `Ω(T log² T)` gates under the Li–Li conjecture. By contrast, `Σ₂` Schwartz–Zippel checks `ReadSet = WriteSet` in **`O(T log T log log T)` gates** ([Attack #3](notes/domino-attack-3-non-parsimonious-cut-paste-network-coding.md)).
- **Chain 4 — Route A Valiant Rigidity on `[⟨x, y⟩ ≡ 0 (mod 3)]` (KILLED by `𝔽_4`-Butterfly → Chain 7):** **Kernel-verified bombshell (`mod3_inner_product_computed_by_f4_butterfly`)** constructs an explicit **`2.5 N log₂ N + 2N - 1`-gate, depth-`log₂ N` `𝔽_2`-XOR circuit** via `M_d = 1 ⊕ Tr_{𝔽_4/𝔽_2}(H_ω^{⊗ d})` (generalizing to EVERY odd modulus `m` via `𝔽_{2^{ord_m(2)}}`!), killing Valiant rigidity for ALL mod-`m` inner products even at `s = N^ε`! Nonzero-`C` `[AB = C mod 3]` also exhibits rank inversion (`rank_{𝔽_3} = 527 > 500 = rank_{𝔽_2}`) ([Attack #4](notes/domino-attack-4-f4-butterfly-collapse-and-multi-output-ab-mod3.md)).

---

## Core Established Library & Earlier Highlights

- **Unconditional unrestricted-RAM separations:** `A_RAM ∉ DTIME_RAM[o(N · log log N)]` (non-relativizing, non-algebrizing, [note](notes/dymond-tompa-pebbling-and-named-writer-game.md)); record time–space band `SAT ∉ TimeSpace(n log^a n, n / log^{1.718a + 6.155} n)` ([note](notes/alternating-native-speedup-and-checkpoint-tables.md)); `Ω(N / log² N)` nonlinear word steps on every guarded-SAT file via exact `ℤ[ω]` Fourier analysis ([note](notes/nonlinear-guarded-sat-and-private-handoffs.md)).
- **Route A & Route B/C formal milestones:** End-to-end Valiant 1977 depth reduction + universal `𝔽_2` Möbius-cutoff non-rigidity ([note](notes/route-a-valiant-depth-reduction-and-mobius-rigidity.md)); exact 3-way `𝔽_2` slice-rank multiplicativity (`> 2^{n(n-1)}` vs `(1 + n(n+1)/2)^n` over `𝔽_3`, [note](notes/route-a-slice-rank-multiplicativity-and-superadditive-threshold.md)); constructive Beneš permutation routing via involution-pair 2-coloring ([note](notes/locally-indexed-forecast-and-packed-band-transfer.md)); all 7 structural barriers `(a)–(g)` ([overview](notes/what-any-proof-of-superlinear-sat-time-must-get-past.md)).
- **Frozen archive:** 6-instruction control-map sweep frozen at `97.10%` ([ledger v22](notes/moonshot-campaign-master-ledger-v22.md)); 100% of active effort is on Domino-Chain frontier attacks.

---

## What's Next (Domino Attack Cycle #2 — Bypass Chains 5, 6, & 7)

1. **Chain 5 (Bypass of Chain 1):** Exploit `3-SAT`-solver trace structure on locally-indexed UNSAT formulas `F_x` (non-DRG / reusable sub-traces) or `O(1)`-ISA algebraic-mixing limits to compress `Y_m` past the DRG barrier.
2. **Chain 6 (Bypass of Chain 2):** Attack Cook–Mertz's `d^h` super-exponential time wall (`2^{o(log² T / log log T)}`-time catalytic/algebraic space compression) or non-black-box `Σ_k` RAM speedups beating `(log T)^{3k}`.
3. **Chain 7 (Bypass of Chain 4):** Test **non-Kronecker** explicit operators (`[det(A) ≡ 0 (mod 3)]`, `[Tr(A B C) ≡ 0 (mod 3)]`, Reed–Solomon / Goppa / expander-twisted bilinear forms) that resist `𝔽_{2^r}`-butterfly collapse for `𝔽_2` rigidity / nonlinear Route A invariants.

---

## Repository & Verification

- **Master Frontier Map:** [notes/domino-chains-to-superlinear-3sat.md](notes/domino-chains-to-superlinear-3sat.md) · **Layout:** [notes/](notes), [lean/](lean), [audits/](audits), [JOURNAL.md](JOURNAL.md).
- **Verify layout & links:** `python3 tools/check.py --skip-run` · **Verify any Lean proof:** `lean lean/<File>.lean` (Lean 4.19.0, zero external libraries).
