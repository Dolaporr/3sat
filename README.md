# Superlinear 3-SAT Time on Unrestricted RAMs

**Goal:** Prove (or map the exact barriers to) an unconditional superlinear time lower bound (`ω(n)`) for explicit 3-SAT on an unrestricted deterministic logarithmic-word RAM with arbitrary workspace.

**Current status:** Still **open** — nothing here proves `3-SAT ∉ DTIME_RAM(O(n))` unconditionally. We have built a **159,743-line, zero-import pure Lean 4.19.0 proof library** (`195 / 195` standalone proofs, zero Mathlib, zero `sorry`/`axiom`) verifying every known restricted-model separation, structural barrier, and quantitative breakthrough threshold.

---

## What's Been Done

- **195 standalone pure Lean 4 proofs (`159,743` lines, Wave 32):** All proofs check under bare Lean 4.19.0 core with independent Python audits. See [Master Ledger v34](notes/moonshot-campaign-master-ledger-v34.md) and [JOURNAL.md](JOURNAL.md).
- **All 7 structural barriers `(a)–(g)` machine-verified:** Unbounded-code `O(N)` ceiling, relativization, multilinear-extension algebrization, snapshot-checkpoint saturation, PC-degree vs RAM, 2-plane grates / 3-page segregators, and per-path capacity / conditional degree / `MUX` indirect-load collapse ([overview](notes/what-any-proof-of-superlinear-sat-time-must-get-past.md)).
- **100% of legacy Mathlib `upstream-checks/` replaced** (`14 / 14` files + `lumina-rank-two` + legacy `Std` proofs) with zero-import pure Lean 4.19.0 core proofs.
- **Finite 6-instruction control-map sweep frozen** at `97.10%` (`321,468 / 331,066` classes, [archived ledger](notes/moonshot-campaign-master-ledger-v22.md)); 100% of active effort is now on unrestricted-RAM moonshots.

---

## Interesting Results (Kernel-Verified)

- **Unconditional superlinear unrestricted-RAM separation (higher alternation):** `A_RAM ∉ DTIME_RAM[o(N · log log N)]`, proved via constructive Paul–Tarjan–Celoni `O(m / log m)` DAG pebbling + Named-Writer game — genuinely non-relativizing and non-algebrizing ([note](notes/dymond-tompa-pebbling-and-named-writer-game.md)).
- **Record unrestricted-RAM time–space band:** `SAT ∉ TimeSpace(n · log^a n, n / log^{1.71828175 a + 6.15484525} n)` with exact zero-rounding integer arithmetic, plus an all-lengths, both-verdicts `≥ ε_A N` space band for linear-time `U_RAM` solvers ([note](notes/alternating-native-speedup-and-checkpoint-tables.md)).
- **Polynomial hybrid tape+scratch bound:** `SAT ∉ O(n^{1.082})` on a planar tape plus `T^{1/4}` random-access scratch words, with exact saturation wall `ω = 1/d` ([note](notes/mixed-tape-williams-schedule.md)).
- **Nonuniform ASCII 3-SAT lower bounds:** `Ω(N^3 / (log^2 N log log N))` De Morgan formulas, `Ω(N^2 / log N)` full-basis formulas, `Ω(N^2 / log^2 N)` deterministic BPs, and `Ω(N^{3/2} / log N)` nondeterministic/parity BPs ([note](notes/ascii-3sat-formula-and-bp-size-bounds.md)).
- **Exact `𝔽_2`-vs-`𝔽_3` Möbius rank gap & `O(N log N)` balanced-cut ceiling (Route A):** Over `𝔽_2`, `[⟨x, y⟩ ≡ 0 (mod 3)]` has exact Möbius rank `c₁ + c₂ + 1 ≥ (2/3) 2^d` (forcing `≥ d` crossing wires on every `𝔽_2` cut) vs quadratic `≤ 1 + d(d+1)/2` over `𝔽_3` — yet *every* subadditive balanced-cut rank potential is proved capped at `O(N log N)` (`K = 1`) ([note](notes/route-a-characteristic-sensitive-invariants-and-ram-simulation.md)).
- **Exact All-`(T, A, V)` RAM memory-history unique-witness theorem:** Generalizes exact-network RAM simulation to all trace lengths, address/value spaces, and initial memories, yielding the exact threshold `c*_net(k) = 1 + γ_k` ([note](notes/route-a-characteristic-sensitive-invariants-and-ram-simulation.md)).
- **Exact Eisenstein `ℤ[ω]` Fourier bound on nonlinear RAM steps:** Proves `|H|² ≤ 4 · 3^t` with zero floats/reals, forcing `Ω(N / log² N)` nonlinear word operations on every guarded-SAT file of *both* verdicts, plus `Ω(N / log log N)` private-prediction handoff mistakes via Lindsey's bound ([note](notes/nonlinear-guarded-sat-and-private-handoffs.md)).
- **Exact Vandermonde unread-word threshold & conditional `O(N^{1+η})` refutation:** Choice-free uniform range avoidance + `(2k+1)^k < 2(2k)^k` clock acceleration (linear SAT contradicts low-space range-avoidance hardness) + exact `L - k + 1` unread-word threshold over every field ([note](notes/uniform-range-avoidance-and-vandermonde-threshold.md)).
- **Sharp phase transitions & compiler walls:** Exact modular-SAT adaptive parity allowances `16, 26, 36, 38` and minimum degree `40` ([note](notes/modular-sat-adaptive-parities-and-degree-forty.md)); count-preserving compilers forced to `Ω(s log² s)` (`B ≤ v`) and one-guess compilers capped at `v > 2.40909 · g` ([note](notes/route-ab-breakthrough-thresholds-and-compact-compilers.md)).

---

## What's Next (Active Moonshot Frontier)

Every barrier and subadditive ceiling above narrows the remaining paths to an unconditional superlinear `3-SAT` RAM bound down to three concrete targets:

1. **Route A — Non-subadditive characteristic-2 invariants (in progress, Wave 33):** Extend the `𝔽_2`-vs-`𝔽_3` Möbius separation from 2-way cuts to **3-way tensor slice rank** (`[∑ x_i y_i z_i ≡ 0 (mod 3)]` and exact Kronecker-power multiplicativity on `[(A ⊙ B) C = 0 (mod 3)]`), and search for a non-subadditive global invariant crossing the exact `3-SAT` volume threshold `vol_{𝔽_2}([AB = C over 𝔽_3]) ≥ d² (log d)^K` (`K ≥ 3` linear / `K ≥ 4` journal).
2. **Route B — Compact compilers & uniform alternation speedups:** Either construct a **non-parsimonious** locally bit-indexed RAM-to-DIMACS compiler of length `o(s log s)` (`β + a < 1`, bypassing `B ≤ v`), OR prove a non-algebrizing `k`-block alternating speedup `Σ_k TIME[o(n² / L^{3k})]` (`s > k(a + 3)`), OR push whole-output hard-table range avoidance and `NSPACE`-to-SAT quantifier elimination.
3. **Route C — Adversarial parity-defect & memory-travel frontiers:** Formalize the sharp parity-defect exponent (`c√(m log m)` linear repair vs `m^{1/2+ε} ⇒ NP = RP`) and RAM address-travel / multitape head-span obstructions to identify what genuine internal-computation charge separates unrestricted RAMs from single-pass scanners.

---

## Repository & Verification

- **Layout:** [notes/](notes) (research notes), [lean/](lean) (standalone Lean 4.19.0 proofs), [audits/](audits) (Python/C++ audits), [RESULTS.md](RESULTS.md), [JOURNAL.md](JOURNAL.md), [research-steering.md](research-steering.md).
- **Verify layout & links:** `python3 tools/check.py --skip-run`
- **Verify any standalone proof:** `lean lean/<File>.lean` (requires Lean 4.19.0; zero external libraries needed for all 195 campaign proofs).
