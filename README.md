# Superlinear 3-SAT Time on Unrestricted RAMs

**Goal:** Prove (or map the exact barriers to) an unconditional superlinear time lower bound (`ω(n)`) for explicit 3-SAT on an unrestricted deterministic logarithmic-word RAM with arbitrary workspace.

**Current status:** Still **open** — nothing here proves `3-SAT ∉ DTIME_RAM(O(n))` unconditionally. We have built a **167,498-line, zero-import pure Lean 4.19.0 proof library** (`200 / 200` standalone proofs, zero Mathlib, zero `sorry`/`axiom`) verifying every known restricted-model separation, structural barrier, and quantitative breakthrough threshold.

---

## What's Been Done

- **200 standalone pure Lean 4 proofs (`167,498` lines, Wave 33):** All proofs check under bare Lean 4.19.0 core with independent Python audits. See [Master Ledger v35](notes/moonshot-campaign-master-ledger-v35.md) and [JOURNAL.md](JOURNAL.md).
- **All 7 structural barriers `(a)–(g)` machine-verified:** Unbounded-code `O(N)` ceiling, relativization, multilinear-extension algebrization, snapshot-checkpoint saturation, PC-degree vs RAM, 2-plane grates / 3-page segregators, and per-path capacity / conditional degree / `MUX` indirect-load collapse ([overview](notes/what-any-proof-of-superlinear-sat-time-must-get-past.md)).
- **100% of legacy Mathlib `upstream-checks/` & legacy `Std`+`Classical` stubs replaced** (`14 / 14` files + `lumina-rank-two` + `AvoidanceTableBlocks`, `WeightedParityVote`, `LinearElimination`, `WordCutTravel`, etc.) with zero-import pure Lean 4.19.0 core proofs.
- **Finite 6-instruction control-map sweep frozen** at `97.10%` (`321,468 / 331,066` classes, [archived ledger](notes/moonshot-campaign-master-ledger-v22.md)); 100% of active effort is on unrestricted-RAM moonshots.

---

## Interesting Results (Kernel-Verified)

- **Unconditional superlinear unrestricted-RAM separation (higher alternation):** `A_RAM ∉ DTIME_RAM[o(N · log log N)]`, proved via constructive Paul–Tarjan–Celoni `O(m / log m)` DAG pebbling + Named-Writer game — non-relativizing and non-algebrizing ([note](notes/dymond-tompa-pebbling-and-named-writer-game.md)).
- **Record unrestricted-RAM time–space band:** `SAT ∉ TimeSpace(n · log^a n, n / log^{1.71828175 a + 6.15484525} n)` with exact zero-rounding integer arithmetic, plus an all-lengths, both-verdicts `≥ ε_A N` space band for linear-time `U_RAM` solvers ([note](notes/alternating-native-speedup-and-checkpoint-tables.md)).
- **Polynomial hybrid tape+scratch bound:** `SAT ∉ O(n^{1.082})` on a planar tape plus `T^{1/4}` random-access scratch words, with exact saturation wall `ω = 1/d` ([note](notes/mixed-tape-williams-schedule.md)).
- **Exact `𝔽_2`-vs-`𝔽_3` 3-way slice-rank multiplicativity & `k`-way cut ceiling (Route A):** Constructive proof of Tao's diagonal slice-rank theorem over *every* field and exact 3-way `𝔽_2` Möbius diagonalization giving `sliceRank_{𝔽_2}(T_n^{⊗ n}) = (c₁(n) + c₂(n) + 1)^n > 2^{n(n-1)}` (zero asymptotic collapse!) vs `tensorRank_{𝔽_3} ≤ (1 + n(n+1)/2)^n` — yet *every* `k`-way subadditive cut recurrence still caps at `O(N log N)`, pinning Route A's breakthrough to non-subadditive `K ≥ 3` / `K ≥ 4` energy invariants ([note](notes/route-a-slice-rank-multiplicativity-and-superadditive-threshold.md)).
- **Exact All-`(T, A, V)` RAM memory-history unique-witness theorem:** Generalizes exact-network RAM simulation to all trace lengths, address/value spaces, and initial memories (`c*_net(k) = 1 + γ_k`) ([note](notes/route-a-characteristic-sensitive-invariants-and-ram-simulation.md)).
- **Exact Eisenstein `ℤ[ω]` Fourier bound on nonlinear RAM steps:** Proves `|H|² ≤ 4 · 3^t` with zero floats/reals, forcing `Ω(N / log² N)` nonlinear word operations on every guarded-SAT file of *both* verdicts, plus `Ω(N / log log N)` private-prediction handoff mistakes ([note](notes/nonlinear-guarded-sat-and-private-handoffs.md)).
- **Whole-output hard-table avoidance, Lautemann covering, & Vandermonde threshold:** Choice-free hard-table block avoidance, constructive Lautemann `Σ₂` shift covering, `(2k+1)^k < 2(2k)^k` clock acceleration, and exact `L - k + 1` unread-word threshold over every field ([note](notes/whole-output-avoidance-and-hard-table-blocks.md), [note](notes/uniform-range-avoidance-and-vandermonde-threshold.md)).
- **Parity-witness repair (`≤ 3^r`), multilevel `F^r`-checkpoint elimination, & `k`-tape head-span:** Weighted majority repair + sound/complete `≤ 3^r` clause branching + toggle-sensitivity obstructions (`2H + 3t Δ ≥ P_min`), constructive `O(√(L log H))` multilevel checkpoint alternation trading, deterministic 2-party RAM handoff rectangles, `k`-tape head-span lower bound `∑ cutEvents ≤ (k+1)T + ∑ span`, and 4-color expander linear cut obstruction `m ≤ 40·boundary` ([note](notes/weighted-parity-repair-and-defect-exponent.md), [note](notes/linear-quantifier-elimination-and-ram-travel-bounds.md)).
- **Nonuniform ASCII 3-SAT bounds & compiler walls:** `Ω(N^3 / (log^2 N log log N))` De Morgan formulas, `Ω(N^2 / log^2 N)` deterministic BPs ([note](notes/ascii-3sat-formula-and-bp-size-bounds.md)); count-preserving compilers forced to `Ω(s log² s)` and one-guess compilers capped at `v > 2.40909 · g` ([note](notes/route-ab-breakthrough-thresholds-and-compact-compilers.md)).

---

## What's Next (Wave 34 Moonshot Frontier)

1. **Route A — Non-subadditive characteristic-2 global invariants:** Move past `k`-way subadditive cuts by testing Valiant depth-reduction + characteristic-2 matrix rigidity / wire-degree-volume coupling / multi-layer bilinear circuit bounds on `[AB = C over 𝔽_3]` toward the `d² (log d)^K` (`K ≥ 3` linear / `K ≥ 4` journal) threshold.
2. **Route B — Locally bit-indexed delayed-forecast & packed-band reductions:** Formalize and push locally indexed delayed-forecast formulas, packed-band transfer, and non-parsimonious `o(s log s)` compilers (`β + a < 1`, bypassing `B ≤ v`), alongside output-linear hard tables and rare approximate outputs.
3. **Route C — Guarded coloring & internal-computation charges:** Formalize guarded coloring on one free lane and search for an internal-computation charge (beyond memory distance) that forces `ω(n)` steps on unrestricted word RAMs.

---

## Repository & Verification

- **Layout:** [notes/](notes) (research notes), [lean/](lean) (standalone Lean 4.19.0 proofs), [audits/](audits) (Python/C++ audits), [RESULTS.md](RESULTS.md), [JOURNAL.md](JOURNAL.md), [research-steering.md](research-steering.md).
- **Verify layout & links:** `python3 tools/check.py --skip-run`
- **Verify any standalone proof:** `lean lean/<File>.lean` (requires Lean 4.19.0; zero external libraries needed for all 200 campaign proofs).
