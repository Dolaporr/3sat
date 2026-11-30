# Batch 136 — Constructive Paul–Tarjan–Celoni / Dymond–Tompa `O(m / log m)` Pebbling & Named-Writer Truth-Claim Game

**Date:** 30 November 2026 (Wave 21, Moonshot #1)  
**Lean proof:** [`lean/DymondTompaPebblingAndNamedWriterGame.lean`](../lean/DymondTompaPebblingAndNamedWriterGame.lean) (`1,450` lines, pure Lean 4.19.0 core, zero imports / `sorry` / `admit` / `axiom` / warnings)  
**Executable audit:** [`audits/dymond_tompa_pebbling_named_writer_audit.py`](../audits/dymond_tompa_pebbling_named_writer_audit.py)

---

## 1. Strategic Role in the Unrestricted-RAM Moonshot Program

In [`notes/ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md`](ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md), the flagship unconditional non-relativizing / non-algebrizing superlinear deterministic RAM separation
$$\mathrm{DTIME}_{\mathrm{RAM}}[T] \subseteq \mathrm{ATIME}^{\text{word}}_{\mathrm{RAM}}\!\bigl[O(T / \log\log T)\bigr] \quad\Longrightarrow\quad A_{\mathrm{RAM}} \notin \mathrm{DTIME}_{\mathrm{RAM}}\!\bigl[o(N \log\log N)\bigr]$$
relied on two unproved external combinatorial dependencies (explicitly flagged in §1 & §3 of that note):

1. **Paul–Tarjan–Celoni (1977) / Dymond–Tompa (1985) `O(m / log m)` 2-person pebbling** on arbitrary in-degree-2 DAGs;
2. **Soundness and `O(h / log h)` completeness of the Named-Writer Truth-Claim Game** on write-once W-legal RAM runs.

**Batch 136 completely closes and kernel-verifies BOTH dependencies in pure Lean 4.19.0 core** with zero external axioms or imports.

---

## 2. Kernel-Verified Theorems

All theorems live in namespace `DymondTompaPebblingAndNamedWriterGame`:

### A. Pure-`Nat` Paul–Tarjan–Celoni Recurrence (`ptcBound m := 32 * m / max 1 (log2Nat m)`)
- `ptcBound_base` — for `m < 256`, `m ≤ ptcBound m` (single-move base case).
- `ptcBound_le_pow2_env` — exact power-of-2 envelope `x < 2^k → ptcBound x ≤ 32 * 2^k / (k - 1)` for `k ≥ 2` (handling the slight non-monotonicity of `m / log2Nat m` at powers of 2).
- `ptcBound_caseA_any` — for all `m ≥ 256` with `s = 2 * m / log2Nat m` and every `x ≤ m / 2 + s + 1`:
  $$2s + \mathrm{ptcBound}(x) \le \mathrm{ptcBound}(m).$$
- `ptcBound_caseB_half` — for all `m ≥ 256` with `s = 2 * m / log2Nat m` and every `x ≤ m / 2 - s + 2`:
  $$2\,\mathrm{ptcBound}(x) + 2 \le \mathrm{ptcBound}(m).$$

### B. Constructive Dymond–Tompa `O(m / log m)` 2-Person Pebbling on Arbitrary In-Degree-2 DAGs
- `dymond_tompa_interval_pebbling` — for EVERY in-degree-2 topologically ordered DAG `G : Dag2`, EVERY interval `[lo, hi)` with `lo ≤ c < hi`, and EVERY existing pebble set `P`:
  $$\mathrm{PebblerReaches}\;G\;lo\;hi\;c\;P\;\bigl(\mathrm{ptcBound}(\mathrm{edgesIn}\;G\;lo\;hi)\bigr).$$
  The proof uses strong induction on `edgesIn G lo hi` with contiguous balanced interval splitting `[lo, hi) = [lo, mid) ∪ [mid, hi)`:
  - **Base case (`m < 256`):** pebble all internal edge sources in one move (`≤ m ≤ ptcBound m`).
  - **Case A (small cut `|cross| ≤ 2s`):** pebble `cross`, forcing Challenger into either `[lo, mid)` or `[mid, hi)` (`≤ 2s + ptcBound(m/2 + s + 1) ≤ ptcBound m`).
  - **Case B (large cut `|cross| > 2s`):** both `edgesIn G lo mid` and `edgesIn G mid hi` are `≤ m/2 - s + 2`; run a 2-phase `restrictDag` strategy on `[mid, hi)` followed by pebbling the `≤ 2` crossing predecessors of the terminal vertex and recursing on `[lo, mid)` (`≤ 2·ptcBound(m/2 - s + 2) + 2 ≤ ptcBound m`).
- `dymond_tompa_pebbling_theorem` — instantiating `lo = 0, hi = N, P = []` gives `PebblerWins G c [] (ptcBound (edgesIn G 0 N))` for every `c < N`.

### C. Named-Writer Truth-Claim Game Soundness & `O(h / log h)` Completeness
- `namedWriter_sound` — **unconditional soundness**: for EVERY write-once W-legal RAM run `run : WRun sem`, every budget `k`, and every claim table `P` genuine below `c`,
  $$\mathrm{NamedWriterWins}\;\mathrm{sem}\;(\mathrm{run.stepRec}\;0)\;c\;\kappa\;P\;k \implies \kappa = \mathrm{run.stepRec}\;c.$$
  Proved by nested strong induction on `(k, c)` (robust even against duplicate/overwritten entries in `P`).
- `namedWriter_of_pebblerWins` — lifts any `PebblerWins (runStepDag run)` strategy directly into an honest winning `NamedWriterWins` strategy on `honestTable run P`.
- `namedWriter_complete_opt` — **exact `O(h / log h)` completeness**: for EVERY W-legal run `run` and step `h`,
  $$\mathrm{edgesIn}(\mathrm{runStepDag}\;\mathrm{run}, 0, h+1) \le 2h \;\wedge\; \mathrm{NamedWriterWins}\;\mathrm{sem}\;(\mathrm{run.stepRec}\;0)\;h\;(\mathrm{run.stepRec}\;h)\;[]\;(\mathrm{ptcBound}(\mathrm{edgesIn}\dots)).$$
- `sample_pebbling_and_named_writer_verified` — kernel-verified concrete witness (`decide`).

---

## 3. Audit Summary & Next Step

Running `python3 audits/dymond_tompa_pebbling_named_writer_audit.py` independently verifies:
- Static hygiene & theorem inventory (`0` forbidden tokens, all `10` core theorems present);
- Exhaustive PTC recurrence inequalities for all `m ∈ [256, 50000]` + 60 scales up to `2^31`;
- Live Dymond–Tompa Pebbler against adversarial Challenger on Butterfly-512, Grid-32×32, RandomDense-1024, and RandomDense-2048 (`0` violations, all strictly below `ptcBound(m)`);
- Live 600-step W-legal RAM run + `50/50` forged-claim attacks caught with `0` escapes.

**Next step (Batch 137):** Close the remaining two pieces of [`ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md`](ram-time-t-in-word-priced-alternating-time-t-over-log-log-t.md) in pure Lean 4: (1) 3-wise quadratic hash + exact Barrett reduction + write-once array legality, and (2) the **explicit width-bookkeeping & diagonalization** proving Consequence (A) (`A_RAM ∉ DTIME_RAM[o(N log log N)]`).
