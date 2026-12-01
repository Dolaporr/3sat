# Persistent Snapshot Query Tradeoffs, Writable-RAM Cache-Read Rank Bounds, & Adaptive Single-Pin SAT Verdicts

**Batch 181 (Wave 30 Moonshot #1)** — Pure Lean 4.19.0 core formalization (`990` lines, zero imports, zero warnings):
- Proof: [`lean/PersistentSnapshotCacheReadsAndAdaptiveVerdicts.lean`](../lean/PersistentSnapshotCacheReadsAndAdaptiveVerdicts.lean)
- Audit: [`audits/persistent_snapshot_cache_adaptive_audit.py`](../audits/persistent_snapshot_cache_adaptive_audit.py) (**ALL 4 CHECKS PASSED**)

## What Was Kernel-Verified

This file supersedes `lean/PersistentSnapshotIntervals.lean` and kernel-verifies all three interconnected unrestricted-RAM memory-query theorems from:
- `notes/persistent-snapshot-query-cost.md`
- `notes/one-sat-verdict-with-arbitrary-cache-reads.md`
- `notes/adaptive-single-pin-sat-verdicts.md`

### 1. Persistent Variable-Clock Snapshot Query Tradeoff
- `jump_window_arithmetic`: For `1 ≤ q ≤ U` and `4 * U ≤ J`, establishes `w = J / (4 * U) ≥ 1`, `2 * w ≤ J / q`, and `J ≤ 4 * ((J / q + 1) / 2) * q`.
- `greedy_checkpoint_schedule_exists`: Whenever every `w`-window inside `(0, E)` contains a `(K, λ, U)`-cheap time `(s_t + λ) * q_t ≤ K`, constructs a valid variable-clock checkpoint schedule partitioning `[0, E]`.
- `greedy_schedule_budget_bounds` (**Equation (3)**): Proves BOTH cleared-integer bounds simultaneously:
  - Total paid description budget: `paidCostSum s lam segs * J ≤ 4 * K * E + K * J`
  - Segment count: `(segs.length - 1) * J ≤ 4 * E * U`
- `persistent_hard_window_exists`, `pure_bit_time_product_from_hard`, & `uncapped_window_exceeds_K`: Choice-free finite existence of a full `w`-window of consecutive internal times at EVERY one of which `(s_t + λ) * q_t > K` (giving pure bit-time product `2 * s_t * q_t > K` under `2 * λ * U ≤ K`, and uncapped `(s_t + λ) * q_t > K` for `q_t > U = K / λ`).

### 2. Arbitrary Cache Reads & Writable RAM Cuts
- `translated_evaluation_set_averaging`: Exact double-counting identity `∑_{z < M} |(T + z) ∩ E| = |E| * |T|` over `ℤ / Mℤ`, yielding a shift `z*` with `|E| * |T| ≤ M * |(T + z*) ∩ E|`.
- `hamming_balls_disjoint_of_distance` & `hammingBallVol_ratio_cleared`: Triangle-inequality disjointness of `h`-balls when `2 * h < Δ`, plus the cleared-integer Hamming ball volume growth bound `(j + 1) * V_p(n, j + 1) ≤ ((j + 1) + (p - 1) * (n - j)) * V_p(n, j)`.
- `boxed_cache_read_ineq`: `|E| * (p ^ r * V(h)) ≤ M * (2 ^ s * V(h + D))`.
- `public_subset_biased_averaging` & `mutable_cut_replay_sound`: Cleared-integer `q`-biased public-address sampling (`|E| * num^ρ * (den - num)^α ≤ den^(ρ + α) * retained(S*)`) and inductive soundness of mutable-RAM suffix replay honoring suffix stores > cut dictionary > pristine public words.

### 3. Adaptive Single-Pin SAT Verdicts With Persistent Workspace
- `single_target_adaptive_exact_opt`: For even `m = 2 * half` and `q ≤ half`, EVERY `q`-probe adaptive strategy succeeds on `≤ half + q` targets, and probing `q` same-parity positions attains `= half + q` identically.
- `deferred_decision_factorial_split`: Exact factorial fiber conservation `fact k = k * fact (k - 1)`.
- `adaptive_hit_base_cleared` & `adaptive_markov_threshold`: Cleared-integer hit-tail base `< 1/2` (`2 * 12 * 128 < 32 * 127`) and exact Markov threshold `Δs * Ω ≤ 2 * H * s`.

## Scope & Scientific Honesty
These results formalize the exact combinatorial, algebraic, and replay cores of persistent snapshot query tradeoffs, writable-RAM cache-read rank bounds, and adaptive single-pin SAT verdicts. They establish conditional and structural lower bounds on snapshot/cache/adaptive-query decoders rather than an unconditional superlinear `3-SAT` time lower bound on unrestricted word RAMs.
