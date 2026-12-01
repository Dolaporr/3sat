# Live-Segment Snapshot Queries & Cross-Block Producers — Pure Lean 4 Kernel Verification (Batch 174)

- **Lean proof:** [LiveSegmentSnapshotQueriesAndCrossBlockProducers.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/LiveSegmentSnapshotQueriesAndCrossBlockProducers.lean) (`1,231` pure Lean 4.19.0 core lines, **0 imports**, **0 warnings**, **0 axioms/sorry/admit/Classical**)
- **Independent audit:** [live_segment_snapshot_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/live_segment_snapshot_audit.py) (**ALL 4 CHECKS PASSED**)
- **Supersedes (choice-free, zero-import):**
  - [CrossBlockProducers.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/CrossBlockProducers.lean) (`153` lines, `import Std`)
  - [LiveSegmentReads.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/LiveSegmentReads.lean) (`126` lines, `import Std`)
- **Formalizes:** [live-segment-snapshot-queries.md](file:///home/ubuntu/np/sat-goal-nov28-q4/notes/live-segment-snapshot-queries.md)

## Milestone

Batch 174 pushes the cumulative zero-import pure Lean 4 kernel library past **`140,000` lines** (`140,091` lines across `174 / 174` standalone proofs).

## Verified Architecture (6 Sections)

1. **Incoming-Read Determinism & Segment Algebra (§1):**
   - `sameObservationIff`: Two initial memories induce identical observed words, final control state, and outgoing writes across a segment `S` **if and only if** they agree on every address in `incomingReads S` (`agreeOnIncoming`).
   - `run_finalMem_eq_finalWrite`, `run_append_composition`, `incoming_append_iff`: Exact final-write overlay and two-segment concatenation algebra.
2. **Cross-Block Producer Authentication Without Whole-Memory Endpoints (§2):**
   - `producerSound` & `producerComplete`: Every incoming read of block `j` is uniquely authenticated by its last prior writing block `p < j` (or initial memory if none), with zero intermediate overwrites.
   - `beforeReadIff` & `wrongValueBeforeReadIff`: Defect-localization equivalences proving that any disagreement with genuine execution manifests as an explicit local cross-block producer defect.
   - `canonical_blocks_defect_free_genuine`: Full multi-block induction proving that a defect-free cross-block transcript agrees identically with genuine sequential RAM execution — **without** any whole-memory snapshot check at block boundaries.
   - `cross_block_wordCost`: Exact word-cost accounting for cross-block handoffs.
3. **Single-Event Challenged Canonical Log Verification (§3):**
   - `canonicalReplayAux` & `LogLocallyValid`: Verifies that a logged transcript matches genuine canonical replay iff every local step satisfies `LogLocallyValid` (`checked_log_eq_canonical_replay` & `canonical_replay_passes_log_check`), eliminating the multiplicative `g · q` replay overhead.
4. **Shared-Bank Window Collapse Budget & Hard Full `w`-Window Existence (§4):**
   - `shared_bank_window_collapse_budget`: Proves that whenever `e_κ < e_γ < m` and `e_θ < m`, the combined witness + shared bank + certificate verification cost collapses to `O(2^{e_dom})` with `e_dom = max(m - e_γ + e_κ, max(e_γ, e_θ)) < m`.
   - `hard_full_w_window_exists_with_bank`: Choice-free finite existence theorem yielding a hard full `w`-window `[1 + j* · w, 1 + (j* + 1) · w)` at **every** internal time of which the minimal live-segment snapshot/cut cost exceeds `K`.
5. **Honest-on-Genuine Predictors, Exception Directories & Baseline Error Lower Bounds (§5):**
   - `honest_on_genuine_eq_runSeg`: Any predictor honest on the genuine incoming trajectory replays `runSeg` identically.
   - `repairedPred_eq_mem_of_patch`: Patching a baseline predictor with an exception directory covering its disagreements restores exact honesty.
   - `baseline_predictor_error_lb` & `most_frequent_word_misses_many`: Counting lower bounds showing that any constant/baseline predictor incurs at least `Ω(N^κ / log N)` mispredicted incoming words (or `≥ M - f_max` errors on any multi-valued incoming stream).
6. **Strictly-Sorted Binary Search & Executable 3-Block Witness (§6):**
   - `sortedBSearch`, `sortedBSearch_steps_le`, `sortedBSearch_some_sound`, `sortedBSearch_complete`: Full constructive verification of exception-directory lookup in `≤ ⌈log₂(e + 1)⌉` steps.
   - `sample_3block_ram_verified` & `live_segment_snapshot_package`: Kernel-checked 6-step, 3-block RAM witness and unified master theorem package.

## Honest Scope Distinction

This batch proves **conditional** hard-window / live-segment snapshot query bounds (under diagonal / collapse assumptions against a shared sublinear bank and short segment certificates), along with **unconditional** structural soundness/completeness of cross-block producer authentication, single-event log checking, predictor repair, and `O(log e)` sorted directory search. It does **not** by itself yield an unconditional superlinear `3-SAT` time lower bound on unrestricted word RAMs.
