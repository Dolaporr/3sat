# Batch 202: Output-Linear Hard Boolean Truth Tables from Fast SAT, Zero-Sort Multi-Address Predecessor Authentication, & Known-Last-Writer Scan Window Obstruction

## Summary

Batch 202 delivers a **`1,441`-line standalone pure Lean 4.19.0 core formalization** in
[`lean/OutputLinearHardTablesAndTouchPredecessors.lean`](../lean/OutputLinearHardTablesAndTouchPredecessors.lean),
independently audited by
[`audits/output_linear_hard_tables_audit.py`](../audits/output_linear_hard_tables_audit.py).

It completely supersedes the legacy `import Std` + `Classical.byContradiction` stub [`lean/TouchPredecessors.lean`](../lean/TouchPredecessors.lean) and machine-verifies the full mathematical core of [`notes/output-linear-hard-tables.md`](output-linear-hard-tables.md):
1. **Zero-sort chronological predecessor authentication** — both single-address rank/value induction AND a complete **multi-address chronological RAM trace with online last-touch dictionary annotation**, proving completeness, zero-sort soundness, full controller authentication, and the mandatory duplicate-null-head counterexample;
2. **Bounded signed universal source diagonalization & hard truth-table exponents `2^{m/k^2}/m^{O(1)}` (`k ∈ {1, 2, 3}`)** — exact cleared-exponent proofs for table fit (`h^k · 2^{B_0} ≤ 2^m`), diagonal slack (`2^{slack} · n_0^k ≤ n_0^D`), exact `k = 1, 2, 3` numerators (`2^m, 2^{m/4}, 2^{m/9}`), and Boolean circuit gate transfer; AND
3. **The known-last-writer all-zero scan window predictor obstruction** — proving that even on an all-zero unary input where the copy-then-scan schedule makes EVERY scan load's exact last-writer timestamp `t_copy + i · period` explicitly known, linear SAT STILL forces a full `w = ⌈M^γ⌉`-window in which **EVERY single start time requires `s + q > M^κ`** for any `0 < κ < γ < 1`!

## Machine-Verified Theorems

| Section | Theorem | Statement |
| :--- | :--- | :--- |
| §1 Zero-Sort Predecessor Authentication | `consecutive_predecessors_constructive`, `checkedReplies_single_addr`, `spurious_null_head_counterexample` | Choice-free strong induction proving `key i ≤ i` + injectivity on `[0, n)` forces `key i = i` and exact memory values; plus explicit counterexample showing why duplicate null heads (`key 0 = key 1 = 0`) break soundness if allowed. |
| §1 Full Multi-Address Online Dictionary | `onlineAnnotate_is_valid`, `valid_predecessor_is_true_lastTouch`, `valid_predecessor_trace_sound`, `valid_full_ram_trace_sound` | Online last-touch dictionary annotation passes all 4 local predecessor checks (`ValidPredecessorTrace`); conversely, ANY locally valid trace WITHOUT sorting satisfies `pred = lastTouchBefore` and agrees at EVERY step with `trueMem` and `runSimpleRam`. |
| §2 Diagonalization & `k ∈ {1,2,3}` Exponents | `diagonal_source_unsat_and_hard_table`, `table_fits_in_M_bits`, `hardness_exponent_scaling`, `hardness_exponent_k1_k2_k3`, `diagonal_clock_strictly_dominates`, `circuit_gate_lb_from_eval_lb` | Signed universal source diagonalization forces `¬ formulaSat`, `¬ verifierSignals`, and `clockBudget < descSize z + q`; exact cleared-exponent bounds verify `h^k · 2^{B_0} ≤ 2^m`, `qRoot^k ≤ h`, and `2^m ≤ qRoot^{k^2} · 2^{B_0 + Dk + k^2}` (`2^m, 2^{m/4}, 2^{m/9}` for `k = 1, 2, 3`). |
| §3 Known-Last-Writer Scan & Window Obstruction | `copy_then_scan_last_writer_exact`, `scan_parity_authenticates_copy`, `window_cuts_gap_and_fringe_bounds`, `locateSegment_spec`, `segment_log_unique_of_valid_predictor`, `exists_hard_w_window_every_start`, `combined_cut_advice_and_replay_budget`, `window_obstruction_exponent_gap` | Copy-then-scan yields exact known last writer `tCopy + i · period` and matching parity; if every disjoint full `w`-window had an easy cut (`≤ K`), cut gaps `< 2w` and total fringe `< 3w` would produce a global evaluator of cost `≤ (M/w)(K + A_hdr) + (3 + 2 C_seg)w + C_seg K + A_hdr`, contradicting `LB`! Hence constructively `∃ r < M/w` where EVERY start `t ∈ [rw, (r+1)w)` satisfies `minCost t > K` (`> M^κ`), with cleared exponent gap `((M/w)K + w) · 2^P ≤ M` for all `0 < κ < γ < 1`. |
