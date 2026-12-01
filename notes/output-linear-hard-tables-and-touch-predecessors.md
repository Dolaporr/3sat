# Output-Linear Hard Truth Tables, Multi-Address Touch-Predecessor Authentication, and Last-Writer-Free Predictor Obstruction (Batch 168)

Zero-import pure Lean 4.19.0 core formalization of
[output-linear-hard-tables.md](output-linear-hard-tables.md), completely superseding the 66-line `import Std` / `Classical` stub `lean/TouchPredecessors.lean`:

- **Proof:** [OutputLinearHardTablesAndTouchPredecessors.lean](../lean/OutputLinearHardTablesAndTouchPredecessors.lean) (`1,160` lines, 0 imports, 0 Std, 0 Classical, 0 forbidden tokens, 0 warnings)
- **Audit:** [output_linear_hard_tables_audit.py](../audits/output_linear_hard_tables_audit.py) (`ALL 4 CHECKS PASSED`)

## Kernel-Verified Results

1. **Multi-Address Chronological Memory Authentication via One Touch-Predecessor per Event — Without Sorting (§1):**
   - `consecutive_touch_ranks` & `single_addr_checked_replies`: Choice-free pure-`Nat` replacements of `TouchPredecessors.lean`.
   - `pred_is_exact_last_touch`: Proves directly on global timestamps `0 .. T - 1` (with NO sorting!) that backward/same-address validity plus pairwise distinctness of `(addr, pred)` claims (verifiable by a single guessed pair) forces every step `t < T` to point to its exact immediately preceding access at `addr(t)`.
   - `global_trace_pred_auth_exact`: Soundness across the full multi-address deterministic RAM — every controller state, effective address, loaded word, and post-access word is uniquely locked to `trueRamState R t`.
   - `honest_trace_passes_pred_auth` & `spurious_null_breaks_soundness`: Completeness of the online last-touch dictionary, plus an explicit 2-step counterexample proving why two null heads at the same address must be forbidden.

2. **Single-SAT-Call Diagonal Contradiction & Universal Evaluator Lower Bound (§2):**
   - `diagonal_source_strict_unsat`: On the self-referential padded verifier code `x`, the bounded signed source formula `F_x` is unconditionally UNSAT and no branch signals in clock `h`, so its genuine rejecting trace table `Y_m` exists.
   - `diagonal_evaluator_lb` & `evaluator_lb_threshold_cleared`: Every universal evaluator computing `Y_m` satisfies `H_cap < s + q` whenever `(C_sat + C_ov) · (defectLen(n₀, H_cap, 0, L))^k ≤ h`.

3. **Exact Arity-to-Padding Exponents (`2^{m / k²} / m^{O(1)}` for `k = 1, 2, 3`) & Gate-List Transfer (§3):**
   - `padding_clock_fits_in_M`: Proves `h^k · 2^{B₀ L_m} ≤ 2^m = M` (`T = O(M / m²)`), ensuring the genuine `(T + 1)`-row trace fits inside `M` bits and is emitted in `O(M / log M)` word steps.
   - `hardness_exponent_k_sq_cleared` & `linear_quadratic_cubic_numerators`: Proves `H^{k²} ≤ 2^{m - B₀ L_m - D k} → H^k ≤ h` in pure cleared `Nat` arithmetic, certifying the exact numerators `2^m`, `2^{m/4}`, and `2^{m/9}` for linear (`k = 1`), quadratic (`k = 2`), and cubic (`k = 3`) SAT, alongside `n0_strictly_below_clock_root` (`n₀^{k+1} ≤ h` for `D > k`).
   - `gate_list_circuit_hardness_transfer`: Transfers `H < s + q` to bounded-fan-in Boolean circuit size `H < (C_enc · L_g + C_eval) · (g + m)`.

4. **Last-Writer-Given-For-Free Window Predictor Obstruction Under Linear SAT (§4):**
   - `last_writer_exact_schedule`: Formalizes the `O(M)` constant-verdict copy-and-scan RAM with exact arithmetic-progression last-writer timestamps `t_copy(i) = t_copy0 + P_copy · i`.
   - `consecutive_cut_gap_le_2w`, `interior_covered_by_cut_within_2w`, `pow2_window_collapse_budget`: Proves that choosing one cut per disjoint full `w`-window yields gaps `≤ 2w`, fringes `< 3w`, and global recovery cost `s_tot + q_tot ≤ (5 + 4 C_rec · polyL) · 2^{\max(m - e_γ + e_κ, e_γ)}`.
   - `last_writer_free_hard_window_exists`: Choice-free proof that under linear SAT, there EXISTS a full `w`-window of consecutive scan start times at **every** one of which predicting incoming loads over the next `≤ 2w` steps requires `s + q > M^κ`, even when the exact writing timestamp of every load is given for free!
