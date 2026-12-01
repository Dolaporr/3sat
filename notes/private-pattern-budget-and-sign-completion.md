# Private-Pattern Robustness Budget, 63-Hole Sign Completion, & Characteristic-2 Cubic Witness-Slice Bounds (Batch 177)

- **Lean proof:** [PrivatePatternBudgetAndSignCompletion.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/PrivatePatternBudgetAndSignCompletion.lean) (`1,744` pure Lean 4.19.0 core lines, **0 imports**, **0 warnings**, **0 axioms/sorry/admit/Classical**)
- **Independent audit:** [private_pattern_budget_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/private_pattern_budget_audit.py) (**ALL 4 CHECKS PASSED**)
- **Completely replaces ALL THREE Mathlib-only upstream files in zero-import pure Lean 4.19.0 core:**
  - [PrivatePatternBudget.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/upstream-checks/PrivatePatternBudget.lean) (`274` lines, Mathlib)
  - [AdversarialSignCompletion.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/upstream-checks/AdversarialSignCompletion.lean) (`68` lines, Mathlib)
  - [AffineWitnessSlice.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/upstream-checks/AffineWitnessSlice.lean) (`49` lines, Mathlib)
- **Kernel-verifies the companion results in:**
  - [private-clauses-in-complete-signed-triple-families.md](file:///home/ubuntu/np/sat-goal-nov28-q4/notes/private-clauses-in-complete-signed-triple-families.md)
  - [every-affirmative-run-reads-almost-every-complete-sat-support.md](file:///home/ubuntu/np/sat-goal-nov28-q4/notes/every-affirmative-run-reads-almost-every-complete-sat-support.md)
  - [piecewise-quadratic-clauses-with-resistant-model-addresses.md](file:///home/ubuntu/np/sat-goal-nov28-q4/notes/piecewise-quadratic-clauses-with-resistant-model-addresses.md)

## Verified Architecture (4 Sections)

1. **§1. Sauer–Shelah Robustness Budget & Quadratic Pivotal-Clause Bound (Replaces `PrivatePatternBudget.lean`):**
   - `budget_split`: Coordinate splitting along `z < n` satisfies **`|budget(n, side w z 0, b)| + |budget(n, side w z 1, b)| ≤ |budget(n, w, b)|`** via exact inclusion-exclusion and disjoint bit-insertion promotion `s ↦ insertBit z s`.
   - `minority_cover` & `split_exists`: Under `RareCover x n u k b`, any sublist `w ⊆ u` with `(k + 1) b < |w|` admits a coordinate `z < n` with BOTH sides `> b`.
   - `weighted_budget`: Strong induction on `|w|` proving **`|w| ≤ (k + 1) * b * |budget(n, w, b)|`**.
   - `signed_complete_bound`: For any complete unsatisfiable signed `k`-CNF (`k > 0`) on `n` variables and any multiset `u` with simultaneous violation cap `≤ b` per `k`-subset, **`|u| ≤ (k + 1) * b * ∑_{j < k} C(n, j)`**.
   - `pivotal_count`: Every complete unsatisfiable signed `k`-CNF on `n` variables has at most **`(k + 1) * ∑_{j < k} C(n, j)`** pivotal clauses (`4 · (1 + n + C(n, 2))` for `k = 3`).
2. **§2. Adversarial Sign Completion & 63-Hole Local Unsatisfiable Completion (Replaces `AdversarialSignCompletion.lean`):**
   - `choose_sign`: Greedy 8-pattern projection eliminates at least `1/8` of surviving rows (`≤ 7 * |rows| / 8`).
   - `fix_signs`, `sauer_clique_budget_and_kill_63_numeric`, `kill_sixty_three`: Verifies the exact Sauer-clique initial bound **`17,956 + 63 + 325 + 130 + 195 + 42 + 47 = 18,758`**, exact last 7 steps `7, 6, 5, 4, 3, 2, 1, 0`, and **`trimmed 63 18758 = 0`**, eliminating ALL rows in `63` queries (forcing every positive certificate / accepting RAM run to read at least `C(v, 3) - 62` complete 3-SAT records!).
   - `coreBucketSum_benchmarks`: Verifies the stabilization lower-bound sum `∑_{b ∈ {0,1}^{k-1}} (k - |b|) = (k + 1) * 2^(k - 2)` (`3, 8, 20, 48, 112`).
3. **§3. Characteristic-2 Cubic APN Derivative Fiber & Isolated Collision Budget (Replaces `AffineWitnessSlice.lean`):**
   - Zero-import `Char2Field K` structure (instantiated concretely on BOTH `𝔽_4` and `𝔽_8`!):
     - `cube_difference`: `(x + h)^3 + x^3 = h * (x^2 + h * x + h^2)`;
     - `cube_difference_fiber` & `f8_cubic_apn_exact_two_to_one`: For `h ≠ 0`, exact 2-to-1 fiber `x = y ∨ x = y + h`;
     - `isolated_budget`: Duplicate-free list collision budget `|points| ≤ |directions| * cap + (|errors| + |cuts|)`.
4. **§4. Forbidden `6 × 6 × 6` Private Grid & `8/25` Resampling Contradiction:**
   - `forbidden_6x6x6_grid_cleared_arithmetic`: Cleared-integer verification of `2 · 6 - 2 = 10`, `11 · 25 < 8 · 36`, `5 · 625 < 12 · 272`, `2p(25 - p) ≥ 272` on `[8, 17]`, and `25 < 216`.

## Honest Scope Distinction

These theorems price input sensitivity, positive certificate complexity (`C(v, 3) - h_*`, matching `Ω(N / log N)` packed-scan RAM time), pivotal-clause density (`O(n^{k-1})`), and characteristic-2 cubic APN derivative fibers for complete signed `k`-CNFs and witness-address families. They do **not** yield an unconditional superlinear `3-SAT` time lower bound on unrestricted word RAMs.
