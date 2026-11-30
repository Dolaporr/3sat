# Fortune's Theorem (1979) & Mahaney's Theorem (JCSS 1982): No Sparse `co-NP`-Hard or `NP`-Hard Set Unless `P = NP`

**Wave 18 — Batch 123 (Moonshot #2: Structural Complexity & Sparsity Obstructions for `3-SAT`, `82,825` cumulative pure Lean 4 lines!).**

Formalized 100% constructively in pure Lean 4.19.0 core (ZERO imports, ZERO Mathlib, ZERO Classical axioms, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO warnings) in [MahaneyAndFortuneSparseNpHardness.lean](../lean/MahaneyAndFortuneSparseNpHardness.lean) (`1,051` lines) and verified by [mahaney_fortune_sparse_np_audit.py](../audits/mahaney_fortune_sparse_np_audit.py).

## 1. Main Machine-Verified Results

1. **Constructive Sparse Pigeonhole (`exists_false_of_nodup_gt_sparse`):** If `S : Nat → Bool` satisfies `countFin U S ≤ B` and `L : List Nat` has `L.Nodup`, `∀ y ∈ L, y < U`, and `B < L.length`, constructs an explicit `y ∈ L` with `S y = false`.
2. **Fortune's Theorem (1979, `fortune_sparse_conp_hard_decides_sat`):**
   - Given any many-one reduction `f` from `co-SAT` on intervals to a `B`-sparse set `S`, the width-`B` deduplicated self-reduction tree solver `fortuneSolve n B sat f` splits intervals, deduplicates by `f`, and immediately accepts whenever `> B` distinct targets appear at any level.
   - Decides `SAT` on `2^n` assignments **exactly** while expanding at most `2 * B * n` intervals (`O(n * B)` time).
3. **Mahaney's Theorem (JCSS 1982 / Ogiwara–Watanabe Interval Pruning, `mahaney_sparse_np_hard_decides_sat`):**
   - Given any `Left-SAT` many-one reduction `g` into a `B`-sparse set `S` (`S (g a) = true ↔ ∃ w ≥ a, sat w = true`), `mahaneySolve n B sat g` maintains a strictly ordered disjoint frontier of `≤ B` intervals (`OrderedIvs`, `pruneToBound_length_le`) preserving the **global maximum satisfying assignment `wMax`** (`mahaney_pruneOne_preserves_maxSat`):
     - On any collision `g l_i = g l_j` (`i < j`), deletes `[l_i, r_i)` (since `wMax ∈ [l_i, r_i)` would imply a strictly larger witness `w' ≥ l_j ≥ r_i > wMax`!).
     - When all `> B` left endpoints map to distinct targets, deletes the rightmost interval `[l_last, r_last)` (by sparsity + monotonicity of `Left-SAT`).
   - Decides `SAT` on `2^n` assignments **exactly** in `n` halving rounds (`O(n * B^2)` queries to `g`).
4. **Live Kernel Witness (`sample_fortune_and_mahaney_verified`):** Verified on `n = 4`, `B = 3` (`S = {2, 7, 13}`) for both SAT and UNSAT instances.

## 2. Verification

- Lean 4.19.0 proof: [MahaneyAndFortuneSparseNpHardness.lean](../lean/MahaneyAndFortuneSparseNpHardness.lean) (`1,051` lines, exit `0`, zero warnings).
- Pure-Python audit (all 3 checks passed, `200/200` adversarial reductions): [mahaney_fortune_sparse_np_audit.py](../audits/mahaney_fortune_sparse_np_audit.py).
