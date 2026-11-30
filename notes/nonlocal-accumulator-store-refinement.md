# Lifting `L1S1A2B2` Non-Local Accumulator-Store Superlinear Bounds to `22 / 32` (`68.75%`)

**Date:** 30 November 2026  
**Lean proof:** [`lean/NonLocalAccumStoreRefinement.lean`](../lean/NonLocalAccumStoreRefinement.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/nonlocal_accum_store_refinement_audit.py`](../audits/nonlocal_accum_store_refinement_audit.py) (all 2 checks passed)

---

## 1. Summary of Results

Refining the `32` `(a_S, v_S, op_y)` classes (`384` tuples) of the `L1S1A2B2` non-local accumulator-store barrier (`p ← p + d; x ← M[p]; y ← G(y, x); M[a_S] ← v_S`), we lift unconditional superlinear/quadratic time lower bounds from `15 / 32` (`180 / 384`, Batch 17) to **`22 / 32` (`264 / 384` = `68.75%`)**:

| Category | Classes (`Tuples`) | Bound / Status | Lean Theorem |
| :--- | :---: | :--- | :--- |
| Prior Batch 17 (`M[x] ← x/c`, bitwise `M[y] ← y/x/c`, `Cmp M[y] ← *`) | `15` (`180`) | $\Omega_{d,P}(N^{D+1}/\log^2 N)$ | `NonLocalAccumStoreLowerBound.lean` |
| **NEW:** Unshifted `M[x] ← p` (all `4` `op_y`) | **`4` (`48`)** | **$\Omega_{d,P}(N^{D+1}/\log^2 N)$** (`\|dirty\| ≤ \|H\|`) | `mx_p_unshifted_outside_H_preserved` |
| **NEW:** `op_y = shrot`, `M[y] ← y/x/c` | **`3` (`36`)** | **$\Omega_{d,P}(N^{D+1}/\log^3 N)$** (`\|dirty\| ≤ O_P(\log N)`) | `shrot_my_nonp_shr/shl/rot_dirty_bound`, `log_dirty_superlinear_time_bound` |
| Open residuals (`M[x] ← y` forward-chaining `4`, `arith M[y] ← *` linear-workspace `4`, `bit/shrot M[y] ← p` `2`) | `10` (`120`) | **OPEN** | `nonlocalV2_all_classified` (`0` uncovered) |
| **Total** | **`32` (`384`)** | **`22/32` (`68.75%`) SUPERLINEAR** | — |
