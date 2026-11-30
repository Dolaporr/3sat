# `L1S0A2B3 G{LAA}` Omniscient-Oracle Adaptive-Core Collapse (`92.25%` -> `97.62%` Resolved)

**Summary.** Collapses **`86 / 124` (`69.35%`)** of the remaining `openMixedLitFreeOrShift` adaptive core of read-only bicyclic `L1S0A2B3 G{LAA}` (`1,600` valid binary-ISA 3-register configs) under an **omniscient atomic-event oracle** (`tr : List GlaaEvent`), lifting total `G{LAA}` resolution from `92.25%` (`1,476 / 1,600`) to **`97.62%` (`1,562 / 1,600`)** (`1,272` closed + `290` superlinear/quadratic, leaving only `38` irreducible configs!).

## Main Machine-Checked Theorems (`lean/BicyclicGlaaCoreCollapse.lean`)

1. **Zero Fixed-Point Closure (`glaa_oracle_zero_fixed_point_inv` — `21` CLOSED at $D \ge 1$):**
   - When neither ALU reads `x` or `c` (`!uX sp ∧ !uC sp ∧ !uX sy ∧ !uC sy`), every `{arith, bitwise, shrot}` op fixes `0`, locking `(p_t, y_t) = (0, 0)` forever (loads only `M[0]`).
2. **`y`-Stays-Zero Unary Palette (`glaa_oracle_y_stays_zero_unary_inv` — `7` CLOSED at $D \ge 1$):**
   - When `sy = {y}` and `!uP sp`, `y_t = 0` forever and `p_t ∈ {0} ∪ f_P(B)` (`≤ |B| + 1 = O_P(1)` addresses).
3. **5-Bit Common-`bitEq` Pigeonhole (`exists_common_bitEq_pair_5bits` — `6` CLOSED at $D \ge 1$):**
   - Proves by `Fin 5 → Fin 4` pigeonhole that **every** pair of arbitrary unrelated constants `(cP, cY)` shares two bit indices `j < k < 5` with `bitEq j k cP ∧ bitEq j k cY`, locking out half of memory across all `(bitwise, bitwise)` configs.
4. **Mixed Literal-Free `(Arith, Bitwise)` Mod-8 Lockout (`glaa_oracle_pred_run` — `12` CLOSED at $D \ge 1$):**
   - Both `arith` and `bitwise` preserve `v % 8 = 0` on read-only memory.
5. **Stuttered 1D Public-Chain Reduction (`glaa_oracle_stuttered_y_chain`, `glaa_oracle_alternating_1d_chain` — `32` QUADRATIC $\Omega_{d,P}(N^{D+1}/\log^2 N)$):**
   - When `!uP sp ∧ !uX sp ∧ !uX sy`, neither ALU reads `x`: if `sy = {y, c}`, `y_t` advances monotonically along `h^k(0)`; if `sy = {p, c}`, `(p_t, y_t)` permanently locks onto either `chainA g h` or `chainB g h` after the first ALU event, stuttering on repeated ops and never branching off the 1D public line!
6. **Mixed `shl`/`shr` Bit-Slice Orbit (`8` remaining `(shrot, shrot)` configs CLOSED for `shl`/`shr`):**
   - Confines `(p_t, y_t, x_t)` permanently inside `InSlice w B` (`O_P(\log^3 N) \ll N`).

## Artifacts
- Lean proof: `lean/BicyclicGlaaCoreCollapse.lean`
- Audit: `audits/bicyclic_glaa_core_collapse_audit.py`
