# Collapsing 57.2% of the `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}` Adaptive Writable Core (`73.41%` Total Resolved)

**Date:** 30 November 2026  
**Lean proof:** [`lean/L1S1A2AdaptiveCoreCollapse.lean`](../lean/L1S1A2AdaptiveCoreCollapse.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/l1s1a2_adaptive_core_audit.py`](../audits/l1s1a2_adaptive_core_audit.py) (all 3 checks passed)  
**Scope:** The `8,464`-support (`135,424` binary-ISA `(aL, aS, vS, sp, sy, opP, opY)` configurations) `openAdaptiveCursorStore` core of `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}` (`2,160` labeled graphs, `230,400` total binary-ISA configurations).

---

## 1. Summary of Results

Modeling all three cyclic orderings `{C:AALS, C:AASL, C:ALAS}` simultaneously via an omniscient 3-register atomic-event schedule (`Event3 ∈ {load, store, aluP, aluY}`), we close **`77,416 / 135,424` (`57.17%`)** of the remaining adaptive writable core at **every speed ($D \ge 1$)**, lifting total `L1S1A2B2` resolution from `39.81%` (`5,732 / 14,400`) to **`169,128 / 230,400` (`73.41%`) closed or quadratic-bounded** (`160,104` closed at $D \ge 1$ + `9,024` quadratic $\Omega_{d,P}(N^{D+1}/\log^2 N)$):

| Rule (`L1S1A2RefinedRule`) | Binary-ISA Configs | % of `230,400` | Status ($D \ge 1$) | Mechanism (Lean Theorem) |
| :--- | :---: | :---: | :--- | :--- |
| `priorBatch9And17Resolved` | `94,976` | `41.22%` | `82,688` CLOSED / `9,024` QUAD / `3,264` non-local OPEN | Batches 9 & 17 (`5,168` + `564` + `204` supports $\times 16$) |
| `selfLoadBoundedPaletteClosed` | **`28,800`** | `12.50%` | **NEWLY CLOSED** | `aL = x, vS ∈ {x, c}`: `M_t[a], x_t ∈ B = H ∪ {0, c_S}` across ALL 16 op pairs (`l1s1a2_selfload_bounded_palette_inv`) |
| `cmpCursorTwoAddrClosed` | **`19,456`** | `8.44%` | **NEWLY CLOSED** | `aL = p ∧ opP = cmp` or `aL = y ∧ opY = cmp`: cursor `< 2` (`l1s1a2_cmp_p/y_stays_lt_two`) |
| `bitwiseOrCmpBitEqClosed` | **`16,928`** | `7.35%` | **NEWLY CLOSED** | `(bitwise/cmp)^2`: 3-constant `bitEq j k` with `1 ≤ j < k` (`cmp_out_preserves_bitEq_ge1`, `l1s1a2_bitwise_or_cmp_bitEq_inv`) |
| `shrotCmpOrbitClosed` | **`8,464`** | `3.67%` | **NEWLY CLOSED** | `(shrot, cmp)` & `(cmp, shrot)`: `cmp` output `< 2` stays in `B`, $O_P(\log N)$ orbit (`cmp_out_in_shr`, `l1s1a2_shrot_cmp_shr_orbit_inv`) |
| `literalFreeArithBitMod8Closed` | **`3,768`** | `1.64%` | **NEWLY CLOSED** | Literal-free `{arith, bitwise}^2`: `p % 8 = y % 8 = x % 8 = 0` (`l1s1a2_literal_free_mod8_inv`) |
| `openL1S1A2AdaptiveCore` | **`58,008`** | `25.18%` | **OPEN** | Adaptive arithmetic/mixed-shift writable 3-register core |
| **Total `L1S1A2B2`** | **`230,400`** | **`100%`** | **`160,104` (`69.49%`) CLOSED; `169,128` (`73.41%`) RESOLVED** | `l1s1a2Adaptive_all_classified` (`0` uncovered) |
