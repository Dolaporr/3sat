# Batch 109: Expanded 6-Family Binary-ISA Smashes Past `95.50%` (`95.54%`) & `L2S1A1B2` Reaches `99.95%` (`+2,617` New All-ISA Configs)

- **Lean 4 formalization:** [L1S1A2AndL2S1A1Expanded95Percent.lean](../lean/L1S1A2AndL2S1A1Expanded95Percent.lean) (`1,945` lines, pure Lean 4.19.0 core, ZERO imports, ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO warnings)
- **Executable audit:** [l1s1a2_and_l2s1a1_expanded_95_audit.py](../audits/l1s1a2_and_l2s1a1_expanded_95_audit.py) (all 3 audits passed: exhaustive `230,400` + `49,152` classification & live adversarial simulations of all 6 theorems, `0` violations)
- **Cumulative campaign Lean 4 total:** **`69,966` pure Lean 4 lines** across `109 / 109` standalone files (just `34` lines shy of `70,000`!)

## Executive Summary

Batch 109 resolves **`+2,617` NEW ALL-ISA CONFIGURATIONS** (`+2,538` in `L1S1A2B2` + `+79` in `L2S1A1B2`; `+2,065` CLOSED + `+552` SUPERLINEAR/QUADRATIC), smashing **FIVE** major milestones across the six-instruction RAM control map:

| Family / Space | Prior (v16 / Batch 104) | Batch 109 Gain | New Total Resolved | Open Residual |
|---|---|---|---|---|
| `L2S1A1B2 {C:ALLS, C:ALSL, C:ASLL}` (`49,152`) | `49,049` (`99.79%`) | **`+79` closed** | **`49,128 / 49,152` (`99.95%`!)** | **`24`** (`12` ALLS + `8` ALSL + `4` ASLL) |
| `L1S1A2B2` Primary (`14,400`) | `8,256` (`57.33%`) | **`+450` closed** | **`8,706 / 14,400` (`60.46%`!)** | `5,694` |
| `L1S1A2B2` Binary-ISA (`230,400`) | `213,458` (`92.65%`) | **`+2,538`** (`+1,986` cl / `+552` sl) | **`215,996 / 230,400` (`93.75%`!)** | **`14,404`** (`14,328` adapt + **`76`** NL) |
| Primary 6-Family Ledger (`115,066`) | `108,467` (`94.27%`) | **`+529` closed** | **`108,996 / 115,066` (`94.72%`)** | `6,070` |
| **Expanded 6-Family Binary-ISA (`331,066`)** | `313,669` (`94.75%`) | **`+2,617`** (`+2,065` cl / `+552` sl) | **`316,286 / 331,066` (`95.54%`!)** | **`14,780 < 15,000`!** |

## The Six Proved Theorems

1. **Part A (`R0`, `+1,782` Binary-ISA / `+450` Primary CLOSED) — Single-Cycle Alternating `aL = x ∧ aS = x` (`r0_alt_aLx_aSx_indistinguishable`):**
   Every `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}` class is a single-cycle `B2` 6-slot loop (`n_fine = 14`, `0` prologue branches, `off = {}`), so every execution strictly alternates `load` and `store` (`validAlt`, proved for all three cycle orders via `validAlt_repeat_aals`, `validAlt_repeat_aasl`, `validAlt_repeat_alas`). Because neither `aluP`, `aluY`, nor `store` modifies `x`, between any `store M[x] ← vS` and the next `load x ← M[x]` both `x` and `M[x] = vS` are untouched. Thus ANY two initial memories agreeing ONLY at cell `0` (`M1 0 = M2 0`) produce identical register traces `(p, y, x)` forever — a 1-cell indistinguishability closure independent of `vS`, `sp`, `sy`, `opP`, and `opY`.

2. **Part B (`R1a` `+340` SUPERLIN, `R1b` `+116` CLOSED, `R4_nl` `+4` QUAD) — `{0, H}`-Trapped `{arith, shrot}` Register (`zeroH_reg_inv`, `r1a_zeroH_supercell_oblivious`, `r1b_zeroH_bounded_load_closed`, `r4_nl_zeroH_dirty2_quad`):**
   On power-of-2 word size `W` with `W ∣ H` (`H = 2^{W-1}`), `{0, H}` is closed under ALL constant-free `arith` (`evalArith_zeroH_closed`) and ALL constant-free `shrot` (`evalShrot_zeroH_closed`). Whenever `vS ∈ {p, x}` and `p` uses constant-free `{arith, shrot}` without `y` (and sym `p ↔ y`), `(p, x, M[a]) ∈ {0, H}` forever:
   - `opY ∈ {arith, bitwise}` (`+340` SUPERLIN): `y % H` is 100% public → 2-bit-supercell oblivious RAM (`Ω(N log N / log log N)`).
   - `aL ∈ {p, x} ∨ opY ∈ {cmp, shrot}` (`+116` CLOSED): all loads stay inside `{0, H} ∪ SY` of size `≤ O(log N)`.
   - Non-local `aL = p, aS = x, vS = y, opY = arith, !sy1, !sy8` (`+4` QUAD, cutting non-local open `80 → 76`): `M_t[a] = M_0[a]` for every `a ∉ {0, H}` (`|dirty| ≤ 2`).

3. **Part C (`R2`, `+88` CLOSED + `+88` SUPERLIN = `+176`) — Exact 1-Register `cmp` Constant-Reduction (`r2_one_reg_cmp_equiv_const_y`, `r2_one_reg_cmp_equiv_const_p`):**
   Any 1-register comparison `evalCmp cop z z` equals the constant `evalCmp cop 0 0 ∈ {0, 1}` independent of `z` (`evalCmp_diag`), reducing `sp ∈ {0, 1, 3} ∧ opP = cmp` (and sym `sy`) bit-for-bit to the already-resolved `s = 7` constant-ALU theorems (`64` non-adaptive `bothPub` CLOSED + `24` `constAuxTrap` CLOSED + `88` `r99` 2-bit-supercell SUPERLINEAR).

4. **Part D (`R3`, `+24` SUPERLIN) — `O(log N)`-Cache & Literal-No-Op `shrot`/`bitwise` 2-Bit-Supercell (`r3_mode_vx_log_cache`, `r3_mode_vc_vy_noop_supercell`):**
   For `aL = p, opP ∈ {arith, bitwise}, !sp2, opY ∈ {shrot, bitwise}, !sy1, aS = y, vS ∈ {x, c, y}` (and sym `p ↔ y`): `y` stays inside a closed set `S_aux` of size `≤ 3W + 1 = O(log N)` (`shl_orbit_closed`, `shr_orbit_closed`). For `vS = x` (`M0 ∈ {0, H}^N`), all writes stay inside `S_aux` (`O(log N)`-bit CPU cache) while `p % H` is 100% public; for `vS = c` and `vS = y` (setting `M0[a] = a` on `S_aux` and `M0[a ⊕ H] = a` on `(S_aux ⊕ H) \ S_aux`), every `store` is a literal NO-OP (`M_t = M_0`) and `p % H` is 100% public.

5. **Part E (`R5`, `+96` SUPERLIN) — `8`-Bit-Supercell Order-Invariant `cmp` (`eight_cell_pigeonhole_pair`, `r5_eight_cell_cmp_supercell_public`):**
   For `Q = 2^{W-3} ≥ 4` (`8 * Q = 2^W`) and ANY `cY`, pigeonhole over `{2 + k * Q | 1 ≤ k ≤ 7}` produces `m0 < m1` with `m0, m1 > 2`, `m0 % Q = m1 % Q = 2`, strictly on the same side of `cY` (`cmp_same_side_eq`). Under all 4 zero-leak stores `(aS=c∧vS=c), (aS=y∧vS=c), (aS=y∧vS=y), (aS=x∧vS=x)` with `opP ∈ {arith, bitwise}, opY = cmp, !sy1`, reserving at most `16` twin cells makes `(p % Q, y, x % Q)` and `(aL % Q, aS % Q)` 100% public across all `2^{N - 16}` inputs (`8`-bit-supercell oblivious RAM).

6. **Part F (`L2S1A1B2` Micro-Core Collapse, `+79` CLOSED → `49,128 / 49,152 = 99.95%`!):**
   - `alsl_mpOddMarker_indistinguishable` (`+2` `C:ALSL` CLOSED): in `x1 ← M[x2]; M[p] ← c; x2 ← M[p]; p ← fnP(p, x1)`, `S` runs before `L2` so `x2 = c` always after step 1; fixing `M0[0] = 0, M0[c] = c` makes `(p, x1, x2)` identical across all `2^{N-2}` inputs.
   - `l2s1a1_closed_set_indistinguishable` (`+77` CLOSED across `C:ALLS` `+35`, `C:ALSL` `+28`, `C:ASLL` `+14`): unified closed-set indistinguishability instantiated to `arith(z, z)` on `{0}` (`+11`, `|S| = 1`), `bitwise` on `BitEq0C` (`+33`, `|S| ≤ 4`, proved bit-by-bit in `bitEq0C_closed`), and single-op `shrot` on `SingleShrotOrbit` (`+33`, `|S| ≤ W + 1`). Only **`24` configs** remain open in the entire `49,152`-config `L2S1A1B2` space (`12` `ALLS` + `8` `ALSL` + `4` `ASLL`, ALL `arith` with distinct operands)!

## Scientific Scope & Open Barriers

All lower bounds and closures in this batch are **unconditional within the six-instruction RAM control-map model** (fixed 6-slot control graphs, distinct destination registers, standard word-RAM binary ALU operations). They do **not** claim an unconditional superlinear deterministic abstract-RAM lower bound for unrestricted 3-SAT; `14,780` expanded binary-ISA configurations (`4.46%`) remain open across the 11 active classes.
