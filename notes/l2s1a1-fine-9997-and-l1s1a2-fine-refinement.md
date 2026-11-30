# Batch 122: `L2S1A1B2` Fine-Opcode `99.975%` (`+46` `D=1`), `L1S1A2B2` Primary `75.39%` (`+40`), & 7-Opcode Fine `L1S1A2B2` (`+7,210`)

**Wave 18 — Six-Instruction Control Map Breakthrough (`Batch 122`).**

Formalized 100% constructively in pure Lean 4.19.0 core (ZERO imports, ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO warnings) in [L2S1A1Fine9997AndL1S1A2FineRefinement.lean](../lean/L2S1A1Fine9997AndL1S1A2FineRefinement.lean) and verified by [l2s1a1_fine_9997_and_l1s1a2_fine_audit.py](../audits/l2s1a1_fine_9997_and_l1s1a2_fine_audit.py).

## 1. `L2S1A1B2` Fine-Opcode Breakthrough: `99.975%` (`+46 / 96` Unconditional `D = 1`!)

All `24` remaining open coarse configurations of `L2S1A1B2` (`49,128 / 49,152 = 99.95%` from Batch 109) have `op = arith`. Refining `arith` into `{add, sub, rsub, mul}` produces `196,608` fine-opcode configs (`96` previously open):

- **All `24` `mul` tuples (`l2_mul_vp_all_zero_mod8`, `l2_alls_p_mul_preserves`):** On standard-width mod-8 DIMACS bases (`8 ∣ Q`), `p * x1`, `p * c`, and `c * x` with `vS = p` trap `p % 8 = 0` forever (and `x1, x2, M[a] % 8 = 0` for all `22` `vS = p` tuples; `{0, 1, c}` for the `2` `alls p c x2 p mul` tuples).
- **All `22` `c - reg` tuples with `vS = p` (`l2_cminus_vp_unread_mod8`):** The 2-element residue palette `{0, c % 8}` is closed under both `LOAD`s, `STORE(aS, p)`, and `p ← (c + Q - reg) % Q`, leaving at least `6 / 8` residues mod `8` unread.
- **Result (`l2_fine_9997_verified`):** **`+46 / 96` (`47.92%`)** of the remaining `L2S1A1B2` residual is **unconditionally excluded at `D = 1` (all running times)**, pushing `L2S1A1B2` fine closure to **`196,558 / 196,608` (`99.975%`, only `50` open!)**.

## 2. `L1S1A2B2` Op-Independent Primary Breakthrough (`+40` NEW $\to$ `75.39%` / Primary 6-Family `96.65%`!)

- Proved the general `K`-slot `CachedROState` simulation (`l1s1a2_cached_ro_sim`, `l1s1a2_small_sets_cached_ro_sim`) and the concrete 7-slot acyclic instantiation (`primary_v15_constY_acycP_cached_ro_sim`).
- **Kernel-verified count (`primary_v15_counts_verified`):** Resolves **`+40` NEW** op-independent primary `L1S1A2B2` configs (`10,816 → 10,856 / 14,400 = 75.39%`, open `3,544`), lifting the **Primary 6-family grand ledger** to **`111,210 / 115,066` (`96.65%`, open `3,856`)** (scoped to $D < 1.801$ via Fortnow–Williams).

## 3. `L1S1A2B2` Concrete 7-Opcode Fine Binary-ISA Refinement (`+7,210` NEW!)

- Expanding `L1S1A2B2` to `7` concrete opcodes `{add, sub, rsub, mul, bitwise, cmp, shrot}` (`705,600` configs) and proving multiplicative self-zero (`mul_self_zero_invariant`) and `c - p` involution (`rsub_c_self_two_val_invariant`) + small-register propagation resolves **`+7,210` NEW configs** (`+6,066` unconditional `D = 1` `aL`-bounded + `+1,144` Fortnow–Williams `aS`-bounded), lifting `L1S1A2B2` 7-opcode closure to **`672,170 / 705,600` (`95.26%`, open `33,430` down from `40,640`)**.

## Verification

- Lean 4.19.0 proof: [L2S1A1Fine9997AndL1S1A2FineRefinement.lean](../lean/L2S1A1Fine9997AndL1S1A2FineRefinement.lean)
- Audit (all 3 checks passed): [l2s1a1_fine_9997_and_l1s1a2_fine_audit.py](../audits/l2s1a1_fine_9997_and_l1s1a2_fine_audit.py)
