# Batch 129 — Wave 19 Six-Instruction Control-Map Breakthrough: `L1S1A2B2` 7-Opcode Fine SMASHES TO `95.61%` (`+2,432` NEW Unconditional `D = 1` Exclusions via Mod-8 Zero, `{0, 7}`, & 2-Bit-Class `≤ 4/8` Lockout!)

- **Track:** Wave 19 — Six-Instruction Control Map Frontier (`L1S1A2B2` 7-Opcode Fine)
- **Lean 4 Proof:** [`lean/L1S1A2Fine7Mod8Lockout9561.lean`](../lean/L1S1A2Fine7Mod8Lockout9561.lean) (`100%` pure Lean 4.19.0 core; ZERO imports, ZERO Mathlib, ZERO `sorry`/`admit`/`axiom`/warnings)
- **Executable Audit:** [`audits/l1s1a2_fine7_mod8_lockout_9561_audit.py`](../audits/l1s1a2_fine7_mod8_lockout_9561_audit.py)

## Key Formalized Results

1. **General Mod-8 Unread-Slice Blindness Theorem (`l1s1a2_mod8_unread_equivalence`):**
   - Proves that whenever an invariant `Inv` restricts `aL % 8` to an allowed mask `Allowed : Fin 8 → Bool`, arbitrary perturbations of `M₀` on ALL forbidden mod-8 slices leave `(p, y, x)` and all `Allowed` memory cells **100% bit-for-bit identical across every event trace** — giving an **unconditional `D = 1` exclusion across ALL running times** whenever `countAllowed Allowed ≤ 4` (leaving `≥ 50%` of memory unread).

2. **Three New Mod-8 Lockout Mechanisms (`+2,432` NEW Unconditional `D = 1` Exclusions):**
   - **Mod-8 Zero Lockout (`l1s1a2_mod8_zero_lockout_d1`, `+2,188` NEW `D = 1`):** `add`/`sub`/`rsub` without constant `c` and `mul` with ANY `0 (mod 8)` factor preserve `≡ 0 (mod 8)` on `M₀[a] ≡ 0 (mod 8)` (`countAllowed = 1`, `7/8 = 87.5%` of memory unread).
   - **Mod-8 `{0, 7}` 1-Bit-Class Bitwise & Two-Residue Lockout (`evalBit16_mod8_bit07_closed`, `l1s1a2_mod8_two_res_d1`, `+208` NEW `D = 1`):** All `16` binary bitwise operations preserve `{0, 7} (mod 8)` (all 3 low bits identical), and any `{0, m}` invariant leaves `≥ 6/8 = 75%` of memory unread.
   - **Mod-8 2-Bit-Class Bitwise (`bit i = bit j`) & `≤ 4/8` Lockout (`fin8_exists_equal_bit_pair`, `evalBit16_preserves_equal_bit_pair`, `countAllowed_eqBitPair`, `l1s1a2_mod8_two_bit_class_d1`, `+36` NEW `D = 1`):** By pigeonhole on `Fin 3`, every single 3-bit mask `m : Fin 8` equates two distinct bit positions `i ≠ j`, which ALL `16` bitwise ops preserve, restricting `aL % 8` to **exactly `4 / 8`** residues (`50%` of memory unread).

3. **Updated `L1S1A2B2` 7-Opcode Fine Ledger (`705,600` Configs):**
   - Prior V14 binary-ISA lift: `664,960` (`94.24%`)
   - Batch 122 fine arithmetic traps: `+7,210` (`672,170 / 705,600 = 95.26%`)
   - **Batch 129 Wave 19 Mod-8 `D = 1` Lockout: `+2,432` (`+2,188` zero + `+208` two-res + `+36` four-res)**
   - **New Total Closed: `674,602 / 705,600` (`95.61%`, open `30,998`!)**
   - Independently verified across all `705,600` configs + `2,436` live adversarial mod-8 runs (`609` configs, `0` violations).
