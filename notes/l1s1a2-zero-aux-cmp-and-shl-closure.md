# `L1S1A2B2` Auxiliary-`cmp` Palette, Constant-Zero Register Collapse & Literal-Free `shl` Mod-8 Closure (`+3,112` All-ISA -> `84.66%` Resolved)

**Summary.** Continues collapsing the remaining `36,528`-config adaptive binary-ISA core of `L1S1A2B2 {C:AALS, C:AASL, C:ALAS}` (`230,400` binary-ISA configurations) at **every speed ($D \ge 1$)** under an **omniscient atomic-event oracle**: closes **`+3,112` NEW all-ISA unconditional configurations**, lifting `L1S1A2B2` binary-ISA resolution from `83.31%` to **`84.66%` (`195,064 / 230,400`)** (`184,696` closed + `10,368` superlinear/quadratic), and additionally proves the exact `shl` mod-8 closure covering **`3,008`** literal-free mixed `{arith, bitwise} × {shl}` configs (kept separate from the all-ISA ledger total!).

## Main Machine-Checked Theorems (`lean/L1S1A2ZeroAuxCmpAndShlClosure.lean`)

1. **Auxiliary-`cmp` Acyclic Cursor Palette (`l1s1a2_cmp_aux_acyclic_p_palette_inv` — `1,184` all-ISA CLOSED):**
   - When `opY = cmp`, `aL = p`, `vS ∈ {y, x, c}`, and `!hasP(sp)` (and symmetric), `y_t < 2`, `(M, x)` stay in `B ∪ {0, 1, cS}`, and `p_t` stays inside `{0} ∪ f_P({0, 1} × (B ∪ {0, 1, cS}))` (`≤ 2|B| + 7 = O_P(1)` addresses forever).
2. **Self-Load with `cmp` Store-Value (`l1s1a2_aLx_vS_cmp_palette_inv` — `960` all-ISA CLOSED):**
   - When `aL = x`, `vS = y`, and `opY = cmp` (and symmetric), `S` writes only `{0, 1}`, trapping `(M, x)` in `B ∪ {0, 1}` (`≤ |B| + 2 = O_P(1)` addresses).
3. **Constant-Zero Auxiliary Register Collapse (`l1s1a2_y_stays_zero_pred_run` — `968` all-ISA CLOSED):**
   - When `sy = {y}` and `opY ≠ cmp` (`fY 0 = 0`), `y_t = 0` forever across every oracle trace — even when `fnP` reads `y` or `vS = y` — closing bounded-palette (`200`), `bitwise` `bitEq` (`296`), `shrot` (`384`), and literal-free `arith` mod-8 (`88`).
4. **Literal-Free `shl` Mod-8 Lockout (`shl_preserves_mod8`, `l1s1a2_litfree_arith_bit_shl_mod8_inv` — `3,008` `shl`-refined CLOSED):**
   - For every word width $w \ge 3$ ($8 \mid 2^w$), `a % 8 = 0 ⟹ ((a <<< k) % 2^w) % 8 = 0`, locking all literal-free mixed `{arith, bitwise} × {shl}` configs to `0 mod 8` forever.

## Artifacts
- Lean proof: `lean/L1S1A2ZeroAuxCmpAndShlClosure.lean`
- Audit: `audits/l1s1a2_zero_aux_cmp_shl_audit.py`
