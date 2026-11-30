# Closing 80.5% of the `L1S2A1B2 {C:ALSS, C:ASLS}` Langton's Ant Adaptive Core (99.73% Total Family Closure)

**Date:** 30 November 2026  
**Lean proof:** [`lean/LangtonsAntCoreAnalysis.lean`](../lean/LangtonsAntCoreAnalysis.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/langtons_ant_core_audit.py`](../audits/langtons_ant_core_audit.py) (all 4 checks passed)  
**Scope:** The `246`-tuple `openDualStoreAdaptive` residual core (`164` `C:ALSS` + `82` `C:ASLS`) isolated in [`notes/one-load-two-store-alss-asls-classification.md`](one-load-two-store-alss-asls-classification.md).

---

## 1. Summary of Results

In [`notes/one-load-two-store-alss-asls-classification.md`](one-load-two-store-alss-asls-classification.md), the `17,496` distinct-register configurations of `L1S2A1B2 {C:ALSS, C:ASLS}` (`1,440` labeled graphs) were reduced to just `246` `openDualStoreAdaptive` tuples (`{a_1, a_2} = {p, x}`, `v_p ∈ {p, c}`, `v_x ∈ {p, x, c}`, adaptive ALU `A` reading `x`).

Here we close **`198 / 246` (`80.49%`)** of those remaining adaptive tuples at **every speed ($D \ge 1$)** across **all four** store/entry schedules (`alssPX`, `alssXP`, `aslsSLSA`, `aslsLSAS`), bringing total closure of `L1S2A1B2 {C:ALSS, C:ASLS}` to **`17,448 / 17,496` (`99.73%`)** (and **`26,196 / 26,244` = `99.82%`** across the entire `L1S2A1B2` family including `C:ASSL`):

| Rule (`LangtonRule`) | `C:ALSS` | `C:ASLS` | Total | Status ($D \ge 1$) | Mechanism (Lean Theorem) |
| :--- | :---: | :---: | :---: | :--- | :--- |
| `bitwiseTwoBitEqClosed` | `52` | `26` | **`78`** | **CLOSED** | Two-equal-bits invariant `bitEq j k` (`dual_store_bitwise_bit_eq_inv`) — works even for `c = -1`! |
| `shrotOrbitClosed` | `52` | `26` | **`78`** | **CLOSED** | $O_P(w) = O_P(\log N)$ shift/rotate orbit closure (`dual_store_shr_orbit_inv`, `dual_store_shl_orbit_inv`, `dual_store_rot_orbit_inv`) |
| `unaryBoundedPaletteClosed` | `12` | `6` | **`18`** | **CLOSED** | Neither store writes `p` (`v_p = c, v_x ∈ {x, c}`): `p` visits $\le \|B\| + 1 = O_P(1)$ cells (`dual_store_unary_bounded_palette_inv`) |
| `literalFreeArithMod8Closed` | `12` | `6` | **`18`** | **CLOSED** | Literal-free ring arithmetic preserves `p_t % 8 = 0` forever (`dual_store_literal_free_arith_mod8_inv`) |
| `selfArithMod8Closed` | `4` | `2` | **`6`** | **CLOSED** | Self-operand `(x, x)` arithmetic never hits `3 mod 8`, even with odd `c` (`dual_store_self_arith_never_3_mod8`) |
| `openUnaryArithShiftWithP` | `16` | `8` | **`24`** | **OPEN** | `p ← x ± c` / `c - x` / `c * x` with $\ge 1$ store writing `p` |
| `openLangtonsAntCore` | `16` | `8` | **`24`** | **OPEN** | **Irreducible Langton's Ant core:** `p ← p ± x` with $\ge 1$ store writing odd literal `c` (`p * x` separately closed via `dual_store_mul_px_zero_forever`) |
| **Total `openDualStoreAdaptive`** | **`164`** | **`82`** | **`246`** | **`198` CLOSED (`80.49%`) / `48` OPEN** | `langtonCore_all_classified` (`0` uncovered) |

---

## 2. Five All-Time Closure Mechanisms

1. **Bitwise Two-Equal-Bits Lockout (`78 / 246` tuples):**  
   For *any* $w$-bit constant $c$ (even all-1s $c = 2^w - 1$), by pigeonhole on the lowest 3 bits there exist two bit positions $j < k$ with $\mathrm{bit}(c, j) = \mathrm{bit}(c, k)$. Encoding every initial file word in $H$ to satisfy $\mathrm{bit}(M_0[a], j) = \mathrm{bit}(M_0[a], k)$ is preserved inductively by `L`, both stores (for *every* payload `v_p, v_x ∈ {p, x, c}` and *every* store order), and every bitwise operation `&`, `|`, `^` (`dual_store_bitwise_bit_eq_inv`). Hence $p_t$ never visits any address $a$ with $\mathrm{bit}(a, j) \ne \mathrm{bit}(a, k)$ — locking the cursor out of **half of memory forever**.

2. **Shift/Rotate $O_P(\log N)$ Orbit Closure (`78 / 246` tuples):**  
   Let $B = H \cup \{0, c\}$ ($|B| = O_P(1)$). Because left-shifts, right-shifts, and 1-bit rotations compose additively in shift count (`shl_mod_compose`, `Nat.shiftRight_add`, `iterRot_add`), the shift/rotate orbit of $B$ is closed under `L`, both stores, and `A: p ← shrot(u, v)` (`dual_store_shr_orbit_inv`, `dual_store_shl_orbit_inv`, `dual_store_rot_orbit_inv`). Since shifts by $\ge w$ collapse to `0` (`shr_orbit_ge_w_zero`, `shl_orbit_ge_w_zero`) and $w$-bit rotations have period $w$, $p_t$ can visit at most $|B| \cdot w + 1 = O_P(\log N) \ll N$ distinct addresses in **all time**.

3. **Unary Bounded-Palette Closure (`18 / 246` arithmetic tuples):**  
   When `A` does not read `p` (`p ← f(x)`) and neither store writes `p` (`v_p = c, v_x ∈ {x, c}`), memory and `x` remain strictly inside $B = H \cup \{0, c\}$ forever (`dual_store_unary_bounded_palette_inv`), confining $p_t$ to $\{0\} \cup f(B)$ ($\le |B| + 1 = O_P(1)$ addresses forever).

4. **Literal-Free Arithmetic Mod-8 Lockout (`18 / 246` arithmetic tuples):**  
   When `u, v, v_p, v_x` contain no literal `c`, starting from $M_0[a] \equiv 0 \pmod 8$ preserves $p_t \equiv x_t \equiv M_t[a] \equiv 0 \pmod 8$ forever across all ring ops `{+, -, rsub, *}` (`dual_store_literal_free_arith_mod8_inv`), locking $p$ out of $7/8$ of memory forever.

5. **Self-Operand `(x, x)` Non-Residue Mod-8 Lockout (`6 / 246` arithmetic tuples) + `p * x = 0`:**  
   Even when an odd literal `c` is written to memory, `evalArith Q op x x % 8` can **never** equal `3` (`2x` is even, `x - x = 0`, `x^2 % 8 ∈ {0, 1, 4}`), so $p_t \not\equiv 3 \pmod 8$ forever (`dual_store_self_arith_never_3_mod8`). Separately, inside the binary arithmetic residual, `p ← (p * x) % Q` remains trapped at `p_t = 0` forever (`dual_store_mul_px_zero_forever`).

---

## 3. Exact Irreducible Residual Core (`48 / 17,496 = 0.27%`)

Only two tight arithmetic families remain open in `L1S2A1B2 {C:ALSS, C:ASLS}`:
- **`openUnaryArithShiftWithP` (`24` tuples):** `p ← x ± c` (or `c - x`, `c * x`) where at least one store writes `p` (`M[p] ← p` or `M[x] ← p`), allowing previously visited cells to act as stepping stones `q → q + 1 → q + 2`.
- **`openLangtonsAntCore` (`24` tuples):** `p ← p ± x` where at least one store writes an odd literal `c` (`M[p] ← p; M[x] ← 1; p ← p + x` or `M[p] ← 1; M[x] ← 1; p ← p + x`). As verified in Check 4 of [`audits/langtons_ant_core_audit.py`](../audits/langtons_ant_core_audit.py), `M[p] ← p; M[x] ← 1; p ← (p + x) % 256` escapes to **`254 / 256` addresses**, representing the true self-modifying Turing-like Langton's Ant barrier of `L1S2A1B2`.

---

## 4. Relation to Unrestricted 3-SAT

These exclusions apply strictly to `L1S2A1B2 {C:ALSS, C:ASLS}` six-instruction programs (and arbitrary machines obeying the same bitwise, shift/rotate, bounded-palette, or mod-8 invariants). They do **not** prove an unconditional superlinear deterministic RAM lower bound for unrestricted 3-SAT.
