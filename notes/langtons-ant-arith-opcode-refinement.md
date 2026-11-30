# Fine-Grained Arithmetic Refinement of the `L1S2A1B2 {C:ALSS, C:ASLS}` Residual (`99.82%` Total Closure)

**Date:** 30 November 2026  
**Lean proof:** [`lean/LangtonsAntArithRefinement.lean`](../lean/LangtonsAntArithRefinement.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/langtons_ant_arith_refinement_audit.py`](../audits/langtons_ant_arith_refinement_audit.py) (all 3 checks passed)  
**Scope:** Fine-grained `{add, sub, rsub, mul}` expansion (`48 × 4 = 192` concrete arithmetic tuples) of the residual `L1S2A1B2 {C:ALSS, C:ASLS}` core isolated in [`notes/langtons-ant-dual-store-core-analysis.md`](langtons-ant-dual-store-core-analysis.md).

---

## 1. Summary of Results

Expanding the `48` remaining `op = arith` tuples (`24` unary + `24` binary) into their **`192` concrete `{add, sub, rsub, mul}` tuples**, we close an additional **`66 / 192` (`34.38%`)** at **every speed ($D \ge 1$)**, shrinking the open fraction of `L1S2A1B2 {C:ALSS, C:ASLS}` from `0.27%` down to **`0.18%` (`99.82%` closed)**:

| Rule (`ArithRefinedRule`) | Concrete Tuples | Status ($D \ge 1$) | Mechanism (Lean Theorem) |
| :--- | :---: | :--- | :--- |
| `mulPxZeroClosed` | **`24`** | **CLOSED** | `p ← (p * x) % Q`: `p_t = 0` forever (`dual_mul_px_zero_forever`) |
| `unaryInvolutionClosed` | **`24`** | **CLOSED** | `p ← (c - x) % Q`: exact involution `f(f(z)) = z mod Q`, `S = B ∪ f(B)` (`<= 2\|B\| = O_P(1)` addrs, `dual_unary_c_sub_x_involution_inv`) |
| `unaryMulMod8Closed` | **`12`** | **CLOSED** | `p ← (x * c) % Q` (`v_p = p, v_x ∈ {p, x}`): `p_t % 8 = 0` forever for **every** constant `c` (odd or even!) (`dual_unary_x_mul_c_mod8_inv`) |
| `binaryXSubPCxThreeAddrClosed` | **`6`** | **CLOSED** | `p ← (x - p) % Q`, `(v_p, v_x) = (c, x)`: visits $\le 3$ addresses `{0, M_0[0], c}` forever (`dual_x_sub_p_cx_alssPX_3_addrs`) |
| `openUnaryShiftOrOddMul` | `60` | **OPEN** | `p ← x ± c` with $p$-store (`48`) + `p ← x * c` with odd $c$-store (`12`) |
| `openBinaryLangtonsAnt` | `66` | **OPEN** | Irreducible Langton's Ant additive core: `p + x` (`24`), `p - x` (`24`), `x - p` non-`(c,x)` (`18`) |
| **Total Concrete Residual** | **`192`** | **`66` CLOSED (`34.38%`) / `126` OPEN** | `langtonArith_all_classified` (`0` uncovered) |
