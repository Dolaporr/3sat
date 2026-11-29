# Attacking the adaptive 3-register core of `L1S0A2B3 G{LAA}` via omniscient-oracle mod-8 lockouts

In [bicyclic-read-only-glaa-classification.md](bicyclic-read-only-glaa-classification.md), all $\le 2$-register configurations (`162 / 216`) of `L1S0A2B3 G{LAA}` (`51,840` labeled graphs) were closed at every speed and all `22` 3-register public-stride configurations were bounded by $\Omega_{d,P}(N^{D+1}/\log^2 N)$, leaving only the `22` adaptive 3-register patterns.

This note exhaustively classifies all **`1,600`** valid binary-ISA 3-register `(s_p, s_y, op_p, op_y)` configurations (out of `3,600` support masks in `Fin 15 × Fin 15 × OpKind × OpKind`), closing **`1,218 / 1,600` (`76.12%`) at every speed ($D \ge 1$)** — using **omniscient-oracle invariants** that hold even if an arbitrary oracle selects which cycle of `B_fork` executes at every single step — and pinpointing the exact `142`-configuration (`8.88%`) subquadratic adaptive frontier.

---

## 1. Omniscient-oracle mod-8 lockouts (holding for ANY branch schedule at `B_fork`)

Because `B_fork` is a read-only comparison that can only select which of `{L, A_1, A_2}` execute on each turn without introducing any register write literal, [BicyclicGlaaAdaptiveCore.lean](../lean/BicyclicGlaaAdaptiveCore.lean) proves:
1. **`oracle_arith_mod8_inv`:** For every literal-free `(Arith, Arith)` pair on `{p, y, x}` (`add, sub, rsub, mul`), under **any** oracle sequence of `{L, A_1, A_2}` on a `0 mod 8` DIMACS base, `(p % 8, y % 8, x % 8) = (0, 0, 0)` holds forever (missing `7/8` of compulsory reads at every speed $D \ge 1$).
2. **`oracle_bitwise_bit_eq_inv`:** For every literal-free `(Bitwise, Bitwise)` pair (all $16 \times 16 = 256$ Boolean gate pairs) on `{p, y, x}`, under **any** oracle sequence on a `0 mod 8` base, `p % 8 ∈ {0, 7}` and `y % 8 ∈ {0, 7}` hold forever (missing `6/8` of compulsory reads at every speed $D \ge 1$).
3. **`oracle_unary_y_hits_at_most_2_mod8`:** For `p ← f_1(y)` with literal-free `A_2` (`Arith` or `Bitwise`), `p % 8` stays inside `{f_1(0) % 8, f_1(7) % 8}` ($\le 2$ residues mod 8) forever under arbitrary oracle branching ($D \ge 1$).

---

## 2. Exhaustive `1,600`-configuration map and the branch-steered adaptive barrier

`glaaAdaptive_all_classified` formally classifies all `3,600` tuples (`2,000` invalid ternary masks + `1,600` valid binary-ISA configurations, `0` uncovered):

| Rule | Valid configs | Share | Status / bound |
| --- | ---: | ---: | --- |
| Closed at every speed (`const/cmp`, `f(x)`, `{p,x}` lit-free, `(Arith,Arith)/(Bit,Bit)` oracle lockout, `f(y)` + lit-free `A_y`, bounded `A_y`) | 1,218 | `76.12%` | **Closed at EVERY speed ($D \ge 1$)** |
| `stutteredPublicCursorQuad` (`A_p` on `{p, c}`) | 240 | `15.00%` | **$\Omega_{d,P}(N^{D+1}/\log^2 N)$ time (quadratic at $D = 1$)** |
| `openBranchSteeredPublicY` (`A_p` on `{p, y}`, `A_y` on `{y, c}` or `{p, c}`) | 18 | `1.12%` | **Barrier A:** branch-steered adaptive cursor (`if cond: y ← y + 1 else: p ← p + y`) |
| `openMixedLitFreeOrShift` | 124 | `7.75%` | **Barrier B:** mixed literal-free (`Arith` + `NAND`/shift) or `A_p` on `{x, y}` |

Check 3 of [bicyclic_glaa_adaptive_audit.py](../audits/bicyclic_glaa_adaptive_audit.py) explicitly verifies the newly isolated 6-instruction branch-steered gadget `if x == w_1: y ← y + 1 else: p ← p + y; x ← M[p]` escaping the `0 mod 8` base and visiting all `8/8` residues modulo `8`.

---

## 3. Verification and standard tests

- **Lean 4.19.0:** [BicyclicGlaaAdaptiveCore.lean](../lean/BicyclicGlaaAdaptiveCore.lean) compiles with exit `0`, zero `sorry`s, zero warnings, and zero axioms (`evalArithMod8_zero`, `oracle_arith_mod8_inv`, `evalGateMod8_preserves_07`, `oracle_bitwise_bit_eq_inv`, `oracle_unary_y_hits_at_most_2_mod8`, `glaaAdaptive_all_classified`).
- **Audit:** [bicyclic_glaa_adaptive_audit.py](../audits/bicyclic_glaa_adaptive_audit.py) passes all 3 checks.
- **Standard tests:** Explicitly scoped to the 3-register adaptive core of `L1S0A2B3 G{LAA}`; leaves Barriers A (`18`) and B (`124`) explicitly open (six-instruction map remains at `1,008/0/11`).
