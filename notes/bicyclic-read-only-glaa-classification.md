# Structural classification of bicyclic `L1S0A2B3 G{LAA}`: 2-register exclusion (including bidirectional `+1 / -1` heads) and stuttered-public $\Omega_P(N^{D+1}/\log^2 N)$ bounds

The bicyclic read-only class `L1S0A2B3 G{LAA}` (`51,840` labeled graphs) is the single largest read-only `OPEN` class in the six-instruction control map. This note proves three sharp structural reductions covering all `216` bicyclic `(cycle-membership, register-allocation, cursor-kind)` patterns:
1. **Unique internal fork (`bicyclic_at_most_one_internal_fork`):** Reaching both `YES` and `NO` uses at least `2` of the `6` outgoing branch edges, leaving at most `4` internal branch edges across `3` branches in the recurrent SCC; hence every genuinely bicyclic `G{LAA}` graph has **at most one internal binary fork `B_fork`** generating two simple cycles $(C_0, C_1)$.
2. **All-speed exclusion of ALL $\le 2$-register configurations — including bidirectional `+1 / -1` tape heads (`two_reg_single_context_cannot_eq`, `two_reg_single_context_cannot_xor`):** Spending both ALUs on the cursor (`if cond: p ← p + 1 else: p ← p - 1; x ← M[p]`) leaves zero hidden registers besides `(p, x)`, so every private probe leaves at most **one** live context. Exhaustive formal verification over all $5^4 \times 2 = 1{,}250$ single-context 2-query machines confirms `14/16` total functions are realized while **EQ and XOR are both impossible** at every speed ($D \ge 1$).
3. **Unconditional $\Omega_{d,P}(N^{D+1}/\log^2 N)$ time bound (quadratic $\Omega_P(N^2/\log^2 N)$ at $D = 1$) for ALL 3-register public-stride bicyclic programs — even when `p ← p + d` is conditionally guarded by `B_fork` (`stuttered_switches_eq_compressed`, `stuttered_bicyclic_time_lower_bound`):** Spending one ALU on a public stride `p ← p + d` ($d$ odd) and the second ALU on an arbitrary conditional/shared accumulator `y ← F_2(y, x)` forces `p` to move strictly by `0` (stutter) or `+d` on every step. Because stuttering creates **zero** extra ownership switches and every full lap of `Q` advances takes at least `Q` total steps, every public-stride bicyclic `G{LAA}` program requires $\Omega_{d,P}(N^{D+1}/\log^2 N)$ time!

---

## 1. Exhaustive `216`-pattern map of `L1S0A2B3 G{LAA}`

`bicyclicGlaa_all_classified` in [BicyclicReadOnlyGlaaAnalysis.lean](../lean/BicyclicReadOnlyGlaaAnalysis.lean) covers all $3^3 \times 4 \times 2 = 216$ structural configurations `(mL, mA1, mA2, ra, ck)` (`0` uncovered):

| Structural family | Patterns | Status / lower bound |
| --- | ---: | --- |
| `twoRegClosedAllSpeed` (`<= 2` mutable registers, incl. `+1 / -1` head) | 162 | **Closed at EVERY speed ($D \ge 1$)** (`two_reg_single_context_cannot_eq/xor`) |
| `unicyclicCollapseD1` (`5` degenerate cycle memberships $\times 2$) | 10 | **Closed at $1 \le D < 2$** (collapses to unicyclic `L1S0A2B2`) |
| `stutteredPublicQuad` (`3`-reg shared or guarded `p ← p + d` + accum `y`) | 22 | **$\Omega_{d,P}(N^{D+1}/\log^2 N)$ time (quadratic at $D = 1$)** (`stuttered_bicyclic_time_lower_bound`) |
| `openAdaptiveBicyclic` (`3`-reg adaptive cursor `p ← F(p, y/x)` + fork) | 22 | **Sole subquadratic frontier in `L1S0A2B3 G{LAA}`** |

In particular, no `L1S0A2B3 G{LAA}` program can build a 3-register bidirectional `+1 / -1` tape head with an accumulator (that requires at least `3` ALUs), so beating $\Omega_P(N^2 / \log^2 N)$ time inside `L1S0A2B3 G{LAA}` strictly requires an **adaptive data-dependent 3-register cursor**.

---

## 2. Verification and standard tests

- **Lean 4.19.0:** [BicyclicReadOnlyGlaaAnalysis.lean](../lean/BicyclicReadOnlyGlaaAnalysis.lean) compiles with exit `0`, zero `sorry`s, zero warnings, and zero axioms (`bicyclic_at_most_one_internal_fork`, `eval2Q_stabilizes_at_2`, `two_reg_single_context_cannot_eq`, `two_reg_single_context_cannot_xor`, `countAdvances_le_length`, `stuttered_switches_eq_compressed`, `stuttered_bicyclic_time_lower_bound`, `bicyclicGlaa_all_classified`).
- **Audit:** [bicyclic_read_only_glaa_audit.py](../audits/bicyclic_read_only_glaa_audit.py) passes all 3 checks.
- **Standard tests:** Explicitly scoped to `L1S0A2B3 G{LAA}`; leaves the `22` 3-register adaptive bicyclic patterns explicitly open (six-instruction map remains at `1,008/0/11`).
