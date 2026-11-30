# Collapsing 84.1% of the `L1S1A1B3 G{LSA}` Adaptive Bicyclic Writable Core (`93.05%` Total Closure)

**Date:** 30 November 2026  
**Lean proof:** [`lean/BicyclicGlsaAdaptiveCore.lean`](../lean/BicyclicGlsaAdaptiveCore.lean) (pure Lean 4.19.0 core, zero `sorry`, zero warnings, zero axioms)  
**Executable audit:** [`audits/bicyclic_glsa_adaptive_audit.py`](../audits/bicyclic_glsa_adaptive_audit.py) (all 3 checks passed)  
**Scope:** The `4,680`-configuration `openAdaptiveBicyclicStore` core of `L1S1A1B3 G{LSA}` (`51,840` labeled graphs, `26,244` total configs) isolated in [`notes/bicyclic-writable-glsa-classification.md`](bicyclic-writable-glsa-classification.md).

---

## 1. Summary of Results

Modeling `L1S1A1B3 G{LSA}` under an **omniscient oracle** that chooses at every step which individual atomic operation `ev ∈ {load, store, alu}` executes (strictly subsuming every bicyclic branch guard and cyclic instruction schedule), we close **`3,936 / 4,680` (`84.10%`)** of the remaining adaptive writable core at **every speed ($D \ge 1$)**:

| Rule (`GlsaRefinedRule`) | Configs | % of `26,244` | Status ($D \ge 1$) | Mechanism (Lean Theorem) |
| :--- | :---: | :---: | :--- | :--- |
| `priorClosedBatch13` | `20,484` | `78.05%` | **CLOSED** | Unicyclic collapse, const load/ALU, guarded bounded-palette |
| `stutteredLocalOrScratchQuad` | `864` | `3.29%` | **QUADRATIC** | $\Omega_{d,P}(N^{D+1}/\log^2 N)$ stuttered local/scratch store |
| `conditionalCrossedScanBatch18` | `216` | `0.82%` | **PARTIAL** | All unshifted quadratic (omniscient oracle) + `cond(x, c)` dichotomy |
| `oracleBitwiseBitEqClosed` | **`1,560`** | `5.94%` | **NEWLY CLOSED** | Two-equal-bits lockout `bitEq j k` (`glsa_oracle_bitwise_bit_eq_inv`, even `c = -1`) |
| `oracleShrotOrbitClosed` | **`1,560`** | `5.94%` | **NEWLY CLOSED** | $O_P(w) = O_P(\log N)$ shift/rotate orbit (`glsa_oracle_shr/shl/rot_orbit_inv`) |
| `oracleArithLiteralFreeMod8Closed` | **`672`** | `2.56%` | **NEWLY CLOSED** | Mod-8 lockout `p_t % 8 = x_t % 8 = 0` (`glsa_oracle_literal_free_arith_mod8_inv`) |
| `oracleArithUnaryConstStoreClosed` | **`144`** | `0.55%` | **NEWLY CLOSED** | Constant store `vS = c`, `!hasP`: $\le 2\|B\| + 1 = O_P(1)$ addresses (`glsa_oracle_unary_const_store_palette_inv`) |
| `openGlsaArithAdaptiveCore` | **`744`** | `2.83%` | **OPEN** | Irreducible arithmetic adaptive bicyclic core (with odd literal `c` + `p` feedback) |
| **Total `L1S1A1B3 G{LSA}`** | **`26,244`** | **`100%`** | **`24,420` (`93.05%`) CLOSED; `25,284` (`96.34%`) CLOSED/QUAD** | `glsaAdaptive_all_classified` (`0` uncovered) |

This shrinks the open adaptive core of the largest writable six-instruction class (`51,840` labeled graphs) by **more than 6×** (`4,680 → 744`), leaving just `2.83%` of `G{LSA}` as the irreducible arithmetic adaptive writable frontier.
