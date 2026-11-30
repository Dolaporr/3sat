# Batch 113: Pudlák (JSL 1997) Monotone Feasible Interpolation for Cutting Planes (`CP`) & `CLIQUE-COLORING` Reduction

- **Lean 4 formalization:** [PudlakCuttingPlanesInterpolation.lean](../lean/PudlakCuttingPlanesInterpolation.lean) (`834` lines, pure Lean 4.19.0 core, ZERO imports, ZERO Mathlib, ZERO Classical axioms, ZERO reals, ZERO `sorry`, ZERO `admit`, ZERO warnings)
- **Executable audit:** [pudlak_cutting_planes_interpolation_audit.py](../audits/pudlak_cutting_planes_interpolation_audit.py) (all 3 audits passed: static check, live 23-step `K_3` Cutting Planes refutation with 2 Chvátal–Gomory `÷ 2` cuts & Pudlák monotone interpolant verified on all `8` 3-vertex graphs with `f(K_3) = 0` and `min bipartite = 2`, plus `100` random `CP` derivations with `0` invariant/monotonicity violations)
- **Cumulative campaign Lean 4 total:** **`73,756` pure Lean 4 lines** across `113 / 113` standalone files

## Overview

Batch 113 brings a **THIRD independent proof-complexity paradigm** — **Cutting Planes (`CP`)** — into our pure Lean 4 formalization alongside General DAG Resolution (Batches 87, 90, 97, 103) and Polynomial Calculus over `GF(3)` (Batches 108, 112). We formalize **Pudlák's (JSL 1997) Monotone Feasible Interpolation Theorem for Cutting Planes** 100% constructively using exact integer arithmetic (`Int`), linking Cutting Planes proof size directly to monotone circuit lower bounds for `CLIQUE-COLORING` (Batch 95).

## Main Theorems Proved from First Principles

1. **Integer Ceiling Division & Cutting Planes Proof System (`ceilDiv_mul_ge`, `ceilDiv_le_of_le_mul`, `ceilDiv_add_ge_of_ge`, `cpSteps_sound`):**
   - Defines exact integer ceiling division `ceilDiv x d` via Lean's Euclidean `Int.ediv` and proves its universal characterization, monotonicity, and the key Chvátal–Gomory right-soundness lemma `ceilDiv_add_ge_of_ge`: `b ≤ x + d * S → ceilDiv b d ≤ ceilDiv x d + S`.
   - Defines partitioned linear integer inequalities `LinIneq` over `(p, q, r)` and the complete `CP` proof system (`ValidCPSteps`: Left axioms with `aR = 0, aP ≥ 0`, Right axioms with `aQ = 0`, nonnegative addition, nonnegative scaling, and Chvátal–Gomory division `÷ d`), proving soundness `cpSteps_sound`.

2. **Monotone Integer Circuits & Pudlák's Constructive Interpolation (`runMonoIntCircuit_antiMono`, `evalMonoBoolOutput_mono`, `pudlak_cp_invariant`, `pudlak_cp_monotone_interpolation`):**
   - Defines DAG monotone integer circuits `MonoIntGate` (`gZero`, `gLeftAx`, `gAdd`, `gScale`, `gCeilDiv`) and proves every well-formed circuit computes an anti-monotone integer function `f(p)` (`p1 ≤ p2 → f(p2) ≤ f(p1)`), so its Boolean threshold `interp(p) := decide (f(p) ≤ 0)` is **monotone**.
   - **Main Theorem 1 (`pudlak_cp_monotone_interpolation`):** Compiles ANY `S`-line `CP` refutation `steps` of `leftAxs ∧ rightAxs` 1-to-1 into a valid monotone integer circuit `C := compileCPToMonoCircuit steps` of EXACT size `S` (`C.length = steps.length`) whose threshold `evalMonoBoolOutput nP p C` is monotone, outputs `true` on every `leftAxs`-satisfiable `p`, and outputs `false` on every `rightAxs`-satisfiable `p`.
   - **Corollary (`cp_refutation_size_ge_monotone_lb`):** Every `CP` refutation of `leftAxs ∧ rightAxs` has length `≥` the minimum monotone integer circuit size separating `leftAxs` from `rightAxs`.

3. **`CLIQUE-COLORING` Encoding & Kernel-Verified Live `K_3` Chvátal–Gomory Witness (`sample_k3_cp_interpolation_verified`):**
   - Encodes `CLIQUE_{n, k}` (`cliqueCardAx`, `cliqueEdgeAx`, proved `IsMonotoneLeftAx`) and `(k-1)`-`COLORING` (`colorCoverAx`, `colorEdgeAx`, proved `IsRightAx`).
   - Constructs a concrete 23-step Cutting Planes refutation `k3CPRefutation` of `CLIQUE_3 ∧ 2-COLORING` on `K_3` using **two essential Chvátal–Gomory `÷ 2` cuts** (`-2r0 - 2r1 - 2r2 ≥ -3 ⊢ -r0 - r1 - r2 ≥ -1` and `+2r0 + 2r1 + 2r2 ≥ 3 ⊢ r0 + r1 + r2 ≥ 2 ⊢ 0 ≥ 1`), and kernel-verifies by `decide` that the extracted size-23 Pudlák interpolant outputs `true` on `K_3` and `false` on all `7` bipartite 3-vertex graphs.

## Scientific Scope & Open Barriers

Combined with Pudlák's monotone real/integer circuit extension of Razborov (1985) / Alon–Boppana (1987) (`2^{Ω(n^{1/8})}`, formalized for monotone Boolean circuits in Batch 95), `pudlak_cp_monotone_interpolation` establishes exponential lower bounds for Cutting Planes refutations of `CLIQUE-COLORING` (and directly implies `2^{Ω(n^{1/8})} / poly(log M)` for bounded-coefficient `CP*` via Batch 95). Cutting Planes lower bounds do not imply deterministic abstract-RAM lower bounds for general `3-SAT`, and feasible interpolation fails for Frege / Extended Frege assuming standard cryptographic hardness.
