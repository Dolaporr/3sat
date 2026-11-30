# Batch 111: Baker–Gill–Solovay (1975) Relativization Barrier (`∃ A, P^A = NP^A` and `∃ B, P^B ≠ NP^B`)

- **Lean 4 formalization:** [BakerGillSolovayRelativizationBarrier.lean](../lean/BakerGillSolovayRelativizationBarrier.lean) (`993` lines, pure Lean 4.19.0 core, ZERO imports, ZERO Mathlib, ZERO Classical axioms, ZERO `sorry`, ZERO `admit`, ZERO warnings)
- **Executable audit:** [baker_gill_solovay_relativization_audit.py](../audits/baker_gill_solovay_relativization_audit.py) (all 3 audits passed: static check, `100` random `NP^{QBF}` oracle circuits vs single compiled `QBF` query, and live finite-stage diagonalization defeating `10 / 10` adaptive deterministic oracle machines)
- **Cumulative campaign Lean 4 total:** **`71,099` pure Lean 4 lines** across `111 / 111` standalone files

## Overview

Alongside **Razborov–Rudich Natural Proofs** (Batch 107), the **Baker–Gill–Solovay (SICOMP 1975) Relativization Barrier** is the foundational structural barrier explaining why black-box diagonalization alone cannot separate `P` from `NP` (or prove superpolynomial deterministic lower bounds for `3-SAT`): any argument that remains valid identically relative to every oracle `O` would contradict either `P^A = NP^A` or `P^B ≠ NP^B`.

## Main Theorems Proved from First Principles

1. **Part 1 — Collapse Oracle `P^{QBF} = NP^{QBF}` (`bgs_collapse_oracle_p_eq_np`, `qbfSize_compileNPOracleCircuit_eq`):**
   - Defines Quantified Boolean Formulas (`QBF`) with computable semantics `evalQBF` and exact syntactic size `qbfSize`.
   - Defines well-formed `NP^{QBF}` oracle circuits (`OracleCircuit`, `gatesWellFormed`) whose gates are Boolean operations OR non-circular `QBF` oracle gates referencing strictly earlier wires.
   - Constructs `compileNPOracleCircuit C x : QBF` wrapping Tseitin gate-consistency quantifiers (`compileGates`), `mWit` existential witness quantifiers (`wrapExists`), and input-pinning quantifiers (`pinInputs`).
   - Proves **exact semantic equivalence** (`evalQBF_compileGates_iff`, `bgs_collapse_oracle_p_eq_np`):
     $$\mathrm{evalQBF}(\vec{0},\, \mathrm{compileNPOracleCircuit}(C, x)) = \mathrm{true} \iff \exists w \in \{0,1\}^{m_{\mathrm{wit}}},\; \mathrm{evalOracleCircuit}(C, x, w) = \mathrm{true},$$
     and **strictly linear query size** (`qbfSize_compileNPOracleCircuit_eq`):
     $$\mathrm{qbfSize}(\mathrm{compileNPOracleCircuit}(C, x)) = 11|x| + m_{\mathrm{wit}} + 1 + 9|C.\mathrm{gates}| + 2\sum_{g \in C.\mathrm{gates}} \mathrm{qbfSize}(g).$$

2. **Part 2 — Separating Oracle `P^B ≠ NP^B` (`bgs_diagonalization_beats_machine`, `bgs_no_machine_decides_diag_lang`):**
   - Models deterministic oracle computations via adaptive query trees (`QTree`), proving query-count bound `traceQueries_length_le_depth` and the Oracle Agreement Lemma `evalQTree_eq_of_agree_on_trace`.
   - Defines disjoint unary length blocks `blockAddr n w = 2^n + w` (`w < 2^n`) and the 1-query `NP^O` language `inUnaryWitnessLang O n ↔ ∃ w < 2^n, O(2^n + w) = true` (`unaryWitnessVerifier_correct`, `unaryWitnessVerifier_depth_le_one`).
   - Proves constructive pigeonhole unqueried-string selection (`pickUnqueried_spec`: if `qs.length < 2^n`, then `pickUnqueried n qs < 2^n` and `blockAddr n (pickUnqueried n qs) ∉ qs`).
   - Builds the computable finite-stage partial oracles `stageState E k` and defines the **100% constructive limit oracle** `diagOracle E q := (stageState E (q + 1)).oracle q` (zero Classical choice!).
   - Proves `stageState_oracle_stable`, `diagOracle_eq_stage`, and **Main Theorem `bgs_diagonalization_beats_machine`**: for every machine `k` in any sub-exponential-query enumeration `E`, at `nk = stageLen E k`,
     $$\mathrm{evalQTree}(\mathrm{diagOracle}\,E,\; E.\mathrm{machine}\,k\,n_k) = \mathrm{true} \iff \neg\,\mathrm{inUnaryWitnessLang}(\mathrm{diagOracle}\,E,\, n_k).$$

3. **Part 3 — Combined Relativization Barrier & Kernel-Verified Witnesses:**
   - `baker_gill_solovay_relativization_barrier` packages Parts 1 & 2 together.
   - `sample_qbf_collapse_verified` kernel-verifies a concrete `NP^{QBF}` circuit with a universally quantified oracle gate compiled into a single `QBF` query of exact size `52`.
   - `sample_bgs_stage_table_verified` & `sample_bgs_diagonalization_verified` kernel-verify the live limit oracle `diagOracle sampleEnum` defeating a concrete adaptive machine family at lengths `[2, 4, 6]`.

## Connection to the Campaign

This theorem formalizes why **non-relativizing techniques** — such as algebraic/arithmetization proofs (Toda's Theorem in Batch 106, Razborov–Smolensky in Batch 67), explicit structural RAM/circuit models (our six-instruction RAM control map), and proof-complexity lower bounds (Resolution in Batches 87–103, Polynomial Calculus in Batch 108 & upcoming Batch 112) — are essential for making genuine progress on `3-SAT` lower bounds.
