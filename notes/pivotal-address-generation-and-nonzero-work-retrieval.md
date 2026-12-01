# Pivotal Proper 3-SAT Address Generation & Unrestricted-RAM Nonzero-Work-Word Retrieval Lower Bounds

**Batch 183 (Wave 30 Moonshot #3 — SMASHED PAST `150,000` PURE LEAN 4 LINES!)** — Pure Lean 4.19.0 core formalization (`1,121` lines, zero imports, zero warnings):
- Proof: [`lean/PivotalAddressGenerationAndNonzeroWorkRetrieval.lean`](../lean/PivotalAddressGenerationAndNonzeroWorkRetrieval.lean)
- Audit: [`audits/pivotal_address_nonzero_retrieval_audit.py`](../audits/pivotal_address_nonzero_retrieval_audit.py) (**ALL 4 CHECKS PASSED**)

## What Was Kernel-Verified

This standalone proof supersedes BOTH `lean/PivotalProperSATCore.lean` and `lean/OneWatchedWorkAddress.lean`, kernel-verifying ALL core theorems of:
- `notes/pivotal-address-generation-around-an-np-complete-core.md`
- `notes/fast-sat-must-retrieve-nonzero-work-words.md`

### 1. Pivotal Proper 3-SAT Core, Exact Edit Degree, & Mandatory ALU Address Generation
- `four_clause_pin_equiv` & `sign_rail_core_equiv`: Exact four-clause proper-3CNF pin equivalence and `x₆`-gated sign-rail encoding (`x₆ = false` always SAT; `x₆ = true` equisatisfiable with original 3-CNF `H`).
- `pivotal_chain_sat_iff`: Exact chain equivalence for `m` links with edit bits `(u, v)` and core verdict `s`: satisfiable iff `(∀ i < m, v i = false) ∧ (s = true ∨ ∃ i < m, u i = true)`.
- `exact_edit_polynomial_matches_verdict`, `boolDiffR_prodOneMinus`, & `edit_poly_exact_degree_both_verdicts`: Over ANY abstract `RingOps R` with `1 ≠ 0` (every field of every characteristic!), `G_s(u, v) = (∏ (1 - v_i)) · (1 - (1 - s) · ∏ (1 - u_i))` matches the exact verdict on all `2^(2m)` edit vectors, has exact `2m`-th finite difference **`-1`** on UNSAT cores (exact degree `2m`, `+2` per link) and exact `m`-th `v`-difference **`(-1)^m`** on SAT cores (exact degree `m`, `+1` per link).
- `ascii_single_bit_edits_and_msb_exclusion` & `alu_address_generation_lb`: Exact single-bit ASCII edits `'1' ^ '5' = 4` and `'3' ^ '7' = 4`, MSB `≥ 9` address exclusion `M ≤ 2^(w - 5) → M < 9 · 2^(w - 8)`, and mandatory `≥ m - K` distinct numerical ALU address-generating instructions on BOTH verdicts.
- `decFlips_potential` & `decimal_counter_amortized_digits`: Exact base-10 carry potential **`9 · natSum decFlips m + decDigitSum m = 10 · m`**, proving `9 · natSum decFlips m ≤ 10 · m` (`≤ 10/9` digit writes per increment).

### 2. Unrestricted-RAM Nonzero-Work-Word Retrieval & Single-Watched-Address Projection
- `runMonitor_verdict_indep`, `runMonitor_flag_monotone`, `watched_address_sound_on_accept`, & `watched_address_complete_on_reject`:
  For ANY adaptive deterministic RAM program with ANY stateful predictor (including zero predictor `pred = 0` and input-dependent read-only advice `Z`), if true discrepancy/nonzero-retrieval addresses lie in `S_*`:
  - **True acceptance (`runTrue = true`):** For EVERY proposed set `S` (even dishonest!), either the projected run does not reject OR there exists a single watched address `watch` whose passive last-write monitor flags a discrepancy!
  - **True rejection (`runTrue = false`):** Choosing `S = S_*` agrees step-for-step with the true run, rejects, and NEVER flags an error at ANY watched address!
- `cubic_two_c_minus_c3_le_one`, `poly_region_implies_ec2_lt_1`, & `poly_exponent_boundaries`:
  Proves `c ≥ 1 ∧ c(c + e) < 2 → e · c² < 1` via exact cleared cubic expansion `2 c - c³ ≤ 1`, plus exact boundary verifications for `(c = 6/5, e < 7/15)`, `(c = 4/3, e < 1/6)`, and `(c = 1, e < 1)`.
- `log_exponent_contraction_3a_plus_11` & `log_exponent_contraction_3a_plus_12_decimal`:
  Exact alternation-trading decrement `-1/2` per round reaching `u < 0` in `2A + 1` rounds at `b = 3a + 11` (packed / lookup-table DIMACS) and `b = 3a + 12` (digit-at-a-time decimal DIMACS).

## Scope & Scientific Honesty
These results establish unconditional lower bounds on mandatory address-generating instructions (`m - O(C+1)` on both verdicts) and on distinct nonzero-retrieval (or predictor-discrepancy) work addresses (`c(c+e) < 2`, `> C N / log^11 N` at `O(N)` time) for unrestricted deterministic word-RAM SAT solvers. They allow a linear-time solver that retrieves nonzero data at a linear number of distinct work addresses and do not by themselves establish an unconditional superlinear `3-SAT` time lower bound.
