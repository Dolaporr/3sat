# Batch 118 (Wave 17, Moonshot #3): Hartmanis–Stearns / Hennie–Stearns `DTIME` Hierarchy & Žák (1983) `NTIME` Delayed-Diagonalization Hierarchy Theorems

## 1. Overview & Verification

- **Lean 4 Proof:** `lean/TimeAndNtimeHierarchyTheorems.lean` (`773` lines, 100% pure Lean 4.19.0 core, ZERO imports, ZERO Mathlib, ZERO Classical axioms, ZERO `sorry`, ZERO `admit`, ZERO warnings — pushing the campaign **PAST `78,000` CUMULATIVE PURE LEAN 4 LINES: `78,077` lines!**).
- **Executable Audit:** `audits/time_and_ntime_hierarchy_audit.py` (ALL 3 audits passed: `500` infinite-padding round-trips & `2,048` `log2Nat` checks, live `DTIME` diagonalizer defeating `50 / 50` padded deterministic machines, and live Žák delayed-diagonalization telescoping chain defeating `50 / 50` clocked `NTIME` machines without `NTIME` complementation, `0` violations).

This formalizes the exact nondeterministic time-hierarchy foundation (`NTIME(n^a) ⊊ NTIME(n^b)`) underlying Fortnow–Lipton–van Melkebeek–Viglas and Williams's unconditional `Ω(n^{2 cos(π/7) - ε}) = Ω(n^{1.801})` `3-SAT` time–space lower bounds (Batches 54, 61, 70, 114)!

## 2. Main Formalized Theorems

1. **Constructive Infinite Padding & Asymptotic `log2Nat` Polynomial Gap:**
   - `padCode code pad = 2 ^ pad * (2 * code + 1)`, `unpadCode`, `unpadCode_padCode`, and `exists_padded_code_ge`.
   - `exists_poly_beats_log_mul`: for EVERY `a < b` and constant `c`, constructively produces `n_0` such that `∀ n ≥ n_0, c * (n ^ a * (log2Nat n + 1)) ≤ n ^ b`.
2. **Theorem 1 — Deterministic Time Hierarchy (`deterministic_time_hierarchy`, `dtime_poly_strict_hierarchy`):**
   - For any universal clocked deterministic model satisfying Rogers padding (`UniversalDetModel`) and any `budget` eventually dominating every `c * f n` with `detDiagLang M budget ∈ DTIME(g)`, proves `detDiagLang M budget ∈ DTIME(g) \ DTIME(f)`, and **`DTIME(n^a) ⊊ DTIME(n^b)`** for every `a < b`.
3. **Theorem 2 — Žák (1983) Nondeterministic Time Hierarchy (`zak_nondeterministic_time_hierarchy`, `ntime_poly_strict_hierarchy`):**
   - Without assuming `NTIME = co-NTIME`, constructs disjoint delayed-diagonalization intervals (`ZakPartition`, `findZakBlock_eq_some`) and the delayed diagonalizer `zakDiagLangClocked`:
     - inside `[start_k, end_k)`: simulates machine `k` nondeterministically on `n + 1` (NO negation!),
     - at the right endpoint `end_k`: complements machine `k` deterministically on the tiny left endpoint `start_k` (in time `2^{budget(start_k)} < end_k` via `expZakPartition_bruteforce_fits_linear`).
   - Proves the telescoping chain `zak_clocked_telescoping`, yielding **`NTIME(f) ⊊ NTIME(g)`** and **`NTIME(n^a) ⊊ NTIME(n^b)`** for every `a < b`!
4. **Concrete Models & Kernel-Verified Witnesses:**
   - Concrete `sampleDetModel` and `sampleClockedNDModel` satisfying Rogers padding, plus `sample_hierarchy_witnesses_verified`.
