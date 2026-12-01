# Modular-SAT Adaptive Parity Thresholds (`16, 26, 36, 38`) & Exact Degree-40 Polynomial Query Lower Bounds

**Batch 184 (Wave 30 Moonshot #4)** — Pure Lean 4.19.0 core formalization (`1,207` lines, zero imports, zero warnings):
- Proof: [`lean/ModularSatAdaptiveParitiesAndDegreeForty.lean`](../lean/ModularSatAdaptiveParitiesAndDegreeForty.lean)
- Audit: [`audits/modular_sat_adaptive_parities_audit.py`](../audits/modular_sat_adaptive_parities_audit.py) (**ALL 4 CHECKS PASSED**)

## What Was Kernel-Verified

This standalone proof supersedes the core theorems of the `lumina-rank-two` proof suite (`WeightedFiberIsolation`, `LocalParityPackets`, `ParityPacketInduction`, `SharpTwoParityExample`, `PolynomialPinDegrees`, `SparsePinMonomials`, `CharacterPacketDegree`) and kernel-verifies all four interconnected modular-SAT papers:
- `notes/one-adaptive-parity-on-modular-sat-files.md` (`6q - 4 = 26`)
- `notes/two-adaptive-parities-on-modular-sat-files.md` (`8q - 4 = 36`)
- `notes/three-adaptive-parities-on-modular-sat-files.md` (`8q - 2 = 38`, all 10 Fano-plane certificates)
- `notes/polynomial-queries-after-the-two-low-residues.md` (exact minimum degree `2q(q - 1) = 40`, `Θ(M^40)` sparse monomials, off-characteristic character degree `2D ≥ s`, and `20 + 42 = 62` two-prime mixed-field gap)

### 1. One Adaptive Parity (`6q - 4`) & Weighted Fiber Möbius Isolation
- `weighted_fiber_mobius_isolation`: Exact inclusion-exclusion over `U ⊆ S` over ANY `RingOps R` (`mobiusSum = 1` iff `S ⊆ J`, `0` otherwise), isolating the maximal monomial `a_S` in the low-fiber degree lower bound.
- `one_parity_case_split_arithmetic` & `sharp_one_parity_6q_minus_4`: Both branches at `t = 6q - 3` (`z ≥ 2q - 2` parity-neutral pairing vs `z < 2q - 2` Walsh degree contradiction `3q - 2 ≥ 3q - 1`) close cleanly, matched by exact sharpness of the `6q - 4` all-label-1 signed-axis construction.

### 2. Two Adaptive Parities (`8q - 4`) — Local 7- & 5-Position Packets & Disjoint Induction
- `odd_mod_no_three_pairwise_opposites` & `odd_mod_opposite_shift_nonzero`: Core odd-modulus group lemmas in `(ℤ / qℤ)²`.
- `seven_positions_usable_le_two` & `five_positions_usable_le_three`: Constructive extraction of a usable group of size `≤ 2` from any `7` positions and size `≤ 3` from any `5` positions over `𝔽_2^2` labels and odd modulus `q`.
- `two_parity_disjoint_packet_budget` & `sharp_two_parity_8q_minus_4`: `2k + 3` positions yield `k` pairwise disjoint usable groups (`8q - 3` at `k = 4q - 3`), matched by exact sharpness of the `8q - 4` two-axis construction.

### 3. Three Adaptive Parities (`8q - 2`) — All 10 Fano-Plane Certificates & Even-Cycle Lemma
- `all_ten_fano_certificates_verified`: Direct kernel verification of ALL **10** Fano-plane rows (sizes `9, 11, 13` yielding `2, 3, 4` disjoint zero-XOR sets within profile multiplicities).
- `even_cycle_two_forbidden_forces_zero_const`, `sharp_three_parity_8q_minus_2`, & `q5_and_q25_allowance_progression`: Odd-modulus even-cycle sign lemma (`q ∣ c + s ∧ q ∣ c - s → q ∣ c ∧ q ∣ s`), sharp `8q - 2` example, and exact progression `16, 26, 36, 38` at `q = 5` (`96, 146, 196, 198` at `q = 25`).

### 4. Exact Minimum Polynomial Degree `2q(q - 1) = 40`, Sparse Monomials `Θ(M^{2d})`, & Off-Characteristic Character Degree
- `origin_indicator_degree_lb`: `deg(P) + 2(q - 1) ≥ 2(q² - 1)` forces `deg(P) ≥ 2 q (q - 1)` (`= 40` at `q = 5`, `= 84` at `q = 7`, `= 1200` at `q = 25`).
- `choose_mul_choose_sub` & `sparse_pin_monomials_cleared_lb`: Exact binomial identity `C(M, d) C(M - d, n₀ - d) = C(M, n₀) C(n₀, d)` gives cleared two-bank covering bound `C(M, d)² ≤ K · C(n₀, d)²` (`Θ(M^40)` terms at `q = 5`).
- `character_product_deg_lb` & `character_eigenfunction_two_deg_ge_s`: Pure inductive proof over ANY integral domain `RingOps R` (`c_j ≠ 0, 1`) that `deg(g) ≤ D₁` and `deg(χ · g) ≤ D₂` force `s ≤ D₁ + D₂`, so `χ · g = g` implies **`s ≤ 2 · deg(g)`**.
- `two_prime_mixed_field_gap`: `20 + 42 = 62` total degree across `𝔽_5, 𝔽_7` vs linear `Ω(N)` in any single fixed field.

## Scope & Scientific Honesty
These results establish sharp read allowances (`16, 26, 36, 38` at `q = 5`), exact matching-characteristic polynomial degree `40` and `Θ(M^40)` monomial expansion lower bounds, and linear off-characteristic degree lower bounds on modular SAT files. An ordinary RAM can still scan the selectors and maintain modular counters in `O(M)` time, so these structural query lower bounds do not by themselves yield a superlinear unrestricted word-RAM `3-SAT` time lower bound.
