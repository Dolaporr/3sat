# Prime-Power Witness Filter, Signed-Binomial Evaluation, Powered Matrix Resolvent, & Integer Polynomial Gather (Batch 178)

- **Lean proof:** [PrimePowerFilterSignedBinomialAndMatrixResolvent.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/PrimePowerFilterSignedBinomialAndMatrixResolvent.lean) (`1,658` pure Lean 4.19.0 core lines, **0 imports**, **0 warnings**, **0 axioms/sorry/admit/Classical**)
- **Independent audit:** [prime_power_resolvent_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/prime_power_resolvent_audit.py) (**ALL 4 CHECKS PASSED**)
- **Completely replaces ALL FOUR Mathlib-only upstream files in zero-import pure Lean 4.19.0 core (bringing `upstream-checks/` pure-core replacement to `12 / 14`!):**
  - [PrimePowerWitnessFilter.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/upstream-checks/PrimePowerWitnessFilter.lean) (`82` lines, Mathlib)
  - [SignedBinomialEvaluation.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/upstream-checks/SignedBinomialEvaluation.lean) (`65` lines, Mathlib)
  - [PoweredMatrixResolvent.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/upstream-checks/PoweredMatrixResolvent.lean) (`72` lines, Mathlib)
  - [IntegerPolynomialGather.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/upstream-checks/IntegerPolynomialGather.lean) (`45` lines, Mathlib)

## Milestone

Batch 178 **smashes past `145,000` cumulative pure Lean 4 lines** (`146,107` lines across `178 / 178` standalone proofs)!

## Verified Algebraic Engines (4 Sections)

1. **§1. Prime-Power Witness Filter (`PrimePowerWitnessFilter.lean` Replacement):**
   - Pure-core prime Euclid's lemma (`prime_dvd_mul`) & interior prime binomial divisibility (`prime_dvd_choose`: `p ∣ choose p k` for `0 < k < p`).
   - General Binomial Theorem (`binomial_theorem`) & constructive Frobenius power identity over `SeriesRing (zmodRing p hp)` (`series_freshman_prime`, `one_add_X_pow_prime_pow`).
   - **`choose_period` & `choose_mod_period`:** For every prime `p` and `i < p^s`, `choose (n + p^s) i % p = choose n i % p` and `choose n i % p = choose (n % p^s) i % p`.
   - **`marker_as_nonempty_subsets` & `marker_eq`:** The alternating nonempty-subset sum evaluates mod `p` to **`if p^s ∣ n then 0 else 1`**!
2. **§2. Signed-Binomial Evaluation (`SignedBinomialEvaluation.lean` Replacement):**
   - Formal power series ring `SeriesRing C` over ANY `CommRingOps R`.
   - **`negative_factor`:** `(1 + X) * ∑_{i ≤ D} (-X)^i` equals `1` in all coefficients `j ≤ D`.
   - **`truncated_eval` & `signed_truncation`:** Exact binomial truncation `∑_{j ≤ D} x^j · ((1 + X)^h)_j = (x + 1)^h` and parity evaluation `(-1)^B · ∑_{j ≤ 2B} (-2)^j · ((1 + X)^{(B+S).toNat})_j = if S % 2 = 0 then 1 else -1` for all `-B ≤ S ≤ B`.
3. **§3. Powered Matrix Resolvent & Non-Invertible Periodicity (`PoweredMatrixResolvent.lean` Replacement):**
   - Zero-import matrix algebra `Mat R m` over ANY `CommRingOps R`.
   - **`mat_telescope`, `resolvent_truncation`, `scaled_remainder`, & `coeff_before_horizon`:** `(I - M) * geom M n = I - M^n`, `det • geom M n = adj * (I - M^n)`, remainder divisible by `r^n`, and entrywise coefficient equality below horizon `k < n` over `SeriesRing C`.
   - **`adj2_mul_self`:** Explicit universal `2 × 2` Cramer identity `adj2 M * M = det2 M • I` over ANY `CommRingOps R`.
   - **`period_from_annihilator` & `reduce_power`:** `A^(cut + period) = A^cut → A^(cut + t) = A^(cut + t % period)` without invertibility.
4. **§4. Integer Polynomial Gather & Cubic Rescaling (`IntegerPolynomialGather.lean` Replacement):**
   - **`second_difference` & `high_digit_congruence`:** Quadratic Horner remainder and `modulus ∣ base^2 → modulus ∣ P(a + base·u) - (P(a) + base·P'(a)·u)`.
   - **`rescale_cubic` & `cubic_translation_int`:** Exact depressed-cubic translation and scaling identities.

## Honest Scope Distinction

These four engines are machine-verified algebraic primitives supporting Route A / odd-characteristic tensor network analysis, adaptive matrix-power queries, and packed-bank arithmetic gathers. They do **not** by themselves establish an unconditional superlinear `3-SAT` time lower bound on unrestricted word RAMs.
