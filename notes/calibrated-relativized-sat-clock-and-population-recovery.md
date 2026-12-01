# Barrier (a)/(c): Calibrated Relativized SAT Clock (`DTIME^A[O(n^p)]` vs `Ω(n^p)`), Pairwise-Uniform Translates, Population Recovery (`1 + ⌊log₂ s⌋`), & Padded Fixed-Point Recovery

**Wave 23 Unrestricted-RAM Moonshot #3 (Batch 148 — 1 December 2026).** Kernel-verifies the complete calibrated relativized SAT clock machinery, exact-census two-sided stage diagonalization, pairwise-uniform punctured-Hadamard translates, adaptive population recovery + parity tightness, and padded fixed-point oracle recovery of [relativized-clock.md](relativized-clock.md) in pure Lean 4.19.0 core ([CalibratedRelativizedSatClockAndPopulationRecovery.lean](../lean/CalibratedRelativizedSatClockAndPopulationRecovery.lean), `1,457` lines; ZERO imports, ZERO Mathlib, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`Classical.*`, ZERO warnings) and independently audited ([calibrated_relativized_sat_clock_audit.py](../audits/calibrated_relativized_sat_clock_audit.py)).

## 1. Kernel-Verified Theorems in `CalibratedRelativizedSatClockAndPopulationRecovery.lean`

1. **Well-Founded Recursive Oracle `A` (`Q_p(C) = 1 · C · 1^P`) & Wrapper Injectivity:**
   - **`wrapperLen_strictMono`** & **`wrapperLen_injective`**: total wrapper length `1 + m + 2·m^p·log2Pos(m)` is strictly increasing in core length `m` for every `p`, uniquely determining `m`.
   - **`embedded_query_lt_wrapper`**: every embedded query of length `q ≤ m` is strictly shorter than `wrapperLen p m`, certifying well-foundedness of the recursive oracle `A_p(R)`.
2. **Adaptive Oracle Replay, One-Bit Support Budget Exclusion, & Constructive Stage Diagonalization:**
   - **`adaptive_replay_preserves_output`**: agreement of `R₁, R₂` on the finite probed transcript `traceProbes R₁ T` preserves the exact adaptive execution output and probe transcript.
   - **`one_bit_support_excludes_long_wrapper`**: a `t`-step RAM starting with `n₀` one-bits and writing `≤ stepOnes` one-bits per step cannot expose a well-formed wrapper of core length `≥ mMin` when `n₀ + t · stepOnes < padLen p mMin`.
   - **`exists_unprobed_in_range`** & **`calibrated_stage_diagonalization`**: **100% constructively** plants a unique member `yStar < 2^h` (exact census `= 1`, two-sided unique witnesses!) leaving `evalTree R_new T = evalTree R_tmp T` while forcing `B(yStar) ≠ evalTree R_new T`, defeating EVERY clocked `o(n^p)` oracle RAM (yielding both `p = 1` linear-time SAT and `p = 4` quartic SAT relativized worlds!).
3. **Pairwise-Uniform Punctured-Hadamard Translates (`v_3 = v_1 ⊕ v_2`):**
   - **`hadamard_translate_1coord_uniform`**: for EVERY `1 ≤ i < 2^r` and EVERY translate `t`, each bit `b` occurs on EXACTLY `2^{r - 1}` messages `a < 2^r` (`2 · count = 2^r`).
   - **`hadamard_translate_2coord_uniform`**: for EVERY pair `1 ≤ i < j < 2^r` and EVERY translate `t`, each bit pair `(b₁, b₂)` occurs on EXACTLY `2^{r - 2}` messages (`4 · count = 2^r`), proved via an explicit bit-flip / 2-pivot involution (`countRange_eq_of_involution`).
   - **`hadamard_translate_3coord_separator`**: `x₁ ⊕ x₂ ⊕ x₃ = B(t)` identically on every codeword of the translate, so `(0, 0, 0)` occurs `2^{r - 2}` times if `B(t) = false` and `0` times if `B(t) = true`.
4. **Exact Population Recovery (`≤ 1 + ⌊log₂ s⌋`) & Tight Parity-Class Lower Bound:**
   - **`population_extract_unique_member`**: for ANY nonempty set `X` of `s < 2^{k+1}` pairwise distinct `h`-bit strings, adaptive smaller-half splitting (`exists_halving_split`) isolates a unique member using a coordinate pattern of width `≤ k` (hence `≤ k + 1 = 1 + ⌊log₂ s⌋` to read all bits).
   - **`parity_classes_agree_on_width_le_t`**: on `t + 1` bits, the even-parity and odd-parity classes (size `2^t` each) have IDENTICAL counts on every coordinate pattern of width `≤ t`.
5. **Padded Fixed-Point Oracle Recovery (`padded_fixed_point_tier_containment`):**
   - For `N₀ = 4`, `N_{j+1} = N_j^p`, every valid wrapper of length `≤ N_{j+1}` has core length `m ≤ N_j`, ensuring every embedded oracle query falls strictly inside tier `j`.

## 2. Reproducing the Checks

```bash
lean lean/CalibratedRelativizedSatClockAndPopulationRecovery.lean
python3 audits/calibrated_relativized_sat_clock_audit.py
```
