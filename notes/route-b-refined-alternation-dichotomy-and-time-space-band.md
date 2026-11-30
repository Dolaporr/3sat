# Route B/C: Refined `L²`-Sharper Alternation Dichotomy, Polynomial Dial, & End-to-End FLMV/Williams Time-Space Band

**Batch 139 (Wave 21 Moonshot #4 — Crossing `100,000` Pure Lean 4 Lines).**
This note summarizes the pure Lean 4.19.0 core formalization in [RouteBRefinedAlternationDichotomyAndTimeSpaceBand.lean](../lean/RouteBRefinedAlternationDichotomyAndTimeSpaceBand.lean) (`1,810` lines, zero imports, zero Mathlib, zero axioms, zero warnings) and its independent executable audit [route_b_refined_dichotomy_time_space_band_audit.py](../audits/route_b_refined_dichotomy_time_space_band_audit.py).

## 1. What Is Proved (Closing Open Gaps in Route B & Route C)

### 1.1 Signed-Query Alternating Trees, Two-Cap Truncation (`P_s, P_b`), & Two-Default Agreement
Closes §4.1 and §5 of [alternation-dichotomy-for-dimacs-sat.md](alternation-dichotomy-for-dimacs-sat.md) ("The signed-query induction was checked by hand" and "Lemma 3 re-derives only the cost, not the driver's two caps or the two-default test"):
- **`evalSigned_le_trueVal` & `trueVal_le_evalSigned`**: By structural induction over arbitrary finite alternating computation trees (`AltTree`), with BOTH a step cap `P_s` AND a player-switch choice-bit prefix cap `P_b` AND a switch-depth cap `remSwitches`, the decoded signed-query evaluator satisfies
  $$\operatorname{decodeSigned}(q, \operatorname{evalSigned}(\dots, d=\text{false}, T)) \le \operatorname{trueVal}(T) \le \operatorname{decodeSigned}(q, \operatorname{evalSigned}(\dots, d=\text{true}, T))$$
  with exact De Morgan polarity inversion across `∃ ↔ ∀` player switches.
- **`driverTwoDefault_sound_on_agree`**: Whenever the deterministic-prefix + two-default driver `driverTwoDefault k Ps Pb T` returns `some ans`, `ans = T.trueVal` unconditionally — even on trees that violate `Ps`, `Pb`, or `k`.
- **`driverTwoDefault_exact_when_good`**: Whenever `k ≥ 1`, `T.maxSteps ≤ Ps`, `T.rootSwitchBits ≤ Pb`, and `T.rootBlocks ≤ k`, neither cap ever triggers and `driverTwoDefault k Ps Pb T = some T.trueVal`.

### 1.2 Refined `L²`-Sharper Alternation Dichotomy (Lemma 3) & Polynomial Dial (`SAT ∈ O(N^c)`)
Closes BOTH open strengthenings in §4 of [alternation-dichotomy-for-dimacs-sat.md](alternation-dichotomy-for-dimacs-sat.md):
- **`refinedClock_exact` & `refined_alternation_dichotomy_L2_sharper`**: Under `SAT ∈ O(N · L^a)` (`A = a + 3`), direct child compilation charges `O((n + P_b) · L)` bits for the public input and switch-bit prefix instead of `O((n + P_b) · L³)`, yielding exact recursive cost `K^k · (P_s · L^{A·k} + (n + P_b) · L^{A·k - 2})`. Paired with the two-cap driver (`C_k = 6 · K^k`) and the `n²` diagonal `J`, EITHER no `O(N · L^a)` RAM decides `F_red`, OR on `D`'s own cylinder `p_D` no large `Good_k` extension satisfies
  $$C_k \cdot \bigl(s \cdot L^{(3+a)k} + (n + b) \cdot L^{(3+a)k - 2}\bigr) \le n^2,$$
  sharpening the public-input and switch-bit budget `(n + b)` by a full factor of **`L²`**.
- **`polyClock_eq_closed`, `nativeWidth_poly_le`, & `polynomial_dial_alternation_dichotomy`**:
  - Exact closed form of the polynomial clock tower: `polyClock K c P k = K ^ (geoSum c k) * P ^ (c ^ k)` where `geoSum c k = 1 + c + … + c^{k-1}`.
  - Generalized polynomial native-width bookkeeping (closing "needs the width accounting beyond `n³` redone"): for ANY polynomial exponent `τ ≥ 1`, `C ≤ n`, `n ≥ 2`, and `N ≤ C · n^τ`,
    $$\operatorname{nativeWidth}(N) \le (\tau + 2) \cdot \operatorname{nativeWidth}(n),$$
    so `O(τ)` constant host limbs suffice for arbitrary polynomial clocks `n^τ`.
  - Under `SAT ∈ O(N^c)` (`c ≥ 1`), for every `k ≥ 1` and diagonal clock `n^τ` (`τ > c^k`), on `D`'s own cylinder `p_D` no `Good_k` extension can satisfy `2 · (K · L^{3c})^{\operatorname{geoSum}(c,k)} · (n + s + b)^{c^k} ≤ n^τ`, excluding any `k`-block `o(n^{τ/c^k} / \operatorname{polylog} n)` alternating speedup of `J_τ`.

### 1.3 End-to-End FLMV / Williams Logarithmic Time-Space Band (`O(n L^a)` vs `O(n / L^{2a+8})` & `O(n / L^{2a+7})`)
Formalizes the full chain of [sat-time-space-band.md](sat-time-space-band.md) in pure Lean 4 core:
- **`oneLevel_checkpoint_equiv` & `twoLevel_nested_checkpoint_equiv`**: Constructive semantic equivalence (zero classical axioms, requiring only `DecidableEq State`) between stuttering deterministic acceptance over `P₁ · P₂ · δ` steps and the 2-level nested `∀ C (outer) ∃ i < P₁ ∀ D (inner) ∃ j < P₂` defect predicate (FLMV Lemma 5.3).
- **`flmv_supercritical_converges_neg`**: For `B ≥ 2A + 1` (covering `b = 2a + 9`), the exact scaled recurrence `flmvIterNum A B t = (2A - B) · 2^t + (B - A)` turns strictly negative in at most `B` iterations.
- **`flmv_endpoint_B_eq_2A_all_neg` & `concrete_band_params_hit_endpoint`**: At the exact endpoint `B = 2A` (`A = a + 3 ≥ 3`), two halvings reach `e = A/4`; with `P₁ = L^{11A/12}` and `P₂ = L^{2A/3}`, all four `×12`-scaled checkpoint cost exponents are `(-A, -A, -A, -9A)` — strictly negative (`≤ -A/12`) for every `A ≥ 1`, simultaneously covering BOTH `b = 2a + 8` (`B = b - 2`) AND the materialized-input-census sharpened `b = 2a + 7` (`B = b - 1`).
- **`complementary_time_diag_contradiction` & `flmv_williams_time_space_band_lb`**: Constructive diagonalization excluding `NTIME[h] ⊆ coNTIME[o(h)]`, completing the worst-case exclusion of simultaneous `O(n L^a)` time and `O(n / L^{2a+7})` auxiliary bits on unrestricted word RAMs.
- **`cappedSolver_correct_and_bounded` & `time_space_band_both_signs`**: Actual-run sign-separated consequence — for ANY correct deterministic `O(n L^a)` SAT RAM, separately on satisfiable formulas AND separately on unsatisfiable formulas, workspace divided by `n / L^{2a+7}` is unbounded.

## 2. Honest Scope & Remaining Barrier

- **Unconditional results here:** The time-space band (`O(n L^a)` time vs `O(n / L^{2a+7})` bits, on BOTH SAT and UNSAT instances separately) is an **unconditional** lower bound on unrestricted word RAMs. The `L²`-sharper Alternation Dichotomy and Polynomial Dial are **unconditional** dichotomies (`¬SAT-fast ∨ ¬few-block-speedup`).
- **What remains open:** Neither result yet proves an unconditional superlinear time lower bound for `3-SAT` at full `O(n log n)` workspace (`b = -1`). For Route B, lifting the dichotomy to a `3-SAT` lower bound requires constructing a `k`-block `o(n² / L^{3k})` (or `o(n^{τ/c^k})`) alternating RAM speedup for `J` (or closing the gap between unbounded-alternation `A_RAM` in Batches 136–137 and constant-block `Σ_k`-RAM). For Route C, reaching `b = -1` requires bypassing the checkpoint-size bottleneck (where a full `O(n)`-word RAM configuration cannot be guessed in `o(n)` time).

## 3. Reproducing the Checks

```bash
lean lean/RouteBRefinedAlternationDichotomyAndTimeSpaceBand.lean
python3 audits/route_b_refined_dichotomy_time_space_band_audit.py
```
