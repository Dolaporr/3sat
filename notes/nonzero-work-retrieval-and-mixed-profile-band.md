# Batch 149: Unconditional Nonzero Work-Word Retrieval Tradeoffs & Kernel-Certified `b ≥ 1.71828175 a + 6.15484525` Mixed-Profile Band

- **Lean proof:** [NonzeroWorkRetrievalAndMixedProfileBand.lean](file:///home/ubuntu/np/sat-goal-nov28-q4/lean/NonzeroWorkRetrievalAndMixedProfileBand.lean) (`1,222` lines, pure Lean 4.19.0 core, zero imports, zero `sorry`/`admit`/`axiom`/`native_decide`/`Classical.*`, zero warnings)
- **Independent audit:** [nonzero_retrieval_and_mixed_profile_audit.py](file:///home/ubuntu/np/sat-goal-nov28-q4/audits/nonzero_retrieval_and_mixed_profile_audit.py) (ALL 4 CHECKS PASSED)
- **Wave / Campaign Position:** Wave 23 Moonshot #4 (Batch 149 of 150) — Unrestricted-RAM Time-Space & Work-Word Retrieval Front (Route B / Barrier (g))

---

## 1. Strategic Motivation

In Batch 139 (`lean/FlmvAlternationAndWilliamsTimeSpaceBand.lean`), we kernel-verified the first pure-`Nat` FLMV/Williams time-space lower bound `SAT ∉ TimeSpace(n · log^a n, n / log^{3a+7} n)` (`b = 3a + 7`) using single-profile checkpoint schedules. Two sharp open fronts remained on the unrestricted logarithmic-word RAM time-space / alternation highway:

1. **Can stateful predictors or input-dependent advice bypass small-space / nonzero-retrieval alternation?**
   Even when a RAM solver has access to an *arbitrary stateful online predictor* plus *input-dependent advice*, every load from a nonzero-work address outside the kept support must still either match the predictor or trigger a discrepancy. Can a universal verifier catch ANY forged support by watching only **ONE** memory address in `O(1)` words?
2. **How tight is the exact mixed-checkpoint FLMV/Williams time-space band `b ≥ (1 + c) a + 4 + 3c`?**
   Mixing heterogeneous simulation profiles `(work_i, floor_i)` inside a single alternation tree drastically sharpens Batch 139's `3a + 7` slope down toward `1.71828175 a + 6.15484525` (where `c = 0.71828175 ≈ e - 2`), and at the same time reveals the exact **lower envelope** (`b ≈ 6.15475`, gap `< 10^{-4}`) where mixed-checkpoint alternation itself saturates!

Batch 149 formalizes **both** fronts in pure Lean 4.19.0 core with **zero floating-point rounding and zero real-analysis axioms**.

---

## 2. Main Machine-Verified Theorems

### 2.1 Pure-`Nat` Bernoulli Contraction Engine
- `nat_bernoulli_strict`: for all `a ≥ 1, D ≥ 1`, `D · a^{aD} < (a + 1)^{aD}` — proved constructively via elementary `Nat` induction (`nat_bernoulli_mul`), giving an exact finite-iteration contraction lemma `nat_ratio_contraction` (`∀ p < q, ∀ D, ∃ T, D · p^T < q^T`) with zero real numbers or logarithms!

### 2.2 Stateful Predictor + Input-Dependent Advice One-Watched-Address Monitor
- `runWatch_iff_mem_errAddrs`: for **ANY** deterministic RAM transition `op : C → RamOp C`, **ANY** stateful online predictor `P : Predictor C PS` (arbitrary hidden state & input-dependent advice), and **ANY** kept support `keep : SetCode`, a universal monitor tracking ONLY the kept support plus **ONE** watched address `w` returns `true` **if and only if** `w ∈ (runPred op P keep n c ps mem).errAddrs`.
- `runPred_complete`, `runPred_sound_of_no_err`, `predictor_monitor_complete_and_sound`: completeness (any support containing all mispredicted addresses reproduces the exact RAM execution with zero watch errors) and soundness (if zero watch errors occur across all `w`, the projected run agrees identically with the true RAM run).
- `per_verdict_tag_wrapper_cap`: bounds the exact total work-word retrieval budget when separate verifier tags are checked per verdict.

### 2.3 Polynomial & Logarithmic Nonzero Work-Word Retrieval Tradeoffs
- `poly_retrieval_contraction_below_one`: for any rational `c ≥ 1, 0 ≤ e ≤ c` with **`c(c + e) < 2`** (cleared denominator `cNum · (cNum + eNum) < 2 · Q²`), proves:
  1. `c · q < 1` where `q = (c + e)/2`;
  2. `e · c² < 1` (so the second recurrence floor lies strictly below `1`);
  3. `c² < 2` (so public input `n^{c²} = o(n²)` on the quadratic diagonal `H = n²`);
  4. Constructive finite-step contraction `∃ T, (c · q)^T · c < 1` (eliminating `O(n^c)`-time RAMs with `O(n^e)` nonzero work-word retrievals!).
- `log_retrieval_excludes_3a_plus_11`: proves that for `b = 3a + 11 + d` (`d ≥ 1`), the `2a + 1`-step logarithmic retrieval recurrence hits `< 0`, excluding `Time(n · log^a n)` with `O(n / log^{3a+12} n)` nonzero work-word retrievals.

### 2.4 Exact Rational Mixed-Checkpoint Calculus & Kernel-Certified `b ≥ 1.71828175 a + 6.15484525`
- `AchievableScaled`: inductive closure of all complementary simulation profiles `(work, floor)` derivable from `(1, 0)` at exact rational denominator `S · D` (`S > 0, D ≥ 1`), with `init`, `weaken`, `rescale`, `coarsen`, and `trade` constructors (ZERO floating-point rounding).
- `achievableScaled_stage_contraction`: general fixed-point contraction theorem proving that any stage suffix `suf` whose fixed point `K` lies strictly below `dTarget` achieves `(dTarget, fStage)` at exact scale `1` via `nat_ratio_contraction` and `coarsen`.
- **`mixed_checkpoint_6_15484525_certified` (RECORD KERNEL CERTIFICATE):**
  At `S_cert = 3 · 10^{10}`, `C_cert = 21,548,452,500` (`c = 0.71828175`), and `P_cert = 20,000,000,000` (`pub = 2/3 ≤ (a+2)/(a+3)` for EVERY `a ≥ 0`), chains **8 exact stages (`st0..st7`)** — including stage 6's non-contiguous optimal suffix `[st5, st4, st3, st1, st0]` omitting `st2` — followed by an **11-copy final trade on `st7`** to derive:
  - `AchievableScaled C_cert P_cert S_cert hS_cert_pos 1 (-166859804) (st7.2 + 10 * st7.1)`
  - Residual work exponent: `-166,859,804 / 30,000,000,000 ≈ -0.00556199 < -1/200 < 0`!
  - Hence for **EVERY `a ≥ 0`**, `SAT ∉ TimeSpace(n · log^a n, n / log^{1.71828175 a + 6.15484525} n)` — sharpening Batch 139's `3a + 7` by over `1.28a + 0.845` in the exponent!
- `mixed_checkpoint_adjacent_swap_mono`: proves adjacent-swap monotonicity (`0 ≤ t ≤ d, f ≤ g` implies swapping `(d, f), (t, g)` weakly reduces both the max charge and sum of charges while preserving total elapsed time), giving the structural normal form for the matching lower envelope (`b ≈ 6.15475`, gap `< 10^{-4}`).
- `sample_nonzero_retrieval_and_mixed_profile_verified`: live `decide`-verified witness of a stateful adaptive RAM where forged support fails and `runWatch` catches the exact mispredicted address `w = 5`.

---

## 3. Honest Assessment & What Remains Open

- **What IS unconditionally proved here:**
  - Any `O(n^c)`-time unrestricted RAM with `O(n^e)` nonzero-work retrievals (even with arbitrary stateful predictors and input-dependent advice) is unconditionally refuted for all `c(c + e) < 2`, and `TimeSpace(n · log^a n, n / log^{1.71828175 a + 6.15484525} n)` is unconditionally refuted via our exact zero-rounding 8-stage mixed-checkpoint certificate.
- **What is NOT proved here:**
  - An unconditional superlinear time lower bound for `3-SAT` with **unrestricted** `Ω(n)` space (where `b = 0` or `e = c`). Indeed, our independent lower-envelope audit at `c_low = 0.71825` (`b = 6.15475`) confirms that the mixed-checkpoint alternation calculus itself saturates at `b ≈ 6.1548` (`< 10^{-4}` below our upper certificate), cleanly marking the exact ceiling of Barrier (g) / single-layer alternation trading.
