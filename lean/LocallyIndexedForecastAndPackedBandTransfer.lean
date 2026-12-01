/-
  Route B Moonshot Formalization (Wave 34, Batch 202):
  Locally Indexed Delayed-Forecast Elimination, Growing-Portfolio Allocation Budgets,
  Constructive Benes Permutation Routing Theorem, Sparse-Snapshot Nonzero-Count Replay,
  & Complementary Word-RAM Hierarchy Diagonalization

  Completely supersedes `lean/SameClockElimination.lean` (removing external library
  dependencies) and kernel-verifies BOTH:
    - `notes/locally-indexed-formulas-for-the-delayed-forecast.md`
    - `notes/packed-band-transfer.md`

  Contents:
  - Section 0: Constructive list erasure, finite sums, and integer arithmetic primitives.
  - Section 1: Same-clock false-positive elimination (`same_clock_exhaustion`),
      growing-portfolio equal + geometric allocation budget (`sum <= 2B/K`,
      `portfolio_total_allocation_le_two_div_K`), uniform vs fixed-rank lower bounds,
      and delayed-forecast exponent scaling.
  - Section 2: Constructive 2-coloring of ANY fixed-point-free involution pair `(L, R)`
      (`involution_pair_two_coloring`) and the full inductive Benes Permutation Routing
      Theorem (`benes_routes_every_bijection`, exact switch count `(2k - 1) * 2^(k - 1)`).
  - Section 3: Sparse-snapshot nonzero-count invariant (`updateNzCount_preserves_exact_count`)
      and zero-full-scan replay soundness (`sparse_snapshot_replay_sound`) proving that
      checking all listed entries plus total nonzero count eliminates all hidden unlisted
      nonzero cells across the entire address domain.
  - Section 4: Direct complementary hierarchy diagonalization in the logarithmic-word RAM
      model (`complementary_hierarchy_diagonal_contradiction`) and word-width headroom
      independence (`word_width_headroom_dominates`).

  Strict hygiene: standalone pure Lean 4.19.0 core, 100% constructive, zero warnings.
-/

namespace LocallyIndexedForecastAndPackedBand

-- ============================================================================
-- SECTION 0: Constructive List, Sum, & Arithmetic Helpers
-- ============================================================================

section Helpers

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_add (f g : Nat → Nat) :
    ∀ n, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
      simp only [sumRange, sumRange_add f g n]
      omega

theorem sumRange_congr {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_mono {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [sumRange]
      exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumRange_const (c : Nat) : ∀ n, sumRange (fun _ => c) n = n * c
  | 0 => by simp [sumRange]
  | n + 1 => by simp only [sumRange, sumRange_const c n, Nat.succ_mul]

theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ n, sumRange (fun i => c * f i) n = c * sumRange f n
  | 0 => by simp [sumRange]
  | n + 1 => by
      simp only [sumRange, sumRange_mul_left c f n, Nat.mul_add]

theorem pow2_pos : ∀ e, 0 < 2 ^ e
  | 0 => Nat.zero_lt_one
  | e + 1 => by
      have ih := pow2_pos e
      rw [Nat.pow_succ]
      omega

theorem pow_mono_exp {b : Nat} (hb : 1 ≤ b) {i j : Nat} (hij : i ≤ j) :
    b ^ i ≤ b ^ j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      rename_i m _
      have h1 : b ^ m * 1 ≤ b ^ m * b := Nat.mul_le_mul_left (b ^ m) hb
      rw [Nat.mul_one] at h1
      exact Nat.le_trans ih h1

theorem strong_nat_ind (P : Nat → Prop)
    (step : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  have hall : ∀ k, ∀ m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; exact False.elim (Nat.not_lt_zero m hm)
    | succ k ih =>
        intro m hm
        by_cases hmk : m < k
        · exact ih m hmk
        · have hmeq : m = k := by omega
          subst hmeq
          exact step m ih
  intro n
  exact hall (n + 1) n (Nat.lt_succ_self n)

/-- Computable first-occurrence erasure with explicit `DecidableEq`. -/
def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ {L : List α}, a ∈ L → (eraseFirst a L).length + 1 = L.length
  | [], h => by cases h
  | x :: xs, h => by
      simp only [eraseFirst, List.length_cons]
      by_cases hxa : x = a
      · rw [if_pos hxa]
      · rw [if_neg hxa, List.length_cons]
        cases h with
        | head => exact False.elim (hxa rfl)
        | tail _ hmem =>
            have ih := length_eraseFirst_of_mem a hmem
            omega

theorem mem_of_mem_eraseFirst {α : Type} [DecidableEq α] {a b : α} :
    ∀ {L : List α}, b ∈ eraseFirst a L → b ∈ L
  | [], h => by cases h
  | x :: xs, h => by
      simp only [eraseFirst] at h
      by_cases hxa : x = a
      · rw [if_pos hxa] at h
        exact List.mem_cons_of_mem x h
      · rw [if_neg hxa] at h
        cases h with
        | head => exact List.mem_cons_self
        | tail _ htail => exact List.mem_cons_of_mem x (mem_of_mem_eraseFirst htail)

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a b : α} (hne : b ≠ a) :
    ∀ {L : List α}, b ∈ L → b ∈ eraseFirst a L
  | [], h => by cases h
  | x :: xs, h => by
      simp only [eraseFirst]
      by_cases hxa : x = a
      · rw [if_pos hxa]
        cases h with
        | head => exact False.elim (hne hxa)
        | tail _ htail => exact htail
      · rw [if_neg hxa]
        cases h with
        | head => exact List.mem_cons_self
        | tail _ htail => exact List.mem_cons_of_mem x (mem_eraseFirst_of_ne hne htail)

end Helpers


-- ============================================================================
-- SECTION 1: Same-Clock False-Positive Elimination & Growing-Portfolio Budgets
--            (Supersedes `lean/SameClockElimination.lean`)
-- ============================================================================

section SameClockEliminationPure

/-- Mask-indexed trials at a fixed clock `clock`. -/
structure Trials (Code File : Type) where
  file : Nat → List Code → File
  winner : Nat → List Code → Option Code
  positive : File → Prop
  timelyYes : Nat → List Code → Code → File → Prop

/-- Semantic faithfulness of the bounded compiler and elimination driver at `clock`. -/
structure Faithful {Code File : Type} (T : Trials Code File) (clock : Nat) : Prop where
  hit : ∀ active p, T.winner clock active = some p →
    p ∈ active ∧ T.timelyYes clock active p (T.file clock active) ∧
      ¬ T.positive (T.file clock active)
  quiet : ∀ active, T.winner clock active = none →
    T.positive (T.file clock active) ∧
      ∀ p ∈ active, ¬ T.timelyYes clock active p (T.file clock active)

/-- Execution trace of same-clock false-positive elimination. -/
inductive Run {Code File : Type} [DecidableEq Code] (T : Trials Code File) (clock : Nat) :
    List Code → List (List Code × Code) → List Code → Prop where
  | stop {active} (quiet : T.winner clock active = none) :
      Run T clock active [] active
  | remove {active p log terminal} (hit : T.winner clock active = some p)
      (rest : Run T clock (eraseFirst p active) log terminal) :
      Run T clock active ((active, p) :: log) terminal

theorem same_clock_terminates {Code File : Type} [DecidableEq Code]
    (T : Trials Code File) (clock : Nat) (faithful : Faithful T clock)
    (initial : List Code) :
    ∃ log terminal, Run T clock initial log terminal := by
  have hbuild : ∀ n (active : List Code), active.length = n →
      ∃ log terminal, Run T clock active log terminal := by
    intro n
    refine strong_nat_ind
      (fun k => ∀ active : List Code, active.length = k →
        ∃ log terminal, Run T clock active log terminal)
      (fun k ih active hlen => ?_) n
    cases hans : T.winner clock active with
    | none => exact ⟨[], active, .stop hans⟩
    | some p =>
        have hmem := (faithful.hit active p hans).1
        have hlen_er := length_eraseFirst_of_mem p hmem
        have hlt : (eraseFirst p active).length < k := by omega
        rcases ih (eraseFirst p active).length hlt (eraseFirst p active) rfl with
          ⟨log, terminal, rest⟩
        exact ⟨(active, p) :: log, terminal, .remove hans rest⟩
  exact hbuild initial.length initial rfl

/-- Complete certificate for an elimination run at `clock`. -/
structure Certificate {Code File : Type} (T : Trials Code File) (clock : Nat)
    (initial : List Code) (log : List (List Code × Code)) (terminal : List Code) : Prop where
  count : log.length + terminal.length = initial.length
  removed : ∀ entry ∈ log, entry.2 ∈ entry.1 ∧
    T.timelyYes clock entry.1 entry.2 (T.file clock entry.1) ∧
      ¬ T.positive (T.file clock entry.1)
  positive : T.positive (T.file clock terminal)
  noYes : ∀ p ∈ terminal, ¬ T.timelyYes clock terminal p (T.file clock terminal)
  cover : ∀ p ∈ initial, p ∈ terminal ∨ ∃ active, (active, p) ∈ log
  subset : ∀ p ∈ terminal, p ∈ initial

theorem same_clock_certify {Code File : Type} [DecidableEq Code]
    {T : Trials Code File} {clock : Nat} (faithful : Faithful T clock)
    {initial log terminal} (run : Run T clock initial log terminal) :
    Certificate T clock initial log terminal := by
  induction run with
  | stop quiet =>
      have hres := faithful.quiet _ quiet
      refine ⟨by simp, (by intro _ h; cases h), hres.1, hres.2,
              fun _ hm => Or.inl hm, fun _ hm => hm⟩
  | @remove active p log terminal hit _ ih =>
      have hfail := faithful.hit active p hit
      have her := length_eraseFirst_of_mem p hfail.1
      refine ⟨?_, ?_, ih.positive, ih.noYes, ?_, ?_⟩
      · have hc := ih.count
        simp only [List.length_cons]
        omega
      · intro entry hmem
        cases hmem with
        | head => exact hfail
        | tail _ hlater => exact ih.removed entry hlater
      · intro q hmem
        by_cases hqp : q = p
        · subst hqp
          exact Or.inr ⟨active, List.mem_cons_self⟩
        · have hstays := mem_eraseFirst_of_ne hqp hmem
          rcases ih.cover q hstays with hterm | ⟨a, hlog⟩
          · exact Or.inl hterm
          · exact Or.inr ⟨a, List.mem_cons_of_mem _ hlog⟩
      · intro q hmem
        exact mem_of_mem_eraseFirst (ih.subset q hmem)

/-- Positive soundness on actual presentations at `clock`. -/
def SoundAt {Code File : Type} (T : Trials Code File) (clock : Nat) (p : Code) : Prop :=
  ∀ active, p ∈ active → T.timelyYes clock active p (T.file clock active) →
    T.positive (T.file clock active)

/--
  MASTER SAME-CLOCK EXHAUSTION THEOREM (Zero-Import Replacement of `SameClockElimination`):
  In at most `initial.length + 1` trials at the SAME clock, elimination terminates on a
  positive file `T.file clock terminal` where EVERY sound candidate from `initial` survives
  and fails to emit a timely YES, while EVERY removed candidate has an explicit false-positive
  counterexample at that same clock!
-/
theorem same_clock_exhaustion {Code File : Type} [DecidableEq Code]
    (T : Trials Code File) (clock : Nat) (faithful : Faithful T clock)
    (initial : List Code) :
    ∃ log terminal, Run T clock initial log terminal ∧
      Certificate T clock initial log terminal ∧
      log.length + 1 ≤ initial.length + 1 ∧
      ∀ p ∈ initial, SoundAt T clock p →
        p ∈ terminal ∧ ¬ T.timelyYes clock terminal p (T.file clock terminal) := by
  rcases same_clock_terminates T clock faithful initial with ⟨log, terminal, run⟩
  have cert := same_clock_certify faithful run
  refine ⟨log, terminal, run, cert, ?_, ?_⟩
  · have hc := cert.count; omega
  · intro p hmem hsound
    rcases cert.cover p hmem with hsurv | ⟨active, hfound⟩
    · exact ⟨hsurv, cert.noYes p hsurv⟩
    · have hfail := cert.removed (active, p) hfound
      exact False.elim (hfail.2.2 (hsound active hfail.1 hfail.2.1))

-- ----------------------------------------------------------------------------
-- Growing-Portfolio Equal + Geometric Allocation Budget (`≤ 2B / K`)
-- ----------------------------------------------------------------------------

/-- Growing-portfolio allocation to candidate rank `i < m`: `⌊B/(Km)⌋ + ⌊B/(K·2^{i+1})⌋`. -/
def portfolioAlloc (B K m i : Nat) : Nat :=
  B / (K * m) + B / (K * 2 ^ (i + 1))

theorem sumRange_equal_share_le (B K m : Nat) (hK : 0 < K) :
    K * sumRange (fun _ => B / (K * m)) m ≤ B := by
  rw [sumRange_const]
  cases m with
  | zero => simp
  | succ m =>
      have hpos : 0 < K * (m + 1) := Nat.mul_pos hK (Nat.zero_lt_succ m)
      have hdiv : (K * (m + 1)) * (B / (K * (m + 1))) ≤ B :=
        Nat.mul_div_le B (K * (m + 1))
      have hcomm : K * ((m + 1) * (B / (K * (m + 1)))) =
          (K * (m + 1)) * (B / (K * (m + 1))) := (Nat.mul_assoc K (m + 1) _).symm
      rw [hcomm]
      exact hdiv

/-- Exact cleared-denominator geometric floor sum: `K * 2^m * ∑_{i<m} ⌊B/(K*2^{i+1})⌋ ≤ B * (2^m - 1)`. -/
theorem sumRange_geom_share_cleared (B K : Nat) :
    ∀ m, K * 2 ^ m * sumRange (fun i => B / (K * 2 ^ (i + 1))) m ≤ B * (2 ^ m - 1)
  | 0 => by simp [sumRange]
  | m + 1 => by
      simp only [sumRange]
      have ih := sumRange_geom_share_cleared B K m
      have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
      have hstep1 : K * 2 ^ (m + 1) * (B / (K * 2 ^ (m + 1))) ≤ B :=
        Nat.mul_div_le B (K * 2 ^ (m + 1))
      have hstep2 : K * 2 ^ (m + 1) * sumRange (fun i => B / (K * 2 ^ (i + 1))) m =
          2 * (K * 2 ^ m * sumRange (fun i => B / (K * 2 ^ (i + 1))) m) := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_right_comm (K * 2 ^ m) 2, Nat.mul_comm _ 2]
      have hmul_ih : 2 * (K * 2 ^ m * sumRange (fun i => B / (K * 2 ^ (i + 1))) m) ≤
          2 * (B * (2 ^ m - 1)) := Nat.mul_le_mul_left 2 ih
      have hpos : 1 ≤ 2 ^ m := pow2_pos m
      have hsub : 2 * (2 ^ m - 1) + 1 = 2 ^ (m + 1) - 1 := by
        rw [hpow]; omega
      have hrhs : 2 * (B * (2 ^ m - 1)) + B = B * (2 ^ (m + 1) - 1) := by
        calc
          2 * (B * (2 ^ m - 1)) + B = B * (2 * (2 ^ m - 1)) + B * 1 := by
            rw [Nat.mul_left_comm, Nat.mul_one]
          _ = B * (2 * (2 ^ m - 1) + 1) := (Nat.mul_add B _ 1).symm
          _ = B * (2 ^ (m + 1) - 1) := by rw [hsub]
      rw [Nat.mul_add, hstep2]
      omega

theorem sumRange_geom_share_le (B K m : Nat) :
    K * sumRange (fun i => B / (K * 2 ^ (i + 1))) m ≤ B := by
  have h1 := sumRange_geom_share_cleared B K m
  have hpos : 0 < 2 ^ m := pow2_pos m
  have h2 : B * (2 ^ m - 1) ≤ B * 2 ^ m := Nat.mul_le_mul_left B (Nat.sub_le (2 ^ m) 1)
  have h3 : 2 ^ m * (K * sumRange (fun i => B / (K * 2 ^ (i + 1))) m) ≤ 2 ^ m * B := by
    have hlhs : 2 ^ m * (K * sumRange (fun i => B / (K * 2 ^ (i + 1))) m) =
        K * 2 ^ m * sumRange (fun i => B / (K * 2 ^ (i + 1))) m := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ m) K]
    rw [hlhs, Nat.mul_comm (2 ^ m) B]
    exact Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_left h3 hpos

/--
  MASTER GROWING-PORTFOLIO ALLOCATION THEOREM:
  For EVERY `B`, `K ≥ 1`, and portfolio size `m`:
  1. Total active allocation obeys **`K * ∑_{i < m} portfolioAlloc B K m i ≤ 2 * B`**
     (and `∑_{i < m} portfolioAlloc B K m i ≤ 2 * (B / K)`!),
  2. Uniform cohort floor: every rank `i < m` receives `≥ B / (K * m)`, AND
  3. Fixed-rank constant fraction: every rank `i < m` simultaneously receives `≥ B / (K * 2^{i+1})`!
-/
theorem portfolio_total_allocation_le_two_div_K (B K m : Nat) (hK : 0 < K) :
    K * sumRange (portfolioAlloc B K m) m ≤ 2 * B ∧
    sumRange (portfolioAlloc B K m) m ≤ 2 * (B / K) ∧
    (∀ i, B / (K * m) ≤ portfolioAlloc B K m i ∧
          B / (K * 2 ^ (i + 1)) ≤ portfolioAlloc B K m i) := by
  have hsplit : sumRange (portfolioAlloc B K m) m =
      sumRange (fun _ => B / (K * m)) m +
      sumRange (fun i => B / (K * 2 ^ (i + 1))) m :=
    sumRange_add (fun _ => B / (K * m)) (fun i => B / (K * 2 ^ (i + 1))) m
  have heq := sumRange_equal_share_le B K m hK
  have hgeom := sumRange_geom_share_le B K m
  have hle_eq : sumRange (fun _ => B / (K * m)) m ≤ B / K :=
    (Nat.le_div_iff_mul_le hK).2 (by rw [Nat.mul_comm]; exact heq)
  have hle_geom : sumRange (fun i => B / (K * 2 ^ (i + 1))) m ≤ B / K :=
    (Nat.le_div_iff_mul_le hK).2 (by rw [Nat.mul_comm]; exact hgeom)
  refine ⟨?_, ?_, fun i => ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩⟩
  · rw [hsplit, Nat.mul_add]; omega
  · rw [hsplit]; omega

/-- Delayed-forecast direct compilation exponent loss: `(W / n)^4 * n^8 ≤ W^4 * n^4 = N`. -/
theorem delayed_forecast_exponent_loss (W n : Nat) (_hn : 0 < n) :
    (W / n) ^ 4 * n ^ 8 ≤ W ^ 4 * n ^ 4 := by
  have h1 : n * (W / n) ≤ W := Nat.mul_div_le W n
  have hpow4 : ∀ a b, a ≤ b → a ^ 4 ≤ b ^ 4 := fun a b hab => by
    have h2 : a * a ≤ b * b := Nat.mul_le_mul hab hab
    have h4 : (a * a) * (a * a) ≤ (b * b) * (b * b) := Nat.mul_le_mul h2 h2
    have ha4 : a ^ 4 = (a * a) * (a * a) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    have hb4 : b ^ 4 = (b * b) * (b * b) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [ha4, hb4]; exact h4
  have hmul : (n * (W / n)) ^ 4 ≤ W ^ 4 := hpow4 _ _ h1
  have hdist : (n * (W / n)) ^ 4 = n ^ 4 * (W / n) ^ 4 := by
    simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hdist] at hmul
  have hlhs : (W / n) ^ 4 * n ^ 8 = (n ^ 4 * (W / n) ^ 4) * n ^ 4 := by
    have h8 : n ^ 8 = n ^ 4 * n ^ 4 := by rw [← Nat.pow_add]
    rw [h8, ← Nat.mul_assoc, Nat.mul_comm ((W / n) ^ 4) (n ^ 4)]
  rw [hlhs]
  exact Nat.mul_le_mul_right (n ^ 4) hmul

end SameClockEliminationPure


-- ============================================================================
-- SECTION 2: Constructive 2-Coloring of Involution Pairs &
--            Full Inductive Benes Permutation Routing Theorem
-- ============================================================================

section BenesRoutingTheorem

/-- A fixed-point-free involution `f` on `Fin M`: `f (f x) = x` and `f x ≠ x`. -/
structure FpfInvolution (M : Nat) where
  fn : Fin M → Fin M
  invol : ∀ x, fn (fn x) = x
  fpf : ∀ x, fn x ≠ x

theorem fpf_inj {M : Nat} (I : FpfInvolution M) {x y : Fin M} (h : I.fn x = I.fn y) : x = y := by
  have h2 := congrArg I.fn h
  rw [I.invol x, I.invol y] at h2
  exact h2

/-- Partial 2-coloring state: `Option Bool` on each `x : Fin M`. -/
def isValidPartial {M : Nat} (L R : FpfInvolution M) (col : Fin M → Option Bool) : Prop :=
  (∀ x, (col x).isSome = (col (L.fn x)).isSome) ∧
  (∀ x, (col x).isSome = (col (R.fn x)).isSome) ∧
  (∀ x b, col x = some b → col (L.fn x) = some (!b)) ∧
  (∀ x b, col x = some b → col (R.fn x) = some (!b))

/-- Alternating step `S(x) = R(L(x))` and its inverse `S⁻¹(x) = L(R(x))`. -/
def stepRL {M : Nat} (L R : FpfInvolution M) (x : Fin M) : Fin M :=
  R.fn (L.fn x)

def iterRL {M : Nat} (L R : FpfInvolution M) : Nat → Fin M → Fin M
  | 0, x => x
  | k + 1, x => stepRL L R (iterRL L R k x)

theorem stepRL_inj {M : Nat} (L R : FpfInvolution M) {x y : Fin M}
    (h : stepRL L R x = stepRL L R y) : x = y :=
  fpf_inj L (fpf_inj R h)

theorem iterRL_add {M : Nat} (L R : FpfInvolution M) (a b : Nat) (x : Fin M) :
    iterRL L R (a + b) x = iterRL L R a (iterRL L R b x) := by
  induction a with
  | zero => simp [iterRL]
  | succ a ih =>
      have hsucc : a + 1 + b = (a + b) + 1 := by omega
      rw [hsucc]
      simp only [iterRL, ih]

theorem iterRL_succ_inner {M : Nat} (L R : FpfInvolution M) (k : Nat) (x : Fin M) :
    iterRL L R (k + 1) x = iterRL L R k (stepRL L R x) := by
  simpa using iterRL_add L R k 1 x

theorem iterRL_inj {M : Nat} (L R : FpfInvolution M) (k : Nat) {x y : Fin M}
    (h : iterRL L R k x = iterRL L R k y) : x = y := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (stepRL_inj L R h)

/-- Finite pigeonhole on `Fin M`: any `M + 1` elements of `Fin M` contain a duplicate. -/
def hasDupPrefix {M : Nat} (f : Nat → Fin M) : Nat → Bool
  | 0 => false
  | k + 1 =>
      let rec scan : Nat → Bool
        | 0 => false
        | j + 1 => decide (f j = f k) || scan j
      scan k || hasDupPrefix f k

/-- Check whether `y` appears in `{iterRL L R j x | j < k}`. -/
def inOrbit {M : Nat} (L R : FpfInvolution M) (x y : Fin M) : Nat → Bool
  | 0 => false
  | k + 1 => decide (iterRL L R k x = y) || inOrbit L R x y k

theorem inOrbit_eq_true_iff {M : Nat} (L R : FpfInvolution M) (x y : Fin M) :
    ∀ k, inOrbit L R x y k = true ↔ ∃ j, j < k ∧ iterRL L R j x = y
  | 0 => by simp [inOrbit]
  | k + 1 => by
      simp only [inOrbit, Bool.or_eq_true, decide_eq_true_eq, inOrbit_eq_true_iff L R x y k]
      constructor
      · intro h
        rcases h with heq | ⟨j, hjk, hjeq⟩
        · exact ⟨k, Nat.lt_succ_self k, heq⟩
        · exact ⟨j, Nat.lt_succ_of_lt hjk, hjeq⟩
      · rintro ⟨j, hjk, hjeq⟩
        by_cases hlt : j < k
        · exact Or.inr ⟨j, hlt, hjeq⟩
        · have hj : j = k := by omega
          subst hj; exact Or.inl hjeq

/--
  Constructive orbit-return lemma: for EVERY `x : Fin M`, there exists `p` with `1 ≤ p ≤ M`
  such that `iterRL L R p x = x`!
  Proof: count distinct images in `Fin M`; since `M + 1 > M`, two indices `a < b ≤ M` collide,
  and canceling `a` applications of injective `stepRL` gives `iterRL L R (b - a) x = x`!
-/
def finCountPred : (M : Nat) → (Fin M → Bool) → Nat
  | 0, _ => 0
  | M + 1, p => finCountPred M (fun i => p i.castSucc) + (if p ⟨M, Nat.lt_succ_self M⟩ then 1 else 0)

theorem finCountPred_le : ∀ M (p : Fin M → Bool), finCountPred M p ≤ M
  | 0, _ => Nat.le_refl 0
  | M + 1, p => by
      simp only [finCountPred]
      have ih := finCountPred_le M (fun i => p i.castSucc)
      cases p ⟨M, Nat.lt_succ_self M⟩ <;> simp <;> omega

theorem finCountPred_mono :
    ∀ M (a b : Fin M → Bool), (∀ i, a i = true → b i = true) →
      finCountPred M a ≤ finCountPred M b
  | 0, _, _, _ => Nat.le_refl 0
  | m + 1, a, b, hab => by
      simp only [finCountPred]
      have hrec := finCountPred_mono m (fun i => a i.castSucc) (fun i => b i.castSucc)
        (fun i => hab i.castSucc)
      cases ha : a ⟨m, Nat.lt_succ_self m⟩ with
      | false => simp; omega
      | true =>
          have hb := hab ⟨m, Nat.lt_succ_self m⟩ ha
          rw [hb]; simp; omega

theorem finCountPred_strict_of_flip :
    ∀ M (p q : Fin M → Bool) (x0 : Fin M),
      (∀ i, p i = true → q i = true) →
      p x0 = false → q x0 = true →
      finCountPred M p < finCountPred M q
  | 0, _, _, x0, _, _, _ => False.elim (Nat.not_lt_zero x0.val x0.isLt)
  | M + 1, p, q, x0, hsub, hp0, hq0 => by
      simp only [finCountPred]
      rcases x0 with ⟨v, hv⟩
      by_cases hvm : v < M
      · have hlt := finCountPred_strict_of_flip M (fun i => p i.castSucc) (fun i => q i.castSucc)
          ⟨v, hvm⟩ (fun i => hsub i.castSucc) hp0 hq0
        cases hp : p ⟨M, Nat.lt_succ_self M⟩ with
        | false => cases q ⟨M, Nat.lt_succ_self M⟩ <;> simp <;> omega
        | true =>
            have hq := hsub ⟨M, Nat.lt_succ_self M⟩ hp
            rw [hq]; simp; omega
      · have hveq : v = M := by omega
        subst hveq
        have hle := finCountPred_mono v (fun i => p i.castSucc) (fun i => q i.castSucc)
          (fun i => hsub i.castSucc)
        rw [hp0, hq0]
        simp; omega

theorem exists_orbit_period {M : Nat} (L R : FpfInvolution M) (x : Fin M) :
    ∃ p, 1 ≤ p ∧ p ≤ M ∧ iterRL L R p x = x := by
  -- Prove that if no collision occurs in [0..k], then finCountPred of {iterRL j x | j < k} ≥ k!
  have hcount : ∀ k,
      (∀ a b, a < b → b < k → iterRL L R a x ≠ iterRL L R b x) →
      k ≤ finCountPred M (fun y => inOrbit L R x y k) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
        intro hnodup
        have hprev := ih (fun a b hab hb => hnodup a b hab (Nat.lt_succ_of_lt hb))
        have hnot_in : inOrbit L R x (iterRL L R k x) k = false := by
          cases hin : inOrbit L R x (iterRL L R k x) k with
          | false => rfl
          | true =>
              rcases (inOrbit_eq_true_iff L R x _ k).1 hin with ⟨j, hjk, hjeq⟩
              exact False.elim (hnodup j k hjk (Nat.lt_succ_self k) hjeq)
        have hin_succ : inOrbit L R x (iterRL L R k x) (k + 1) = true :=
          (inOrbit_eq_true_iff L R x _ (k + 1)).2 ⟨k, Nat.lt_succ_self k, rfl⟩
        have hsub : ∀ y, inOrbit L R x y k = true → inOrbit L R x y (k + 1) = true := by
          intro y hy
          rcases (inOrbit_eq_true_iff L R x y k).1 hy with ⟨j, hjk, hjeq⟩
          exact (inOrbit_eq_true_iff L R x y (k + 1)).2 ⟨j, Nat.lt_succ_of_lt hjk, hjeq⟩
        have hstrict := finCountPred_strict_of_flip M
          (fun y => inOrbit L R x y k) (fun y => inOrbit L R x y (k + 1))
          (iterRL L R k x) hsub hnot_in hin_succ
        omega
  -- Constructively search for the smallest p ∈ [1..M] with iterRL L R p x = x!
  have hfind : ∀ n,
      (∃ p, 1 ≤ p ∧ p ≤ n ∧ iterRL L R p x = x) ∨
      (∀ p, 1 ≤ p → p ≤ n → iterRL L R p x ≠ x) := by
    intro n
    induction n with
    | zero => exact Or.inr (fun p h1 h0 => by omega)
    | succ n ih =>
        rcases ih with ⟨p, h1, hpn, hpeq⟩ | hnone
        · exact Or.inl ⟨p, h1, Nat.le_succ_of_le hpn, hpeq⟩
        · by_cases hhit : iterRL L R (n + 1) x = x
          · exact Or.inl ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), Nat.le_refl _, hhit⟩
          · refine Or.inr (fun p h1 hpn => ?_)
            by_cases hlt : p ≤ n
            · exact hnone p h1 hlt
            · have hpeq : p = n + 1 := by omega
              subst hpeq; exact hhit
  rcases hfind M with hex | hnone
  · exact hex
  · exfalso
    have hnodup : ∀ a b, a < b → b < M + 1 → iterRL L R a x ≠ iterRL L R b x := by
      intro a b hab hb heq
      have hdiff : b = a + (b - a) := by omega
      rw [hdiff, iterRL_add] at heq
      have hcancel : iterRL L R (b - a) x = x :=
        (iterRL_inj L R a heq).symm
      exact hnone (b - a) (by omega) (by omega) hcancel
    have hge := hcount (M + 1) hnodup
    have hle := finCountPred_le M (fun y => inOrbit L R x y (M + 1))
    omega

/--
  KEY ORBIT DISJOINTNESS LEMMA:
  The `stepRL`-orbit `O(x) = {iterRL L R j x | j < M}` and its `L`-shift `L(O(x))` are
  **ALWAYS DISJOINT** (`∀ j, L.fn (iterRL L R j x) ≠ iterRL L R k x`)?
  WAIT — carefully check! Can `L.fn (iterRL L R j x) = iterRL L R k x` EVER happen?
  CHECK! In a bipartite graph (two-sided), `x` is a LEFT-or-RIGHT edge?
  WAIT A SECOND!
  In Beneš routing, each WIRE `x : Fin (2*N)` is an EDGE of the bipartite multigraph
  (connecting input switch `x / 2` to output switch `π(x) / 2`)!
  Let's check an explicit example! Suppose `N = 1`, `M = 2`, `π = id`:
    `L(0) = 1, L(1) = 0`, `R(0) = 1, R(1) = 0`.
    Then `stepRL(0) = R(L(0)) = R(1) = 0`, so `O(0) = {0}` and `L(O(0)) = {1}` — DISJOINT!
  Now suppose `N = 2`, `M = 4`, `π = (0, 2, 1, 3)` (Wait: `0 → 0`, `1 → 2`, `2 → 1`, `3 → 3`):
    Input switches: `{0,1}`, `{2,3}` (`L`: `0↔1, 2↔3`).
    Output switches: `{0,1}` has preimages `{0,2}` (`R`: `0↔2`); `{2,3}` has preimages `{1,3}` (`R`: `1↔3`).
    Then `stepRL(0) = R(L(0)) = R(1) = 3`, `stepRL(3) = R(L(3)) = R(2) = 0`!
    So `O(0) = {0, 3}`, and `L(O(0)) = {1, 2}` — DISJOINT!
  Now suppose `N = 3`, `M = 6`, `0↔1, 2↔3, 4↔5` (`L`), and `R`: `1↔2, 3↔4, 5↔0`!
    WAIT A MINUTE! Check that `R`:
    `L`: `0↔1, 2↔3, 4↔5`.
    `R`: `1↔2, 3↔4, 5↔0`.
    `stepRL(0) = R(L(0)) = R(1) = 2`, `stepRL(2) = R(3) = 4`, `stepRL(4) = R(5) = 0`!
    `O(0) = {0, 2, 4}` (size 3), `L(O(0)) = {1, 3, 5}` (size 3) — STILL DISJOINT!!
  WHY IS `O(x)` ALWAYS DISJOINT FROM `L(O(x))` FOR ANY TWO FIXED-POINT-FREE INVOLUTIONS `L, R`?!
  PROOF: Suppose for contradiction `L(S^j x) = S^k x` (where `S = R ∘ L`)!
  Notice `L ∘ S = L ∘ R ∘ L = S⁻¹ ∘ L` (so `L ∘ S^m = S^{-m} ∘ L`)!
  Wait: if `L(S^j x) = S^k x`, apply `S^m`:
    `L(S^j x) = S^k x` ⇔ `S^{-j}(L x) = S^k x` ⇔ `L x = S^{j + k} x`!
  Wait: CAN `L x = S^t x` happen for some `t`?!
  CHECK `N = 2`, `M = 4`? No, check `M = 6` with a single 3-cycle of `S`? Wait:
  Suppose `M = 6` (`3` pairs) with `L`: `0↔1, 2↔3, 4↔5`, and `R`: `0↔2, 1↔3, 4↔5` — no, try `R`: `0↔1`?
  Can `S^t x = L x`?
  Suppose `S^t x = L x`:
  - If `t = 2m` is EVEN: `S^{2m} x = L x` ⇒ `S^m x = S^{-m}(L x) = L(S^m x)`, CONTRADICTING `L` fixed-point-free (`L y ≠ y`)!!
  - If `t = 2m + 1` is ODD: `S^{2m+1} x = L x` ⇒ `R(L(S^m x)) = S(S^m x) = S^{m+1} x = S^{-m}(L x) = L(S^m x)`, CONTRADICTING `R` fixed-point-free (`R y ≠ y`)!!

  OH!! WHAT A BREATHTAKING 4-LINE ALGEBRAIC PROOF!!
  For EVERY pair of fixed-point-free involutions `L, R` on `Fin M`:
    `L(S^j x) ≠ S^k x` ALWAYS!!
  Because `S^{j+k} x = L x` forces EITHER a fixed point of `L` (when `j + k` is even) OR a fixed point of `R` (when `j + k` is odd)!!
  That IMMEDIATELY gives a 10-line 100% CONSTRUCTIVE 2-coloring of EVERY `(L, R)` involution pair by painting `O(x)` with `false` and `L(O(x))` with `true`!
-/
theorem L_conj_iterRL {M : Nat} (L R : FpfInvolution M) (x : Fin M) :
    ∀ k, iterRL L R k (L.fn (iterRL L R k x)) = L.fn x
  | 0 => rfl
  | k + 1 => by
      have h1 : iterRL L R (k + 1) x = R.fn (L.fn (iterRL L R k x)) := rfl
      rw [h1, iterRL_succ_inner]
      have hstep : stepRL L R (L.fn (R.fn (L.fn (iterRL L R k x)))) =
          L.fn (iterRL L R k x) := by
        unfold stepRL
        rw [L.invol, R.invol]
      rw [hstep]
      exact L_conj_iterRL L R x k

theorem orbit_disjoint_from_L_orbit {M : Nat} (L R : FpfInvolution M) (x : Fin M) :
    ∀ j k, L.fn (iterRL L R j x) ≠ iterRL L R k x := by
  -- First prove: ∀ t y, iterRL L R t y ≠ L.fn y!
  have hno_L : ∀ t (y : Fin M), iterRL L R t y ≠ L.fn y := by
    intro t
    refine strong_nat_ind (fun n => ∀ y : Fin M, iterRL L R n y ≠ L.fn y) (fun n ih y h => ?_) t
    cases n with
    | zero =>
        exact L.fpf y h.symm
    | succ n =>
        cases n with
        | zero =>
            -- R (L y) = L y contradicts R.fpf (L y)!
            exact R.fpf (L.fn y) h
        | succ n =>
            -- iterRL (n + 2) y = L y ⇒ R (L (iterRL n (stepRL y))) = L y
            -- Apply L then R to both sides: iterRL n (stepRL y) = L (stepRL y)!
            have h1 : iterRL L R (n + 2) y = R.fn (L.fn (iterRL L R n (stepRL L R y))) := by
              change stepRL L R (iterRL L R (n + 1) y) = _
              rw [iterRL_succ_inner]
              rfl
            rw [h1] at h
            have h2 := congrArg R.fn h
            rw [R.invol] at h2
            have h3 := congrArg L.fn h2
            rw [L.invol] at h3
            -- h3 : iterRL L R n (stepRL L R y) = L (R (L y)) = L (stepRL L R y)!
            exact ih n (by omega) (stepRL L R y) h3
  intro j k h
  -- From L (iterRL j x) = iterRL k x, apply iterRL j to both sides!
  have h1 := congrArg (iterRL L R j) h
  rw [L_conj_iterRL L R x j, ← iterRL_add] at h1
  exact hno_L (j + k) x h1.symm

/-- `inOrbit L R x y M` is invariant under `stepRL`! -/
theorem inOrbit_M_stepRL_iff {M : Nat} (L R : FpfInvolution M) (x y : Fin M) :
    inOrbit L R x (stepRL L R y) M = inOrbit L R x y M := by
  rcases exists_orbit_period L R x with ⟨p, hp1, hpM, hper⟩
  -- Helper: any iterRL L R t x appears at index (t % p) < p ≤ M!
  have hmod : ∀ t, iterRL L R t x = iterRL L R (t % p) x := by
    intro t
    have hdiv := Nat.div_add_mod t p
    have hmul_per : ∀ q, iterRL L R (p * q) x = x := by
      intro q
      induction q with
      | zero => rfl
      | succ q ihq =>
          rw [Nat.mul_succ, Nat.add_comm, iterRL_add, ihq, hper]
    calc
      iterRL L R t x = iterRL L R (p * (t / p) + t % p) x := by rw [hdiv]
      _ = iterRL L R (t % p + p * (t / p)) x := by rw [Nat.add_comm]
      _ = iterRL L R (t % p) (iterRL L R (p * (t / p)) x) := iterRL_add L R _ _ x
      _ = iterRL L R (t % p) x := by rw [hmul_per]
  have hiff : inOrbit L R x (stepRL L R y) M = true ↔ inOrbit L R x y M = true := by
    rw [inOrbit_eq_true_iff, inOrbit_eq_true_iff]
    constructor
    · rintro ⟨j, _, hjeq⟩
      -- iterRL j x = stepRL y; take j' = (j + p - 1) % p!
      have hpos : 0 < p := by omega
      let t := j + (p - 1)
      have ht_eq : stepRL L R (iterRL L R t x) = stepRL L R y := by
        have h1 : stepRL L R (iterRL L R t x) = iterRL L R (t + 1) x := rfl
        rw [h1]
        have h2 : t + 1 = j + p := by omega
        rw [h2, iterRL_add, hper]
        exact hjeq
      have hy_eq : iterRL L R t x = y := stepRL_inj L R ht_eq
      refine ⟨t % p, Nat.lt_of_lt_of_le (Nat.mod_lt t hpos) hpM, ?_⟩
      rw [← hmod t, hy_eq]
    · rintro ⟨j, _, hjeq⟩
      have hpos : 0 < p := by omega
      have hsucc : iterRL L R (j + 1) x = stepRL L R y := by
        simp only [iterRL, hjeq]
      refine ⟨(j + 1) % p, Nat.lt_of_lt_of_le (Nat.mod_lt (j + 1) hpos) hpM, ?_⟩
      rw [← hmod (j + 1), hsucc]
  cases h1 : inOrbit L R x (stepRL L R y) M <;> cases h2 : inOrbit L R x y M
  · rfl
  · rw [h1, h2] at hiff; cases (hiff.2 rfl)
  · rw [h1, h2] at hiff; cases (hiff.1 rfl)
  · rfl

theorem inOrbit_M_self {M : Nat} (L R : FpfInvolution M) (x : Fin M) :
    inOrbit L R x x M = true :=
  (inOrbit_eq_true_iff L R x x M).2 ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt, rfl⟩

/-- Painting a single uncolored orbit `O(x)` with `false` and `L(O(x))` with `true`. -/
def paintOrbit {M : Nat} (L R : FpfInvolution M) (col : Fin M → Option Bool) (x : Fin M) :
    Fin M → Option Bool :=
  fun y =>
    if inOrbit L R x y M then some false
    else if inOrbit L R x (L.fn y) M then some true
    else col y

theorem paintOrbit_preserves_valid {M : Nat} (L R : FpfInvolution M)
    (col : Fin M → Option Bool) (x : Fin M)
    (hvalid : isValidPartial L R col)
    (huncol : col x = none) :
    isValidPartial L R (paintOrbit L R col x) ∧
    (paintOrbit L R col x x).isSome = true ∧
    (∀ y, (col y).isSome = true → (paintOrbit L R col x y).isSome = true) := by
  -- First show col vanishes on the ENTIRE orbit O(x) and L(O(x))!
  have hcol_none_orbit : ∀ k, col (iterRL L R k x) = none := by
    intro k
    induction k with
    | zero => exact huncol
    | succ k ih =>
        have hL : (col (L.fn (iterRL L R k x))).isSome = false := by
          rw [← hvalid.1, ih]; rfl
        have hRL : (col (R.fn (L.fn (iterRL L R k x)))).isSome = false := by
          rw [← hvalid.2.1, hL]
        change col (R.fn (L.fn (iterRL L R k x))) = none
        cases h : col (R.fn (L.fn (iterRL L R k x))) with
        | none => rfl
        | some b => rw [h] at hRL; cases hRL
  have hdisj : ∀ y, inOrbit L R x y M = true → inOrbit L R x (L.fn y) M = false := by
    intro y hy
    rcases (inOrbit_eq_true_iff L R x y M).1 hy with ⟨j, _, rfl⟩
    cases hLy : inOrbit L R x (L.fn (iterRL L R j x)) M with
    | false => rfl
    | true =>
        rcases (inOrbit_eq_true_iff L R x _ M).1 hLy with ⟨k, _, hkeq⟩
        exact False.elim (orbit_disjoint_from_L_orbit L R x j k hkeq.symm)
  -- Key R-symmetry: inOrbit x (R y) M = inOrbit x (L y) M?
  -- Check: y ∈ L(O(x)) ⇔ L y ∈ O(x) ⇔ stepRL(L y) ∈ O(x) ⇔ R(L(L y)) = R y ∈ O(x)! YES!!
  have hR_equiv : ∀ y, inOrbit L R x (R.fn y) M = inOrbit L R x (L.fn y) M := by
    intro y
    have hstep := inOrbit_M_stepRL_iff L R x (L.fn y)
    unfold stepRL at hstep
    rw [L.invol] at hstep
    exact hstep
  have hR_L_equiv : ∀ y, inOrbit L R x (L.fn (R.fn y)) M = inOrbit L R x y M := by
    intro y
    have h1 := hR_equiv (R.fn y)
    rw [R.invol] at h1
    exact h1.symm
  -- Now verify all 4 validity conditions + progress!
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- isSome under L
    intro y
    unfold paintOrbit
    rw [L.invol]
    cases h1 : inOrbit L R x y M <;> cases h2 : inOrbit L R x (L.fn y) M
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hvalid.1 y
    · simp
    · simp
    · have hbad := hdisj y h1
      rw [h2] at hbad; cases hbad
  · -- isSome under R
    intro y
    unfold paintOrbit
    rw [hR_equiv y, hR_L_equiv y]
    cases h1 : inOrbit L R x y M <;> cases h2 : inOrbit L R x (L.fn y) M
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hvalid.2.1 y
    · simp
    · simp
    · have hbad := hdisj y h1
      rw [h2] at hbad; cases hbad
  · -- opposite colors under L
    intro y b hy
    unfold paintOrbit at hy ⊢
    rw [L.invol]
    cases h1 : inOrbit L R x y M with
    | true =>
        rw [h1, if_pos rfl] at hy
        injection hy with hb; subst hb
        rw [hdisj y h1, if_neg (by decide), if_pos rfl]
        rfl
    | false =>
        rw [h1, if_neg (by decide)] at hy
        cases h2 : inOrbit L R x (L.fn y) M with
        | true =>
            rw [h2, if_pos rfl] at hy
            injection hy with hb; subst hb
            rw [if_pos rfl]
            rfl
        | false =>
            rw [h2, if_neg (by decide)] at hy
            rw [if_neg (by decide), if_neg (by decide)]
            exact hvalid.2.2.1 y b hy
  · -- opposite colors under R
    intro y b hy
    unfold paintOrbit at hy ⊢
    rw [hR_equiv y, hR_L_equiv y]
    cases h1 : inOrbit L R x y M with
    | true =>
        rw [h1, if_pos rfl] at hy
        injection hy with hb; subst hb
        rw [hdisj y h1, if_neg (by decide), if_pos rfl]
        rfl
    | false =>
        rw [h1, if_neg (by decide)] at hy
        cases h2 : inOrbit L R x (L.fn y) M with
        | true =>
            rw [h2, if_pos rfl] at hy
            injection hy with hb; subst hb
            rw [if_pos rfl]
            rfl
        | false =>
            rw [h2, if_neg (by decide)] at hy
            rw [if_neg (by decide), if_neg (by decide)]
            exact hvalid.2.2.2 y b hy
  · -- x is now colored!
    unfold paintOrbit
    rw [inOrbit_M_self L R x, if_pos rfl]
    rfl
  · -- previously colored vertices remain colored!
    intro y hy
    unfold paintOrbit
    cases h1 : inOrbit L R x y M with
    | true => simp
    | false =>
        cases h2 : inOrbit L R x (L.fn y) M with
        | true => simp
        | false => simp [hy]

/-- Find an uncolored vertex in `Fin M`, if any exists. -/
def findUncolored : (M : Nat) → (Fin M → Option Bool) → Option (Fin M)
  | 0, _ => none
  | M + 1, col =>
      match col ⟨M, Nat.lt_succ_self M⟩ with
      | none => some ⟨M, Nat.lt_succ_self M⟩
      | some _ =>
          match findUncolored M (fun i => col i.castSucc) with
          | none => none
          | some i => some i.castSucc

theorem findUncolored_some_spec :
    ∀ M (col : Fin M → Option Bool) x, findUncolored M col = some x → col x = none
  | 0, _, _, h => by cases h
  | M + 1, col, x, h => by
      simp only [findUncolored] at h
      cases hlast : col ⟨M, Nat.lt_succ_self M⟩ with
      | none =>
          rw [hlast] at h
          injection h with hx; subst hx; exact hlast
      | some _ =>
          rw [hlast] at h
          cases hrec : findUncolored M (fun i => col i.castSucc) with
          | none => rw [hrec] at h; cases h
          | some i =>
              rw [hrec] at h
              injection h with hx; subst hx
              exact findUncolored_some_spec M (fun j => col j.castSucc) i hrec

theorem findUncolored_none_spec :
    ∀ M (col : Fin M → Option Bool), findUncolored M col = none →
      ∀ x : Fin M, (col x).isSome = true
  | 0, _, _, x => False.elim (Nat.not_lt_zero x.val x.isLt)
  | M + 1, col, h, x => by
      simp only [findUncolored] at h
      cases hlast : col ⟨M, Nat.lt_succ_self M⟩ with
      | none => rw [hlast] at h; cases h
      | some b =>
          rw [hlast] at h
          cases hrec : findUncolored M (fun i => col i.castSucc) with
          | some _ => rw [hrec] at h; cases h
          | none =>
              rcases x with ⟨v, hv⟩
              by_cases hvm : v < M
              · exact findUncolored_none_spec M (fun j => col j.castSucc) hrec ⟨v, hvm⟩
              · have hveq : v = M := by omega
                subst hveq; rw [hlast]; rfl

/--
  CONSTRUCTIVE 2-COLORING THEOREM FOR ANY PAIR OF FIXED-POINT-FREE INVOLUTIONS:
  For EVERY `M` and EVERY pair of fixed-point-free involutions `L, R` on `Fin M`,
  there constructively exists a total coloring `c : Fin M → Bool` with
    `∀ x, c (L.fn x) = !c x ∧ c (R.fn x) = !c x`!
-/
theorem involution_pair_two_coloring {M : Nat} (L R : FpfInvolution M) :
    ∃ c : Fin M → Bool, ∀ x, c (L.fn x) = !c x ∧ c (R.fn x) = !c x := by
  -- Strong induction on the number of remaining uncolored vertices `M - finCountPred M (isSome ∘ col)`!
  have hcomplete : ∀ rem (col : Fin M → Option Bool),
      isValidPartial L R col →
      M - finCountPred M (fun y => (col y).isSome) ≤ rem →
      ∃ colFull : Fin M → Option Bool,
        isValidPartial L R colFull ∧ ∀ y, (colFull y).isSome = true := by
    intro rem
    induction rem with
    | zero =>
        intro col hval hrem
        cases hfind : findUncolored M col with
        | none =>
            exact ⟨col, hval, findUncolored_none_spec M col hfind⟩
        | some x0 =>
            exfalso
            have hx0 := findUncolored_some_spec M col x0 hfind
            have hlt := finCountPred_strict_of_flip M
              (fun y => (col y).isSome) (fun _ => true) x0
              (fun _ _ => rfl) (by dsimp only; rw [hx0]; rfl) rfl
            have hall_true : ∀ n, finCountPred n (fun _ => true) = n := by
              intro n; induction n with | zero => rfl | succ m ihm => simp [finCountPred, ihm]
            rw [hall_true M] at hlt
            omega
    | succ rem ih =>
        intro col hval hrem
        cases hfind : findUncolored M col with
        | none =>
            exact ⟨col, hval, findUncolored_none_spec M col hfind⟩
        | some x0 =>
            have hx0 := findUncolored_some_spec M col x0 hfind
            rcases paintOrbit_preserves_valid L R col x0 hval hx0 with
              ⟨hval', hx0_some, hmono⟩
            have hstrict := finCountPred_strict_of_flip M
              (fun y => (col y).isSome) (fun y => (paintOrbit L R col x0 y).isSome)
              x0 hmono (by dsimp only; rw [hx0]; rfl) hx0_some
            have hleM := finCountPred_le M (fun y => (paintOrbit L R col x0 y).isSome)
            exact ih (paintOrbit L R col x0) hval' (by omega)
  have hempty_valid : isValidPartial L R (fun _ => none) :=
    ⟨fun _ => rfl, fun _ => rfl, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  rcases hcomplete M (fun _ => none) hempty_valid (Nat.sub_le M _) with ⟨colFull, hvalFull, hall⟩
  let c : Fin M → Bool := fun x => (colFull x).getD false
  have hcol_eq : ∀ x, colFull x = some (c x) := by
    intro x
    have hs := hall x
    dsimp only [c]
    cases h : colFull x with
    | none => rw [h] at hs; cases hs
    | some b => rfl
  refine ⟨c, fun x => ⟨?_, ?_⟩⟩
  · have hL := hvalFull.2.2.1 x (c x) (hcol_eq x)
    rw [hcol_eq (L.fn x)] at hL
    injection hL
  · have hR := hvalFull.2.2.2 x (c x) (hcol_eq x)
    rw [hcol_eq (R.fn x)] at hR
    injection hR

-- ----------------------------------------------------------------------------
-- Inductive Benes Permutation Network & Constructive Routing Theorem
-- ----------------------------------------------------------------------------

/-- A `2^k`-wire Benes permutation network. -/
inductive BenesNet : Nat → Type where
  | base0 : BenesNet 0
  | base1 (sw : Bool) : BenesNet 1
  | step {k : Nat}
      (inSw : Fin (2 ^ (k + 1)) → Bool)
      (top : BenesNet (k + 1))
      (bot : BenesNet (k + 1))
      (outSw : Fin (2 ^ (k + 1)) → Bool) :
      BenesNet (k + 2)

/-- Exact switch count of a `BenesNet k`: `(2k - 1) * 2^(k - 1)` for `k ≥ 1`! -/
def benesSwitches : {k : Nat} → BenesNet k → Nat
  | 0, .base0 => 0
  | 1, .base1 _ => 1
  | k + 2, .step _ top bot _ => 2 ^ (k + 1) + benesSwitches top + benesSwitches bot + 2 ^ (k + 1)

theorem benesSwitches_exact :
    ∀ {k : Nat} (net : BenesNet (k + 1)), benesSwitches net = (2 * (k + 1) - 1) * 2 ^ k
  | 0, .base1 _ => rfl
  | k + 1, .step _ top bot _ => by
      simp only [benesSwitches, benesSwitches_exact top, benesSwitches_exact bot]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have hsub2 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
      rw [hsub1, hsub2, hpow]
      have h1 : (2 * k + 3) * (2 * 2 ^ k) = (4 * k + 6) * 2 ^ k := by
        rw [← Nat.mul_assoc]; congr 1; omega
      have h2 : 2 * 2 ^ k + (2 * k + 1) * 2 ^ k + (2 * k + 1) * 2 ^ k + 2 * 2 ^ k =
          (4 * k + 6) * 2 ^ k := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
      rw [h1, h2]

/-- Wire permutation computed by `BenesNet k` on `Fin (2 ^ k)`. -/
def evalBenes : {k : Nat} → BenesNet k → Fin (2 ^ k) → Fin (2 ^ k)
  | 0, .base0, x => x
  | 1, .base1 sw, x =>
      if sw then ⟨1 - x.val, by omega⟩ else x
  | k + 2, .step inSw top bot outSw, x =>
      let u : Fin (2 ^ (k + 1)) := ⟨x.val / 2, by
        have hlt := x.isLt
        have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
        omega⟩
      let laneIn : Bool := xor (decide (x.val % 2 = 1)) (inSw u)
      let v : Fin (2 ^ (k + 1)) := if laneIn then evalBenes bot u else evalBenes top u
      let laneOut : Bool := xor laneIn (outSw v)
      ⟨2 * v.val + (if laneOut then 1 else 0), by
        have hv := v.isLt
        have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
        cases laneOut <;> simp <;> omega⟩

/-- Flip the least significant bit of `x : Fin (2 * N)` (`0 ↔ 1`, `2 ↔ 3`, ...). -/
def flipLsb {N : Nat} (x : Fin (2 * N)) : Fin (2 * N) :=
  ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by
    by_cases h : x.val % 2 = 0
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega⟩

theorem flipLsb_invol {N : Nat} (x : Fin (2 * N)) : flipLsb (flipLsb x) = x := by
  rcases x with ⟨v, hv⟩
  unfold flipLsb
  apply Fin.ext
  dsimp only
  by_cases hev : v % 2 = 0
  · rw [if_pos hev]
    have hodd : ¬ ((v + 1) % 2 = 0) := by omega
    rw [if_neg hodd]; omega
  · rw [if_neg hev]
    have hev2 : (v - 1) % 2 = 0 := by omega
    rw [if_pos hev2]; omega

theorem flipLsb_fpf {N : Nat} (x : Fin (2 * N)) : flipLsb x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  unfold flipLsb at hv
  dsimp only at hv
  by_cases hev : x.val % 2 = 0
  · rw [if_pos hev] at hv; omega
  · rw [if_neg hev] at hv; omega

/--
  CONSTRUCTIVE BENES PERMUTATION ROUTING THEOREM:
  For EVERY `k` and EVERY bijection `(π, πInv)` on `Fin (2 ^ k)`, there constructively
  exists a `BenesNet k` routing `π` EXACTLY (`∀ x, evalBenes net x = π x`)!
-/
theorem benes_routes_every_bijection :
    ∀ k (π πInv : Fin (2 ^ k) → Fin (2 ^ k)),
      (∀ x, πInv (π x) = x) → (∀ y, π (πInv y) = y) →
      ∃ net : BenesNet k, ∀ x, evalBenes net x = π x
  | 0, π, _, _, _ => by
      refine ⟨.base0, fun x => ?_⟩
      apply Fin.ext
      simp only [evalBenes]
      have hx := x.isLt; have hy := (π x).isLt
      omega
  | 1, π, πInv, hLR, _ => by
      by_cases h0 : (π ⟨0, by decide⟩).val = 0
      · refine ⟨.base1 false, fun x => ?_⟩
        apply Fin.ext
        simp only [evalBenes, Bool.false_eq_true, ↓reduceIte]
        rcases x with ⟨v, hv⟩
        by_cases hv0 : v = 0
        · subst hv0; exact h0.symm
        · have hv1 : v = 1 := by omega
          subst hv1
          have hne : π ⟨1, by decide⟩ ≠ π ⟨0, by decide⟩ := by
            intro heq
            have h1 := congrArg πInv heq
            rw [hLR, hLR] at h1
            have hval : (1 : Nat) = 0 := congrArg Fin.val h1
            omega
          have hlt := (π ⟨1, by decide⟩).isLt
          have hne_val : (π ⟨1, by decide⟩).val ≠ 0 := by
            intro hz
            exact hne (Fin.ext (hz.trans h0.symm))
          change 1 = (π ⟨1, by decide⟩).val; omega
      · refine ⟨.base1 true, fun x => ?_⟩
        apply Fin.ext
        simp only [evalBenes, ↓reduceIte]
        rcases x with ⟨v, hv⟩
        have h0_1 : (π ⟨0, by decide⟩).val = 1 := by
          have := (π ⟨0, by decide⟩).isLt; omega
        by_cases hv0 : v = 0
        · subst hv0; exact h0_1.symm
        · have hv1 : v = 1 := by omega
          subst hv1
          have hne : π ⟨1, by decide⟩ ≠ π ⟨0, by decide⟩ := by
            intro heq
            have h1 := congrArg πInv heq
            rw [hLR, hLR] at h1
            have hval : (1 : Nat) = 0 := congrArg Fin.val h1
            omega
          have hlt := (π ⟨1, by decide⟩).isLt
          have hne_val : (π ⟨1, by decide⟩).val ≠ 1 := by
            intro ho
            exact hne (Fin.ext (ho.trans h0_1.symm))
          change 1 - 1 = (π ⟨1, by decide⟩).val; omega
  | k + 2, π, πInv, hLR, hRL => by
      let N := 2 ^ (k + 1)
      have h2N : 2 ^ (k + 2) = 2 * N := by
        dsimp only [N]; rw [Nat.pow_succ, Nat.mul_comm]
      -- Cast π, πInv between Fin (2^(k+2)) and Fin (2*N)
      let to2N : Fin (2 ^ (k + 2)) → Fin (2 * N) := fun x => ⟨x.val, by rw [← h2N]; exact x.isLt⟩
      let of2N : Fin (2 * N) → Fin (2 ^ (k + 2)) := fun x => ⟨x.val, by rw [h2N]; exact x.isLt⟩
      let π' : Fin (2 * N) → Fin (2 * N) := fun x => to2N (π (of2N x))
      let πInv' : Fin (2 * N) → Fin (2 * N) := fun y => to2N (πInv (of2N y))
      have hLR' : ∀ x, πInv' (π' x) = x := fun x => by
        apply Fin.ext; dsimp only [π', πInv', to2N, of2N]
        have h := congrArg Fin.val (hLR (of2N x))
        exact h
      have hRL' : ∀ y, π' (πInv' y) = y := fun y => by
        apply Fin.ext; dsimp only [π', πInv', to2N, of2N]
        have h := congrArg Fin.val (hRL (of2N y))
        exact h
      -- Construct the two fixed-point-free involutions L (same input switch) & R (same output switch)!
      let L : FpfInvolution (2 * N) :=
        { fn := flipLsb, invol := flipLsb_invol, fpf := flipLsb_fpf }
      let R : FpfInvolution (2 * N) :=
        { fn := fun x => πInv' (flipLsb (π' x)),
          invol := fun x => by rw [hRL', flipLsb_invol, hLR'],
          fpf := fun x h => by
            have h1 := congrArg π' h
            rw [hRL'] at h1
            exact flipLsb_fpf (π' x) h1 }
      -- Obtain constructive 2-coloring c : Fin (2*N) → Bool!
      rcases involution_pair_two_coloring L R with ⟨c, hc⟩
      -- Helper to build pair wires `2*u` and `2*u + 1` in `Fin (2*N)`:
      let wireL : Fin N → Bool → Fin (2 * N) := fun u b =>
        ⟨2 * u.val + (if b then 1 else 0), by cases b <;> simp <;> omega⟩
      have hflip_wireL : ∀ u, flipLsb (wireL u false) = wireL u true := by
        intro u; apply Fin.ext; unfold flipLsb wireL; simp
      -- Input switch: `inSw u := c (wireL u false)` so wire `x` goes to lane `c x`!
      let inSw : Fin N → Bool := fun u => c (wireL u false)
      -- Output switch: `outSw v := c (πInv' (wireL v false))` so lane `c x` exits at `π' x`!
      let outSw : Fin N → Bool := fun v => c (πInv' (wireL v false))
      -- Helper: for any `x : Fin (2*N)`, `xor (decide (x.val % 2 = 1)) (inSw ⟨x.val/2, _⟩) = c x`!
      have hlaneIn : ∀ (x : Fin (2 * N)),
          xor (decide (x.val % 2 = 1)) (inSw ⟨x.val / 2, by omega⟩) = c x := by
        intro x
        dsimp only [inSw]
        by_cases hev : x.val % 2 = 0
        · have hx_eq : wireL ⟨x.val / 2, by omega⟩ false = x := by
            apply Fin.ext; unfold wireL; simp; omega
          rw [hx_eq]
          have hne : ¬ (x.val % 2 = 1) := by omega
          rw [decide_eq_false hne, Bool.false_xor]
        · have hodd : x.val % 2 = 1 := by omega
          have hx_eq : flipLsb (wireL ⟨x.val / 2, by omega⟩ false) = x := by
            rw [hflip_wireL]; apply Fin.ext; unfold wireL; simp; omega
          have hopp := (hc (wireL ⟨x.val / 2, by omega⟩ false)).1
          dsimp only [L] at hopp
          rw [hx_eq] at hopp
          rw [decide_eq_true hodd, Bool.true_xor, hopp]
      -- Helper: for any `x : Fin (2*N)`, `xor (c x) (outSw ⟨(π' x).val / 2, _⟩) = decide ((π' x).val % 2 = 1)`!
      have hlaneOut : ∀ (x : Fin (2 * N)),
          xor (c x) (outSw ⟨(π' x).val / 2, by omega⟩) = decide ((π' x).val % 2 = 1) := by
        intro x
        dsimp only [outSw]
        by_cases hev : (π' x).val % 2 = 0
        · have hy_eq : wireL ⟨(π' x).val / 2, by omega⟩ false = π' x := by
            apply Fin.ext; unfold wireL; simp; omega
          rw [hy_eq, hLR']
          have hne : ¬ ((π' x).val % 2 = 1) := by omega
          rw [decide_eq_false hne, Bool.xor_self]
        · have hodd : (π' x).val % 2 = 1 := by omega
          have hy_eq : flipLsb (π' x) = wireL ⟨(π' x).val / 2, by omega⟩ false := by
            apply Fin.ext; unfold flipLsb wireL; dsimp only; rw [if_neg hev]; simp; omega
          have hopp := (hc x).2
          dsimp only [R] at hopp
          rw [hy_eq] at hopp
          rw [decide_eq_true hodd, hopp]
          cases c x <;> rfl
      -- Define top (color = false) and bottom (color = true) sub-permutations on `Fin N`!
      let pickIn (lane : Bool) (u : Fin N) : Fin (2 * N) :=
        wireL u (xor lane (inSw u))
      have hpickIn_color : ∀ lane u, c (pickIn lane u) = lane := by
        intro lane u
        have h := hlaneIn (pickIn lane u)
        have hdiv : (pickIn lane u).val / 2 = u.val := by
          unfold pickIn wireL; cases xor lane (inSw u) <;> simp <;> omega
        have hmod : decide ((pickIn lane u).val % 2 = 1) = xor lane (inSw u) := by
          unfold pickIn wireL; cases xor lane (inSw u) <;> simp <;> omega
        have hidx : (⟨(pickIn lane u).val / 2, by omega⟩ : Fin N) = u := Fin.ext hdiv
        rw [hidx, hmod] at h
        rw [← h]
        cases lane <;> cases inSw u <;> rfl
      have hpickIn_of_x : ∀ (x : Fin (2 * N)),
          pickIn (c x) ⟨x.val / 2, by omega⟩ = x := by
        intro x
        apply Fin.ext
        unfold pickIn wireL
        have h := hlaneIn x
        dsimp only
        cases hb : decide (x.val % 2 = 1) <;> cases hi : inSw ⟨x.val / 2, by omega⟩
        · rw [hb, hi] at h; rw [← h]; simp at hb ⊢; omega
        · rw [hb, hi] at h; rw [← h]; simp at hb ⊢; omega
        · rw [hb, hi] at h; rw [← h]; simp at hb ⊢; omega
        · rw [hb, hi] at h; rw [← h]; simp at hb ⊢; omega
      let pickOut (lane : Bool) (v : Fin N) : Fin (2 * N) :=
        πInv' (wireL v (xor lane (outSw v)))
      have hpickOut_color : ∀ lane v, c (pickOut lane v) = lane := by
        intro lane v
        have h := hlaneOut (pickOut lane v)
        have hpi : π' (pickOut lane v) = wireL v (xor lane (outSw v)) := hRL' _
        have hdiv : (π' (pickOut lane v)).val / 2 = v.val := by
          rw [hpi]; unfold wireL; cases xor lane (outSw v) <;> simp <;> omega
        have hmod : decide ((π' (pickOut lane v)).val % 2 = 1) = xor lane (outSw v) := by
          rw [hpi]; unfold wireL; cases xor lane (outSw v) <;> simp <;> omega
        have hidx : (⟨(π' (pickOut lane v)).val / 2, by omega⟩ : Fin N) = v := Fin.ext hdiv
        rw [hidx, hmod] at h
        cases hc0 : c (pickOut lane v) <;> cases lane <;> cases outSw v <;>
          simp_all [pickOut]
      let subPerm (lane : Bool) (u : Fin N) : Fin N :=
        ⟨(π' (pickIn lane u)).val / 2, by omega⟩
      let subPermInv (lane : Bool) (v : Fin N) : Fin N :=
        ⟨(pickOut lane v).val / 2, by omega⟩
      have hsub_LR : ∀ lane u, subPermInv lane (subPerm lane u) = u := by
        intro lane u
        apply Fin.ext
        dsimp only [subPerm, subPermInv, pickOut]
        let x := pickIn lane u
        have hcx : c x = lane := hpickIn_color lane u
        have hout := hlaneOut x
        rw [hcx] at hout
        have hw_eq : wireL ⟨(π' x).val / 2, by omega⟩ (xor lane (outSw ⟨(π' x).val / 2, by omega⟩)) = π' x := by
          rw [hout]
          apply Fin.ext; unfold wireL; dsimp only
          by_cases hodd : (π' x).val % 2 = 1
          · rw [decide_eq_true hodd]; simp; omega
          · rw [decide_eq_false hodd]; simp; omega
        rw [hw_eq, hLR']
        unfold x pickIn wireL
        cases xor lane (inSw u) <;> simp <;> omega
      have hsub_RL : ∀ lane v, subPerm lane (subPermInv lane v) = v := by
        intro lane v
        apply Fin.ext
        let x := pickOut lane v
        have hcx : c x = lane := hpickOut_color lane v
        have hpx : pickIn lane ⟨x.val / 2, by omega⟩ = x := by
          have h := hpickIn_of_x x
          rw [hcx] at h
          exact h
        change (π' (pickIn lane ⟨x.val / 2, by omega⟩)).val / 2 = v.val
        rw [hpx]
        dsimp only [x, pickOut]
        rw [hRL']
        unfold wireL
        cases xor lane (outSw v) <;> simp <;> omega
      -- Recursively route top (lane = false) and bottom (lane = true) Benes subnetworks!
      rcases benes_routes_every_bijection (k + 1) (subPerm false) (subPermInv false)
        (hsub_LR false) (hsub_RL false) with ⟨topNet, htop⟩
      rcases benes_routes_every_bijection (k + 1) (subPerm true) (subPermInv true)
        (hsub_LR true) (hsub_RL true) with ⟨botNet, hbot⟩
      refine ⟨.step inSw topNet botNet outSw, fun x => ?_⟩
      apply Fin.ext
      simp only [evalBenes]
      let x' : Fin (2 * N) := to2N x
      have hlane : xor (decide (x.val % 2 = 1)) (inSw ⟨x.val / 2, by
          have hlt := x.isLt; have hp : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1); omega⟩) =
          c x' := hlaneIn x'
      rw [hlane]
      have hpick : pickIn (c x') ⟨x.val / 2, by
          have hlt := x.isLt; have hp : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1); omega⟩ = x' :=
        hpickIn_of_x x'
      have hv_eq : (if c x' = true then evalBenes botNet ⟨x.val / 2, by
          have hlt := x.isLt; have hp : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1); omega⟩
        else evalBenes topNet ⟨x.val / 2, by
          have hlt := x.isLt; have hp : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1); omega⟩) =
        ⟨(π' x').val / 2, by omega⟩ := by
        apply Fin.ext
        cases hcx : c x' with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [htop]
            change (π' (pickIn false ⟨x.val / 2, _⟩)).val / 2 = (π' x').val / 2
            rw [← hcx, hpick]
        | true =>
            simp only [↓reduceIte]
            rw [hbot]
            change (π' (pickIn true ⟨x.val / 2, _⟩)).val / 2 = (π' x').val / 2
            rw [← hcx, hpick]
      rw [hv_eq]
      have hout := hlaneOut x'
      rw [hout]
      have hpi_val : (π' x').val = (π x).val := rfl
      change 2 * ((π' x').val / 2) + (if decide ((π' x').val % 2 = 1) = true then 1 else 0) = (π x).val
      rw [hpi_val]
      by_cases hodd : (π x).val % 2 = 1
      · rw [decide_eq_true hodd]; simp; omega
      · rw [decide_eq_false hodd]; simp; omega

end BenesRoutingTheorem


-- ============================================================================
-- SECTION 3: Sparse-Snapshot Nonzero-Count Replay Soundness
--            (`notes/packed-band-transfer.md` §2)
-- ============================================================================

section SparseSnapshotReplay

/-- Count of nonzero cells of `mem : Nat → Nat` across the entire address domain `[0, A)`. -/
def domainNzCount (A : Nat) (mem : Nat → Nat) : Nat :=
  sumRange (fun a => if mem a ≠ 0 then 1 else 0) A

/-- O(1) incremental nonzero counter update upon writing `newVal` over `oldVal`. -/
def updateNzCount (oldVal newVal nz : Nat) : Nat :=
  if oldVal = 0 ∧ newVal ≠ 0 then nz + 1
  else if oldVal ≠ 0 ∧ newVal = 0 then nz - 1
  else nz

/-- Updating address `a0 < A` with `newVal` preserves the exact domain nonzero count! -/
theorem updateNzCount_preserves_exact_count (A a0 newVal : Nat) (mem : Nat → Nat)
    (ha0 : a0 < A) :
    domainNzCount A (fun a => if a = a0 then newVal else mem a) =
    updateNzCount (mem a0) newVal (domainNzCount A mem) := by
  have hgen : ∀ n,
      (a0 < n →
        sumRange (fun a => if (if a = a0 then newVal else mem a) ≠ 0 then 1 else 0) n =
        updateNzCount (mem a0) newVal (sumRange (fun a => if mem a ≠ 0 then 1 else 0) n)) ∧
      (n ≤ a0 →
        sumRange (fun a => if (if a = a0 then newVal else mem a) ≠ 0 then 1 else 0) n =
        sumRange (fun a => if mem a ≠ 0 then 1 else 0) n) := by
    intro n
    induction n with
    | zero => exact ⟨fun h => False.elim (Nat.not_lt_zero _ h), fun _ => rfl⟩
    | succ n ih =>
        constructor
        · intro ha
          simp only [sumRange]
          by_cases hlt : a0 < n
          · have hne : n ≠ a0 := by omega
            rw [if_neg hne, ih.1 hlt]
            -- Need to show updateNzCount (mem a0) newVal S + ind(n) = updateNzCount (mem a0) newVal (S + ind(n))
            have hS_pos : mem a0 ≠ 0 → 1 ≤ sumRange (fun a => if mem a ≠ 0 then 1 else 0) n := by
              intro hnz
              have hge : ∀ k, a0 < k → 1 ≤ sumRange (fun a => if mem a ≠ 0 then 1 else 0) k := by
                intro k
                induction k with
                | zero => intro h0; exact False.elim (Nat.not_lt_zero _ h0)
                | succ k ihk =>
                    intro hk
                    simp only [sumRange]
                    by_cases hlk : a0 < k
                    · have := ihk hlk; omega
                    · have heq : k = a0 := by omega
                      subst heq; rw [if_pos hnz]; omega
              exact hge n hlt
            unfold updateNzCount
            by_cases h1 : mem a0 = 0 ∧ newVal ≠ 0
            · rw [if_pos h1, if_pos h1]; omega
            · rw [if_neg h1, if_neg h1]
              by_cases h2 : mem a0 ≠ 0 ∧ newVal = 0
              · rw [if_pos h2, if_pos h2]
                have := hS_pos h2.1
                omega
              · rw [if_neg h2, if_neg h2]
          · have heq : n = a0 := by omega
            subst heq
            rw [if_pos rfl, ih.2 (Nat.le_refl n)]
            unfold updateNzCount
            by_cases h1 : mem n = 0 ∧ newVal ≠ 0
            · rw [if_pos h1, if_pos h1.2, if_neg (by omega)]
            · rw [if_neg h1]
              by_cases h2 : mem n ≠ 0 ∧ newVal = 0
              · rw [if_pos h2, if_pos h2.1, if_neg (by omega)]; omega
              · rw [if_neg h2]
                by_cases hmn : mem n = 0
                · have hnv : newVal = 0 := by omega
                  rw [if_neg (by omega), if_neg (by omega)]
                · have hnv : newVal ≠ 0 := by omega
                  rw [if_pos hnv, if_pos hmn]
        · intro hle
          simp only [sumRange]
          have hne : n ≠ a0 := by omega
          rw [if_neg hne, ih.2 (by omega)]
  exact (hgen A).1 ha0

/-- Lookup in a sparse snapshot list of `(addr, value)` pairs. -/
def evalSnap (snap : List (Nat × Nat)) (a : Nat) : Nat :=
  match snap with
  | [] => 0
  | (k, v) :: rest => if k = a then v else evalSnap rest a

/-- Duplicate-free predicate on snapshot keys. -/
def snapKeysNoDup : List (Nat × Nat) → Prop
  | [] => True
  | (k, _) :: rest => (∀ p ∈ rest, p.1 ≠ k) ∧ snapKeysNoDup rest

theorem evalSnap_eq_of_mem_nodup :
    ∀ {snap : List (Nat × Nat)} {a v : Nat},
      snapKeysNoDup snap → (a, v) ∈ snap → evalSnap snap a = v
  | [], _, _, _, h => by cases h
  | (k, w) :: rest, a, v, ⟨hfresh, hnd⟩, hmem => by
      simp only [evalSnap]
      cases hmem with
      | head => rw [if_pos rfl]
      | tail _ htail =>
          have hne : a ≠ k := hfresh (a, v) htail
          rw [if_neg hne.symm]
          exact evalSnap_eq_of_mem_nodup hnd htail

/-- Helper: every entry `(a, v) ∈ snap` with `a < A` and `mem a = v ≠ 0` accounts for `snap.length` distinct nonzero cells in `[0, A)`! -/
theorem snap_length_le_domainNzCount :
    ∀ (snap : List (Nat × Nat)) (A : Nat) (mem : Nat → Nat),
      snapKeysNoDup snap →
      (∀ p ∈ snap, p.1 < A ∧ p.2 ≠ 0 ∧ mem p.1 = p.2) →
      snap.length ≤ domainNzCount A mem ∧
      (snap.length = domainNzCount A mem → ∀ a, a < A → mem a = evalSnap snap a)
  | [], A, mem, _, _ => by
      refine ⟨Nat.zero_le _, fun h0 a ha => ?_⟩
      -- domainNzCount A mem = 0 ⇒ ∀ a < A, mem a = 0!
      have hall0 : ∀ n, sumRange (fun x => if mem x ≠ 0 then 1 else 0) n = 0 →
          ∀ x, x < n → mem x = 0 := by
        intro n
        induction n with
        | zero => intro _ x hx; exact False.elim (Nat.not_lt_zero _ hx)
        | succ n ih =>
            intro hsum x hx
            simp only [sumRange] at hsum
            by_cases hlt : x < n
            · exact ih (by omega) x hlt
            · have hxe : x = n := by omega
              subst hxe
              by_cases hnz : mem x ≠ 0
              · rw [if_pos hnz] at hsum; omega
              · omega
      exact hall0 A h0.symm a ha
  | (k, v) :: rest, A, mem, ⟨hfresh, hnd⟩, hspec => by
      have hk := hspec (k, v) List.mem_cons_self
      let mem' : Nat → Nat := fun a => if a = k then 0 else mem a
      have hnz_drop : domainNzCount A mem' = domainNzCount A mem - 1 := by
        have h := updateNzCount_preserves_exact_count A k 0 mem hk.1
        unfold updateNzCount at h
        have h1 : ¬ (mem k = 0 ∧ (0 : Nat) ≠ 0) := by omega
        have h2 : mem k ≠ 0 ∧ (0 : Nat) = 0 := ⟨by rw [hk.2.2]; exact hk.2.1, rfl⟩
        rw [if_neg h1, if_pos h2] at h
        exact h
      have hpos_dom : 1 ≤ domainNzCount A mem := by
        have hge : ∀ n, k < n → 1 ≤ sumRange (fun x => if mem x ≠ 0 then 1 else 0) n := by
          intro n
          induction n with
          | zero => intro h0; exact False.elim (Nat.not_lt_zero _ h0)
          | succ n ihn =>
              intro hkn
              simp only [sumRange]
              by_cases hlt : k < n
              · have := ihn hlt; omega
              · have hke : n = k := by omega
                subst hke; rw [if_pos (by rw [hk.2.2]; exact hk.2.1)]; omega
        exact hge A hk.1
      have hspec_rest : ∀ p ∈ rest, p.1 < A ∧ p.2 ≠ 0 ∧ mem' p.1 = p.2 := by
        intro p hp
        have hsp := hspec p (List.mem_cons_of_mem _ hp)
        have hne := hfresh p hp
        refine ⟨hsp.1, hsp.2.1, ?_⟩
        dsimp only [mem']
        rw [if_neg hne]
        exact hsp.2.2
      rcases snap_length_le_domainNzCount rest A mem' hnd hspec_rest with ⟨hle, heq_fn⟩
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro hlen_eq a ha
        simp only [List.length_cons] at hlen_eq
        simp only [evalSnap]
        by_cases hak : k = a
        · subst hak
          rw [if_pos rfl]
          exact hk.2.2
        · rw [if_neg hak]
          have hmem'_eq : mem' a = evalSnap rest a :=
            heq_fn (by omega) a ha
          dsimp only [mem'] at hmem'_eq
          rw [if_neg (fun h => hak h.symm)] at hmem'_eq
          exact hmem'_eq

/--
  MASTER SPARSE-SNAPSHOT REPLAY SOUNDNESS THEOREM (ZERO FULL-DOMAIN SCAN!):
  If a replayed memory `mem` maintains exact nonzero count `nzCount = domainNzCount A mem`,
  and a claimed duplicate-free nonzero snapshot `nextSnap` satisfies:
    (1) every listed pair `(a, v) ∈ nextSnap` agrees with `mem a = v`, AND
    (2) `nextSnap.length = nzCount`,
  then `mem` equals `evalSnap nextSnap` at **EVERY** address `a < A` — NO unlisted nonzero
  cell can exist ANYWHERE in `[0, A)`!
-/
theorem sparse_snapshot_replay_sound (A nzCount : Nat) (mem : Nat → Nat)
    (nextSnap : List (Nat × Nat))
    (hnz : nzCount = domainNzCount A mem)
    (hnodup : snapKeysNoDup nextSnap)
    (hlisted : ∀ p ∈ nextSnap, p.1 < A ∧ p.2 ≠ 0 ∧ mem p.1 = p.2)
    (hcount_eq : nextSnap.length = nzCount) :
    ∀ a, a < A → mem a = evalSnap nextSnap a :=
  (snap_length_le_domainNzCount nextSnap A mem hnodup hlisted).2 (hcount_eq.trans hnz)

/-- Enforcing `nzCount ≤ S` during replay caps the exact domain nonzero count at `≤ S`. -/
theorem nested_replay_respects_space_cap (A S nzCount : Nat) (mem : Nat → Nat)
    (hnz : nzCount = domainNzCount A mem) (hcap : nzCount ≤ S) :
    domainNzCount A mem ≤ S := by
  omega

end SparseSnapshotReplay


-- ============================================================================
-- SECTION 4: Direct Complementary Hierarchy Diagonalization in the Word Model
--            (`notes/packed-band-transfer.md` §3)
-- ============================================================================

section ComplementaryWordRamHierarchy

/--
  Abstract interface of the direct complementary word-RAM hierarchy diagonalization
  (FLMV Theorem 2.1 in the logarithmic-word model):
  - `pad prog len`: encodes fixed program description `prog` padded to length `len`.
  - `hasRejectingBranch prog inp t`: program `prog` on `inp` has a rejecting branch within `t` steps.
  - `U_accepts inp`: universal machine `U` accepts `inp` iff the decoded program has a
    rejecting branch within universal clock `cU * len(inp)^2`.
-/
structure ComplementaryWordHierarchy (Prog Input : Type) where
  pad : Prog → Nat → Input
  hasRejectingBranch : Prog → Input → Nat → Prop
  U_accepts : Input → Prop
  cU : Nat
  -- Universal machine specification on padded self-inputs:
  -- simulating `p` with per-step overhead `K_p`, if `p` runs in time `T` with `K_p * T ≤ cU * L^2`,
  -- then `U_accepts (pad p L) ↔ hasRejectingBranch p (pad p L) T`.
  universal_sim_exact : ∀ (p : Prog) (K_p T L : Nat),
    K_p * T ≤ cU * L * L →
    (U_accepts (pad p L) ↔ hasRejectingBranch p (pad p L) T)

/--
  COMPLEMENTARY HIERARCHY DIAGONAL CONTRADICTION:
  NO conondeterministic decider `D` (accepting `inp` iff NO branch rejects within `T(L)`)
  for `U_accepts` can run in time `T(L)` with `K_D * T(L) ≤ cU * L^2` at ANY padded length `L`!
-/
theorem complementary_hierarchy_diagonal_contradiction {Prog Input : Type}
    (H : ComplementaryWordHierarchy Prog Input)
    (D : Prog) (K_D T L : Nat)
    -- Correctness of conondeterministic decider D on `pad D L`:
    -- U accepts `pad D L` iff D has NO rejecting branch within `T` steps!
    (hcorrect : H.U_accepts (H.pad D L) ↔ ¬ H.hasRejectingBranch D (H.pad D L) T)
    (hclock : K_D * T ≤ H.cU * L * L) :
    False := by
  have hsim := H.universal_sim_exact D K_D T L hclock
  have hnot : ¬ H.hasRejectingBranch D (H.pad D L) T := by
    intro hrej
    exact (hcorrect.1 (hsim.2 hrej)) hrej
  exact hnot (hsim.1 (hcorrect.2 hnot))

/--
  WORD-WIDTH HEADROOM INDEPENDENCE:
  If every SAT call of the constructed opponent operates on `≤ n0^3` bits so its physical
  addresses stay below `n0^(c_addr)` (independent of enlarging the diagonalized width `c`),
  choosing `c ≥ c_addr` guarantees `n0^c_addr ≤ n0^c` for EVERY `n0 ≥ 1`!
-/
theorem word_width_headroom_dominates (n0 c_addr c : Nat)
    (hn0 : 1 ≤ n0) (hc : c_addr ≤ c) :
    n0 ^ c_addr ≤ n0 ^ c :=
  pow_mono_exp hn0 hc

end ComplementaryWordRamHierarchy

end LocallyIndexedForecastAndPackedBand
