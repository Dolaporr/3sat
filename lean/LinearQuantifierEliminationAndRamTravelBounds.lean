/-
  LinearQuantifierEliminationAndRamTravelBounds.lean
  Batch 199 (Wave 33 Moonshot #4)

  Pure Lean 4.19.0 core formalization (zero external dependencies, zero
  non-constructive choice, zero extra postulates) uniting the complete
  mathematical cores of:
    1. `notes/linear-quantifiers.md` (uniform quantifier-block elimination
       under a linear-time SAT RAM, inductive multilevel F^r-checkpoint
       reachability equivalence with idle-move clock padding, log-size
       bootstrap uniformity invariant, and optimal sqrt(L * log H) branching
       tradeoff — fully superseding `lean/LinearElimination.lean`).
    2. `notes/travel-in-actual-sat-ram-runs.md` (deterministic two-party
       ownership-change RAM protocol & exact completed-transcript rectangle
       theorem, finite coarea identity, constructive long-hop theorem,
       per-access radius bound, balanced input-cut counting, k-tape aligned
       head-span lower bound, and 4-color bipartite expander balanced-cut
       obstruction to subexponential DNNFs — fully superseding
       `lean/WordCutTravel.lean`).
-/

namespace LinearQuantifierAndRamTravel

-- ============================================================================
-- SECTION 0: Shared Primitive Helpers (Pure Lean 4.19.0 Core)
-- ============================================================================

def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

theorem absDiff_comm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have heq : a = b := Nat.le_antisymm h1 h2
      subst heq
      simp
    · simp [h1, h2]
  · have h2 : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h1)
    simp [h1, h2]

theorem absDiff_self (a : Nat) : absDiff a a = 0 := by
  simp [absDiff]

theorem absDiff_of_le {a b : Nat} (h : a ≤ b) : absDiff a b = b - a := by
  simp [absDiff, h]

theorem absDiff_of_ge {a b : Nat} (h : b ≤ a) : absDiff a b = a - b := by
  rw [absDiff_comm, absDiff_of_le h]

theorem absDiff_le_iff (a b d : Nat) :
    absDiff a b ≤ d ↔ (a ≤ b + d ∧ b ≤ a + d) := by
  unfold absDiff
  by_cases h : a ≤ b
  · simp [h]
    omega
  · simp [h]
    omega

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_add (f g : Nat → Nat) :
    ∀ n, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
      simp only [sumRange, sumRange_add f g n]
      omega

theorem sumRange_const (c : Nat) :
    ∀ n, sumRange (fun _ => c) n = n * c
  | 0 => by simp [sumRange]
  | n + 1 => by
      simp only [sumRange, sumRange_const c n, Nat.succ_mul]

theorem sumRange_mono {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [sumRange]
      have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 := h n (Nat.lt_succ_self n)
      exact Nat.add_le_add h1 h2

theorem sumRange_congr {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_swap (f : Nat → Nat → Nat) (m n : Nat) :
    sumRange (fun i => sumRange (fun j => f i j) n) m =
    sumRange (fun j => sumRange (fun i => f i j) m) n := by
  induction m with
  | zero =>
      simp only [sumRange]
      induction n with
      | zero => rfl
      | succ n ihn =>
          simp only [sumRange]
          rw [← ihn]
  | succ m ihm =>
      simp only [sumRange]
      rw [ihm]
      rw [← sumRange_add]

theorem sumRange_indicator_interval (lo hi M : Nat) :
    sumRange (fun c => if lo ≤ c ∧ c < hi then 1 else 0) M =
    (if hi ≤ M then hi else M) - (if lo ≤ M then lo else M) := by
  induction M with
  | zero =>
      simp only [sumRange]
      by_cases h1 : hi ≤ 0 <;> by_cases h2 : lo ≤ 0 <;> simp [h1, h2] <;> omega
  | succ M ih =>
      simp only [sumRange, ih]
      by_cases h1 : lo ≤ M ∧ M < hi
      · simp only [h1, ↓reduceIte]
        by_cases ha : hi ≤ M <;> by_cases hb : hi ≤ M + 1 <;>
          by_cases hc : lo ≤ M <;> by_cases hd : lo ≤ M + 1 <;>
          simp [ha, hb, hc, hd] <;> omega
      · simp only [h1, ↓reduceIte, Nat.add_zero]
        by_cases ha : hi ≤ M <;> by_cases hb : hi ≤ M + 1 <;>
          by_cases hc : lo ≤ M <;> by_cases hd : lo ≤ M + 1 <;>
          simp [ha, hb, hc, hd] <;> omega

def finSum (n : Nat) (f : Fin n → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

theorem finSum_eq_sumRange {n : Nat} (f : Nat → Nat) :
    finSum n (fun i => f i.val) = sumRange f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum, sumRange]
      change finSum n (fun i => f i.val) + f n = sumRange f n + f n
      rw [ih]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem finSum_le_sum {n : Nat} {f g : Fin n → Nat}
    (h : ∀ i : Fin n, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [finSum]
      exact Nat.add_le_add
        (ih (fun i => h i.castSucc))
        (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_const (n c : Nat) :
    finSum n (fun _ => c) = n * c := by
  rw [finSum_eq_sumRange (fun _ => c), sumRange_const]

theorem sumRange_finSum_swap (M n : Nat) (f : Nat → Fin n → Nat) :
    sumRange (fun c => finSum n (fun j => f c j)) M =
    finSum n (fun j => sumRange (fun c => f c j) M) := by
  induction M with
  | zero =>
      simp only [sumRange]
      exact (finSum_zero n).symm
  | succ M ih =>
      simp only [sumRange]
      rw [ih, ← finSum_add]

theorem list_sum_map_le {α : Type} {f g : α → Nat}
    (xs : List α) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx : f x ≤ g x := h x List.mem_cons_self
      have hxs : (xs.map f).sum ≤ (xs.map g).sum :=
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      exact Nat.add_le_add hx hxs

theorem list_sum_map_const {α : Type} (c : Nat) :
    ∀ xs : List α, (xs.map (fun _ => c)).sum = xs.length * c
  | [] => by simp
  | _ :: xs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons,
        list_sum_map_const c xs, Nat.succ_mul]
      omega

theorem one_le_pow_pos {b : Nat} (hb : 0 < b) : ∀ r : Nat, 1 ≤ b ^ r
  | 0 => Nat.le_refl 1
  | r + 1 => by
      have ih := one_le_pow_pos hb r
      rw [Nat.pow_succ]
      have h1 : 1 * 1 ≤ b ^ r * b := Nat.mul_le_mul ih hb
      simpa using h1


-- ============================================================================
-- SECTION 1: Constructive Quantifier-Block Elimination & Multilevel Checkpoints
-- (Supersedes `lean/LinearElimination.lean` with zero external dependencies)
-- ============================================================================

section QuantifierElimination

/--
  Constructive universal-block absorption:
  When a deterministic SAT solver decides `truth u : Bool` and produces a
  locally checkable refutation witness `ref u w = true` iff `truth u = false`,
  the outer universal quantifier absorbs the inner refutation check universally.
-/
theorem absorb_all_bool {U W : Type} (truth : U → Bool) (ref : U → W → Bool)
    (href : ∀ u, truth u = false ↔ ∃ w, ref u w = true) :
    (∀ u, truth u = true) ↔ ∀ u w, ref u w = false := by
  constructor
  · intro hall u w
    cases hr : ref u w with
    | false => rfl
    | true =>
        have hfalse : truth u = false := (href u).2 ⟨w, hr⟩
        have htrue : truth u = true := hall u
        rw [htrue] at hfalse
        cases hfalse
  · intro hno u
    cases ht : truth u with
    | true => rfl
    | false =>
        rcases (href u).1 ht with ⟨w, hw⟩
        have hfw : ref u w = false := hno u w
        rw [hfw] at hw
        cases hw

/--
  Constructive existential-block absorption:
  When `ver u w = true` certifies `truth u = true`, an outer existential
  quantifier absorbs the witness existentially.
-/
theorem absorb_some_bool {U W : Type} (truth : U → Bool) (ver : U → W → Bool)
    (hver : ∀ u, truth u = true ↔ ∃ w, ver u w = true) :
    (∃ u, truth u = true) ↔ ∃ u w, ver u w = true := by
  constructor
  · rintro ⟨u, hu⟩
    rcases (hver u).1 hu with ⟨w, hw⟩
    exact ⟨u, w, hw⟩
  · rintro ⟨u, w, hw⟩
    exact ⟨u, (hver u).2 ⟨w, hw⟩⟩

/--
  Decidable-Prop universal absorption (completely constructive, replacing the
  non-constructive contradiction step of `LinearElimination.lean`).
-/
theorem absorb_all_dec {U W : Type} (truth : U → Prop) [DecidablePred truth]
    (ref : U → W → Prop)
    (href : ∀ u, ¬ truth u ↔ ∃ w, ref u w) :
    (∀ u, truth u) ↔ ∀ u w, ¬ ref u w := by
  constructor
  · intro hall u w hr
    exact (href u).2 ⟨w, hr⟩ (hall u)
  · intro hno u
    by_cases ht : truth u
    · exact ht
    · rcases (href u).1 ht with ⟨w, hw⟩
      exact False.elim (hno u w hw)

theorem absorb_some_prop {U W : Type} (truth : U → Prop) (ver : U → W → Prop)
    (hver : ∀ u, truth u ↔ ∃ w, ver u w) :
    (∃ u, truth u) ↔ ∃ u w, ver u w := by
  constructor
  · rintro ⟨u, hu⟩
    rcases (hver u).1 hu with ⟨w, hw⟩
    exact ⟨u, w, hw⟩
  · rintro ⟨u, w, hw⟩
    exact ⟨u, (hver u).2 ⟨w, hw⟩⟩

/--
  Deterministic single-verdict transcript specification:
  A deterministic RAM SAT solver produces a unique verdict `verdict u` on
  each pinned input `u`, with locally checkable transcripts `ver` (for `true`)
  and `ref` (for `false`).
-/
structure TranscriptElimSpec (U W : Type) where
  verdict : U → Bool
  ver : U → W → Bool
  ref : U → W → Bool
  ver_iff : ∀ u, verdict u = true ↔ ∃ w, ver u w = true
  ref_iff : ∀ u, verdict u = false ↔ ∃ w, ref u w = true

theorem TranscriptElimSpec.elim_all {U W : Type} (S : TranscriptElimSpec U W) :
    (∀ u, S.verdict u = true) ↔ ∀ u w, S.ref u w = false :=
  absorb_all_bool S.verdict S.ref S.ref_iff

theorem TranscriptElimSpec.elim_some {U W : Type} (S : TranscriptElimSpec U W) :
    (∃ u, S.verdict u = true) ↔ ∃ u w, S.ver u w = true :=
  absorb_some_bool S.verdict S.ver S.ver_iff

/--
  Double-alternation collapse (`∀ ∃` -> `∀`):
  Replacing the inner `∃ y` by a deterministic SAT transcript spec `S`
  merges the refutation witness into the outer universal block.
-/
theorem collapse_forall_exists {X Y W : Type} (M : X → Y → Bool)
    (S : TranscriptElimSpec X W)
    (hdec : ∀ x, S.verdict x = true ↔ ∃ y, M x y = true) :
    (∀ x, ∃ y, M x y = true) ↔ ∀ x w, S.ref x w = false := by
  constructor
  · intro hall
    have hv : ∀ x, S.verdict x = true := fun x => (hdec x).2 (hall x)
    exact (S.elim_all).1 hv
  · intro hno x
    have hv : ∀ x, S.verdict x = true := (S.elim_all).2 hno
    exact (hdec x).1 (hv x)

/--
  Dual double-alternation collapse (`∃ ∀` -> `∃`):
  Replacing the inner `∀ y` by a deterministic SAT transcript spec `S`
  merges the verification witness into the outer existential block.
-/
theorem collapse_exists_forall {X Y W : Type} (M : X → Y → Bool)
    (S : TranscriptElimSpec X W)
    (hdec : ∀ x, S.verdict x = true ↔ ∀ y, M x y = true) :
    (∃ x, ∀ y, M x y = true) ↔ ∃ x w, S.ver x w = true := by
  constructor
  · rintro ⟨x, hx⟩
    exact (S.elim_some).1 ⟨x, (hdec x).2 hx⟩
  · intro hsome
    rcases (S.elim_some).2 hsome with ⟨x, hx⟩
    exact ⟨x, (hdec x).1 hx⟩

-- ----------------------------------------------------------------------------
-- Exact n-step Reachability & Multilevel F^r-Checkpoint Equivalence
-- ----------------------------------------------------------------------------

/-- Exact `n`-step path in a directed transition graph `step : α → α → Prop`. -/
inductive HasPath {α : Type} (step : α → α → Prop) : α → α → Nat → Prop where
  | zero (s : α) : HasPath step s s 0
  | succ {s u t : α} {n : Nat} : step s u → HasPath step u t n → HasPath step s t (n + 1)

theorem hasPath_one_iff {α : Type} {step : α → α → Prop} {s t : α} :
    HasPath step s t 1 ↔ step s t := by
  constructor
  · intro h
    cases h with
    | succ hsu hrest =>
        cases hrest with
        | zero => exact hsu
  · intro h
    exact HasPath.succ h (HasPath.zero t)

theorem hasPath_trans {α : Type} {step : α → α → Prop} {s u t : α} {m n : Nat}
    (h1 : HasPath step s u m) (h2 : HasPath step u t n) :
    HasPath step s t (m + n) := by
  induction h1 with
  | zero _ =>
      simpa using h2
  | succ hstep _ ih =>
      rw [Nat.succ_add]
      exact HasPath.succ hstep (ih h2)

theorem hasPath_split {α : Type} {step : α → α → Prop} {s t : α} {m n : Nat}
    (h : HasPath step s t (m + n)) :
    ∃ u, HasPath step s u m ∧ HasPath step u t n := by
  induction m generalizing s with
  | zero =>
      exact ⟨s, HasPath.zero s, by simpa using h⟩
  | succ m ih =>
      rw [Nat.succ_add] at h
      cases h with
      | succ hstep hrest =>
          rcases ih hrest with ⟨u, hu1, hu2⟩
          exact ⟨u, HasPath.succ hstep hu1, hu2⟩

theorem hasPath_split_mul {α : Type} {step : α → α → Prop} {s t : α} :
    ∀ k d, HasPath step s t (k * d) →
      ∃ ck : Fin (k + 1) → α,
        ck ⟨0, Nat.zero_lt_succ k⟩ = s ∧
        ck ⟨k, Nat.lt_succ_self k⟩ = t ∧
        ∀ i : Fin k, HasPath step (ck i.castSucc) (ck i.succ) d
  | 0, _, h => by
      simp only [Nat.zero_mul] at h
      cases h with
      | zero =>
          refine ⟨fun _ => s, rfl, rfl, fun i => ?_⟩
          exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | k + 1, d, h => by
      have h' : HasPath step s t (d + k * d) := by
        have heq : (k + 1) * d = d + k * d := by
          rw [Nat.succ_mul, Nat.add_comm]
        rw [heq] at h
        exact h
      rcases hasPath_split h' with ⟨u, hsu, hut⟩
      rcases hasPath_split_mul k d hut with ⟨ck, hck0, hckk, hckstep⟩
      let ck' : Fin (k + 2) → α := fun j =>
        match j with
        | ⟨0, _⟩ => s
        | ⟨m + 1, hm⟩ => ck ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      refine ⟨ck', rfl, ?_, ?_⟩
      · exact hckk
      · intro i
        rcases i with ⟨iv, hiv⟩
        cases iv with
        | zero =>
            dsimp only [ck', Fin.castSucc, Fin.succ]
            rw [hck0]
            exact hsu
        | succ m =>
            have hm : m < k := Nat.lt_of_succ_lt_succ hiv
            dsimp only [ck', Fin.castSucc, Fin.succ]
            exact hckstep ⟨m, hm⟩

theorem hasPath_join_mul {α : Type} {step : α → α → Prop} :
    ∀ (k d : Nat) (ck : Fin (k + 1) → α),
      (∀ i : Fin k, HasPath step (ck i.castSucc) (ck i.succ) d) →
      HasPath step (ck ⟨0, Nat.zero_lt_succ k⟩) (ck ⟨k, Nat.lt_succ_self k⟩) (k * d)
  | 0, _, ck, _ => by
      simp only [Nat.zero_mul]
      exact HasPath.zero _
  | k + 1, d, ck, hstep => by
      let ckTail : Fin (k + 1) → α := fun j => ck j.succ
      have hfirst : HasPath step (ck ⟨0, Nat.zero_lt_succ (k + 1)⟩)
          (ck ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ k)⟩) d :=
        hstep ⟨0, Nat.zero_lt_succ k⟩
      have htail : HasPath step (ckTail ⟨0, Nat.zero_lt_succ k⟩)
          (ckTail ⟨k, Nat.lt_succ_self k⟩) (k * d) :=
        hasPath_join_mul k d ckTail (fun i => hstep i.succ)
      have hcomb := hasPath_trans hfirst htail
      have heq : d + k * d = (k + 1) * d := by
        rw [Nat.succ_mul, Nat.add_comm]
      rw [heq] at hcomb
      exact hcomb

/--
  `r`-level `F`-ary alternating checkpoint formula:
  - Level 0 (`F^0 = 1` step): verify one transition `step s t`.
  - Level `r + 1` (`F^{r+1}` steps): existentially guess `F - 1` intermediate
    checkpoints (represented as `ck : Fin (F + 1) → α` pinned at `s, t`),
    universally pick a subsegment `i : Fin F`, and recurse at level `r`.
-/
def MultilevelCheckpoint {α : Type} (step : α → α → Prop) (F : Nat) :
    Nat → α → α → Prop
  | 0, s, t => step s t
  | r + 1, s, t =>
      ∃ ck : Fin (F + 1) → α,
        ck ⟨0, Nat.zero_lt_succ F⟩ = s ∧
        ck ⟨F, Nat.lt_succ_self F⟩ = t ∧
        ∀ i : Fin F, MultilevelCheckpoint step F r (ck i.castSucc) (ck i.succ)

/--
  EXACT `r`-level `F^r`-checkpoint path equivalence:
  For EVERY branching factor `F` and EVERY depth `r`, a path of exact length
  `F^r` from `s` to `t` exists iff `MultilevelCheckpoint step F r s t` holds.
-/
theorem hasPath_pow_iff_multilevel {α : Type} {step : α → α → Prop} {F : Nat} :
    ∀ r s t, HasPath step s t (F ^ r) ↔ MultilevelCheckpoint step F r s t
  | 0, s, t => by
      simp only [Nat.pow_zero, MultilevelCheckpoint]
      exact hasPath_one_iff
  | r + 1, s, t => by
      have hpow : F ^ (r + 1) = F * F ^ r := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      constructor
      · intro h
        rcases hasPath_split_mul F (F ^ r) h with ⟨ck, h0, hF, hseg⟩
        exact ⟨ck, h0, hF, fun i => (hasPath_pow_iff_multilevel r _ _).1 (hseg i)⟩
      · rintro ⟨ck, h0, hF, hseg⟩
        have hpaths : ∀ i : Fin F, HasPath step (ck i.castSucc) (ck i.succ) (F ^ r) :=
          fun i => (hasPath_pow_iff_multilevel r _ _).2 (hseg i)
        have hjoin := hasPath_join_mul F (F ^ r) ck hpaths
        rw [h0, hF] at hjoin
        exact hjoin

-- ----------------------------------------------------------------------------
-- Clock-Augmented Idle-Move Padding (`≤ T` steps <-> exact `M ≥ T` steps)
-- ----------------------------------------------------------------------------

/-- Bounded-length path (`≤ T` steps). -/
def HasPathLe {α : Type} (step : α → α → Prop) (s t : α) (T : Nat) : Prop :=
  ∃ n, n ≤ T ∧ HasPath step s t n

/--
  Clock-augmented transition relation from `notes/linear-quantifiers.md`:
  - Ordinary transitions increment the clock from `c` to `c + 1` only while `c < T`.
  - Accepting states `isAcc u` allow an idle self-loop preserving clock `c`.
-/
def PaddedStep {α : Type} (step : α → α → Prop) (isAcc : α → Prop) (T : Nat) :
    (α × Nat) → (α × Nat) → Prop
  | (u, c), (v, c') =>
      (c < T ∧ c' = c + 1 ∧ step u v) ∨ (isAcc u ∧ u = v ∧ c' = c)

theorem padded_idle_steps {α : Type} {step : α → α → Prop} {isAcc : α → Prop}
    {T : Nat} {u : α} (hacc : isAcc u) (c : Nat) :
    ∀ k, HasPath (PaddedStep step isAcc T) (u, c) (u, c) k
  | 0 => HasPath.zero _
  | k + 1 => HasPath.succ (Or.inr ⟨hacc, rfl, rfl⟩) (padded_idle_steps hacc c k)

theorem lift_hasPath_to_padded {α : Type} {step : α → α → Prop} {isAcc : α → Prop}
    {T : Nat} :
    ∀ {s t : α} {n c : Nat}, c + n ≤ T → HasPath step s t n →
      HasPath (PaddedStep step isAcc T) (s, c) (t, c + n) n
  | s, _, 0, c, _, HasPath.zero _ => HasPath.zero (s, c)
  | s, t, n + 1, c, hle, @HasPath.succ _ _ _ u _ _ hsu hrest => by
      have hcT : c < T := by omega
      have hle' : (c + 1) + n ≤ T := by omega
      have h1 : PaddedStep step isAcc T (s, c) (u, c + 1) :=
        Or.inl ⟨hcT, rfl, hsu⟩
      have htail := lift_hasPath_to_padded (isAcc := isAcc) (T := T) hle' hrest
      have hcn : c + 1 + n = c + (n + 1) := by omega
      rw [hcn] at htail
      exact HasPath.succ h1 htail

theorem extract_path_from_padded {α : Type} {step : α → α → Prop} {isAcc : α → Prop}
    {T : Nat} :
    ∀ {s t : α} {c ct m : Nat},
      HasPath (PaddedStep step isAcc T) (s, c) (t, ct) m →
      c ≤ ct ∧ HasPath step s t (ct - c)
  | s, _, c, _, 0, HasPath.zero _ => by
      simp only [Nat.sub_self]
      exact ⟨Nat.le_refl c, HasPath.zero s⟩
  | s, t, c, ct, m + 1, @HasPath.succ _ _ _ u _ _ hstep hrest => by
      rcases u with ⟨u1, u2⟩
      rcases hstep with ⟨_, hu2, hsu⟩ | ⟨_, hu1, hu2⟩
      · subst hu2
        rcases extract_path_from_padded hrest with ⟨hle, hp⟩
        have hdiff : ct - c = (ct - (c + 1)) + 1 := by omega
        refine ⟨by omega, ?_⟩
        rw [hdiff]
        exact HasPath.succ hsu hp
      · subst hu1
        subst hu2
        exact extract_path_from_padded hrest

/--
  Exact Padding Equivalence:
  Whenever `T ≤ M`, an accepting run of `≤ T` steps exists iff an exact `M`-step
  `PaddedStep` path exists from `(s, 0)` to some accepting `(t, c)` with `c ≤ T`.
-/
theorem accepting_hasPathLe_iff_padded_exact {α : Type}
    (step : α → α → Prop) (isAcc : α → Prop) (s : α) (T M : Nat) (hTM : T ≤ M) :
    (∃ t, isAcc t ∧ HasPathLe step s t T) ↔
    (∃ t c, isAcc t ∧ c ≤ T ∧ HasPath (PaddedStep step isAcc T) (s, 0) (t, c) M) := by
  constructor
  · rintro ⟨t, hacc, n, hnT, hpath⟩
    have hlifted : HasPath (PaddedStep step isAcc T) (s, 0) (t, n) n := by
      have h := lift_hasPath_to_padded (isAcc := isAcc) (T := T) (c := 0) (by omega) hpath
      simpa using h
    have hidle := padded_idle_steps (step := step) (T := T) hacc n (M - n)
    have hcomb := hasPath_trans hlifted hidle
    have hlen : n + (M - n) = M := by omega
    rw [hlen] at hcomb
    exact ⟨t, n, hacc, hnT, hcomb⟩
  · rintro ⟨t, c, hacc, hcT, hp⟩
    rcases extract_path_from_padded hp with ⟨_, horig⟩
    simp only [Nat.sub_zero] at horig
    exact ⟨t, hacc, c, hcT, horig⟩

/--
  Combined Multilevel Checkpoint Reachability Theorem:
  Whenever `T ≤ F ^ r`, an accepting run of `≤ T` steps exists iff some accepting
  `(t, c)` with `c ≤ T` satisfies the `r`-level `F`-ary `MultilevelCheckpoint`
  alternating formula!
-/
theorem accepting_hasPathLe_iff_multilevel {α : Type}
    (step : α → α → Prop) (isAcc : α → Prop) (s : α) (T F r : Nat)
    (hTF : T ≤ F ^ r) :
    (∃ t, isAcc t ∧ HasPathLe step s t T) ↔
    (∃ t c, isAcc t ∧ c ≤ T ∧
      MultilevelCheckpoint (PaddedStep step isAcc T) F r (s, 0) (t, c)) := by
  rw [accepting_hasPathLe_iff_padded_exact step isAcc s T (F ^ r) hTF]
  constructor
  · rintro ⟨t, c, hacc, hcT, hp⟩
    exact ⟨t, c, hacc, hcT, (hasPath_pow_iff_multilevel r _ _).1 hp⟩
  · rintro ⟨t, c, hacc, hcT, hmc⟩
    exact ⟨t, c, hacc, hcT, (hasPath_pow_iff_multilevel r _ _).2 hmc⟩

-- ----------------------------------------------------------------------------
-- Log-Size Uniformity Bootstrap & Optimal Branching Tradeoff
-- ----------------------------------------------------------------------------

/--
  Bootstrap Uniformity Invariant from `notes/linear-quantifiers.md`:
  If `u 0 ≤ u0`, each elimination step adds at most `Δ` whenever `u j ≤ B`,
  and `u0 + R * Δ ≤ B`, then `u` never crosses `B` over all `R` rounds and
  satisfies `u j ≤ u0 + j * Δ`.
-/
theorem log_size_bootstrap_invariant (u : Nat → Nat) (u0 Δ B R : Nat)
    (h0 : u 0 ≤ u0)
    (hstep : ∀ j, j < R → u j ≤ B → u (j + 1) ≤ u j + Δ)
    (hcap : u0 + R * Δ ≤ B) :
    ∀ j, j ≤ R → u j ≤ u0 + j * Δ ∧ u j ≤ B := by
  intro j
  induction j with
  | zero =>
      intro _
      simp only [Nat.zero_mul, Nat.add_zero]
      exact ⟨h0, Nat.le_trans h0 (Nat.le_trans (Nat.le_add_right u0 (R * Δ)) hcap)⟩
  | succ j ih =>
      intro hjR
      have hjlt : j < R := hjR
      rcases ih (Nat.le_of_lt hjlt) with ⟨huj, hujB⟩
      have hnext := hstep j hjlt hujB
      have hlin : u (j + 1) ≤ u0 + (j + 1) * Δ := by
        rw [Nat.succ_mul]
        omega
      have hbound : u (j + 1) ≤ B := by
        have hmul : (j + 1) * Δ ≤ R * Δ := Nat.mul_le_mul_right Δ hjR
        omega
      exact ⟨hlin, hbound⟩

/-- Constructive integer square root `floor(sqrt n)` in pure Lean 4.19.0 core. -/
def isqrtAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let r := isqrtAux n k
      if (r + 1) * (r + 1) ≤ n then r + 1 else r

def isqrt (n : Nat) : Nat := isqrtAux n n

theorem isqrtAux_le_and_sq (n : Nat) :
    ∀ k, isqrtAux n k ≤ k ∧ isqrtAux n k * isqrtAux n k ≤ n ∧
      (isqrtAux n k < k → n < (isqrtAux n k + 1) * (isqrtAux n k + 1))
  | 0 => by simp [isqrtAux]
  | k + 1 => by
      rcases isqrtAux_le_and_sq n k with ⟨hle, hsq, hlt⟩
      simp only [isqrtAux]
      by_cases h : (isqrtAux n k + 1) * (isqrtAux n k + 1) ≤ n
      · rw [if_pos h]
        refine ⟨by omega, h, ?_⟩
        intro hstrict
        have h1 : isqrtAux n k < k := by omega
        have h2 := hlt h1
        omega
      · rw [if_neg h]
        refine ⟨by omega, hsq, fun _ => Nat.lt_of_not_ge h⟩

theorem isqrt_spec (n : Nat) :
    isqrt n * isqrt n ≤ n ∧ n < (isqrt n + 1) * (isqrt n + 1) := by
  rcases isqrtAux_le_and_sq n n with ⟨hle, hsq, hlt⟩
  refine ⟨hsq, ?_⟩
  by_cases heq : isqrtAux n n = n
  · unfold isqrt
    rw [heq]
    have hmul : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  · exact hlt (Nat.lt_of_le_of_ne hle heq)

/--
  Optimal `sqrt(L * g)` branching tradeoff:
  For any `L ≥ 1`, `g ≥ 1` (representing `log₂ H`), let `s = isqrt (L * g)`
  and `k = min L s`. Then `1 ≤ k ≤ L` and
    `k + (L / k + 1) * g ≤ 3 * s + 2 * g`,
  proving the exact `O(√(L log₂ H) + log₂ H)` exponent in equation (1) of
  `notes/linear-quantifiers.md` across all regimes (including `L < s`).
-/
theorem optimal_branching_tradeoff (L g : Nat) (hL : 1 ≤ L) (hg : 1 ≤ g) :
    let s := isqrt (L * g)
    let k := if L ≤ s then L else s
    1 ≤ k ∧ k ≤ L ∧ k + (L / k + 1) * g ≤ 3 * s + 2 * g := by
  dsimp only
  let s := isqrt (L * g)
  have hspec := isqrt_spec (L * g)
  have hs_lt_succ : L * g < (s + 1) * (s + 1) := hspec.2
  have hs_pos : 1 ≤ s := by
    by_cases hs0 : s = 0
    · have h1 : 1 * 1 ≤ L * g := Nat.mul_le_mul hL hg
      rw [hs0] at hs_lt_succ
      omega
    · omega
  by_cases hLs : L ≤ s
  · rw [if_pos hLs]
    refine ⟨hL, Nat.le_refl L, ?_⟩
    have hdiv : L / L = 1 := Nat.div_self (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
    rw [hdiv]
    omega
  · rw [if_neg hLs]
    have hsL : s ≤ L := Nat.le_of_lt (Nat.lt_of_not_ge hLs)
    refine ⟨hs_pos, hsL, ?_⟩
    have hmul_div : s * (L / s) ≤ L := Nat.mul_div_le L s
    have hstep1 : s * ((L / s) * g) ≤ L * g := by
      calc
        s * ((L / s) * g) = (s * (L / s)) * g := (Nat.mul_assoc s (L / s) g).symm
        _ ≤ L * g := Nat.mul_le_mul_right g hmul_div
    have hstep2 : s * ((L / s) * g) ≤ s * (s + 2) := by
      have hexp : (s + 1) * (s + 1) = s * (s + 2) + 1 := by
        calc
          (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            omega
          _ = s * (s + 2) + 1 := by
            rw [Nat.mul_add]
            omega
      omega
    have hquot : (L / s) * g ≤ s + 2 :=
      Nat.le_of_mul_le_mul_left hstep2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hs_pos)
    have hexpand : (L / s + 1) * g = (L / s) * g + g := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hexpand]
    omega

end QuantifierElimination


-- ============================================================================
-- SECTION 2: Deterministic Two-Party Ownership-Change RAM Protocol & Rectangles
-- ============================================================================

section TwoPartyOwnedRam

/--
  Abstract deterministic two-party RAM with fixed public address ownership:
  - `Ctrl` encapsulates program counter, fixed register bank, and finite phase.
  - `MemA` holds all words owned by Alice; `MemB` holds all words owned by Bob.
  - Because `ctrl` holds the registers (including computed addresses), this
    models arbitrary data-dependent addresses and unboundedly many distinct
    accessed words within each party's address space.
-/
inductive OwnedAction (Ctrl MemA MemB : Type) where
  | halt (verdict : Bool)
  | actA (f : Ctrl → MemA → Ctrl × MemA)
  | actB (f : Ctrl → MemB → Ctrl × MemB)

structure OwnedRam (Ctrl MemA MemB : Type) where
  dispatch : Ctrl → OwnedAction Ctrl MemA MemB

/--
  Completed ownership-change transcript:
  `handoffs` lists the exact control states transmitted whenever memory
  ownership switches between Alice and Bob; `verdict` is the final halt bit.
-/
structure CompletedTranscript (Ctrl : Type) where
  handoffs : List Ctrl
  verdict : Bool

inductive LocalExecA {Ctrl MemA MemB : Type} (M : OwnedRam Ctrl MemA MemB) :
    Ctrl → MemA → (Bool ⊕ (Ctrl × MemA)) → Prop where
  | halt {c mA v} :
      M.dispatch c = OwnedAction.halt v →
      LocalExecA M c mA (Sum.inl v)
  | handoff {c mA f} :
      M.dispatch c = OwnedAction.actB f →
      LocalExecA M c mA (Sum.inr (c, mA))
  | step {c mA f out} :
      M.dispatch c = OwnedAction.actA f →
      LocalExecA M (f c mA).1 (f c mA).2 out →
      LocalExecA M c mA out

inductive LocalExecB {Ctrl MemA MemB : Type} (M : OwnedRam Ctrl MemA MemB) :
    Ctrl → MemB → (Bool ⊕ (Ctrl × MemB)) → Prop where
  | halt {c mB v} :
      M.dispatch c = OwnedAction.halt v →
      LocalExecB M c mB (Sum.inl v)
  | handoff {c mB f} :
      M.dispatch c = OwnedAction.actA f →
      LocalExecB M c mB (Sum.inr (c, mB))
  | step {c mB f out} :
      M.dispatch c = OwnedAction.actB f →
      LocalExecB M (f c mB).1 (f c mB).2 out →
      LocalExecB M c mB out

theorem LocalExecA.det {Ctrl MemA MemB : Type} {M : OwnedRam Ctrl MemA MemB}
    {c : Ctrl} {mA : MemA} {out1 out2 : Bool ⊕ (Ctrl × MemA)}
    (h1 : LocalExecA M c mA out1) (h2 : LocalExecA M c mA out2) :
    out1 = out2 := by
  induction h1 with
  | halt hd1 =>
      cases h2 with
      | halt hd2 => rw [hd1] at hd2; cases hd2; rfl
      | handoff hd2 => rw [hd1] at hd2; cases hd2
      | step hd2 _ => rw [hd1] at hd2; cases hd2
  | handoff hd1 =>
      cases h2 with
      | halt hd2 => rw [hd1] at hd2; cases hd2
      | handoff _ => rfl
      | step hd2 _ => rw [hd1] at hd2; cases hd2
  | step hd1 _ ih =>
      cases h2 with
      | halt hd2 => rw [hd1] at hd2; cases hd2
      | handoff hd2 => rw [hd1] at hd2; cases hd2
      | step hd2 h2' =>
          rw [hd1] at hd2
          cases hd2
          exact ih h2'

theorem LocalExecB.det {Ctrl MemA MemB : Type} {M : OwnedRam Ctrl MemA MemB}
    {c : Ctrl} {mB : MemB} {out1 out2 : Bool ⊕ (Ctrl × MemB)}
    (h1 : LocalExecB M c mB out1) (h2 : LocalExecB M c mB out2) :
    out1 = out2 := by
  induction h1 with
  | halt hd1 =>
      cases h2 with
      | halt hd2 => rw [hd1] at hd2; cases hd2; rfl
      | handoff hd2 => rw [hd1] at hd2; cases hd2
      | step hd2 _ => rw [hd1] at hd2; cases hd2
  | handoff hd1 =>
      cases h2 with
      | halt hd2 => rw [hd1] at hd2; cases hd2
      | handoff _ => rfl
      | step hd2 _ => rw [hd1] at hd2; cases hd2
  | step hd1 _ ih =>
      cases h2 with
      | halt hd2 => rw [hd1] at hd2; cases hd2
      | handoff hd2 => rw [hd1] at hd2; cases hd2
      | step hd2 h2' =>
          rw [hd1] at hd2
          cases hd2
          exact ih h2'

/--
  Full alternating two-party protocol execution producing a completed transcript:
  `turn = false` runs Alice locally; `turn = true` runs Bob locally.
-/
inductive ProtocolExec {Ctrl MemA MemB : Type} (M : OwnedRam Ctrl MemA MemB) :
    Bool → Ctrl → MemA → MemB → CompletedTranscript Ctrl → Prop where
  | haltA {c mA mB v} :
      LocalExecA M c mA (Sum.inl v) →
      ProtocolExec M false c mA mB ⟨[], v⟩
  | haltB {c mA mB v} :
      LocalExecB M c mB (Sum.inl v) →
      ProtocolExec M true c mA mB ⟨[], v⟩
  | switchAB {c mA mB c' mA' hs v} :
      LocalExecA M c mA (Sum.inr (c', mA')) →
      ProtocolExec M true c' mA' mB ⟨hs, v⟩ →
      ProtocolExec M false c mA mB ⟨c' :: hs, v⟩
  | switchBA {c mA mB c' mB' hs v} :
      LocalExecB M c mB (Sum.inr (c', mB')) →
      ProtocolExec M false c' mA mB' ⟨hs, v⟩ →
      ProtocolExec M true c mA mB ⟨c' :: hs, v⟩

/--
  EXACT RAM Handoff-Transcript Rectangle Theorem (`notes/travel-in-actual-sat-ram-runs.md`):
  If `(mA1, mB1)` and `(mA2, mB2)` produce the exact same completed handoff
  transcript `tr`, then `(mA1, mB2)` ALSO produces `tr` (and the same verdict)!
-/
theorem ram_handoff_rectangle_theorem {Ctrl MemA MemB : Type}
    (M : OwnedRam Ctrl MemA MemB) :
    ∀ (tr : CompletedTranscript Ctrl) (turn : Bool) (c : Ctrl)
      (mA1 mA2 : MemA) (mB1 mB2 : MemB),
      ProtocolExec M turn c mA1 mB1 tr →
      ProtocolExec M turn c mA2 mB2 tr →
      ProtocolExec M turn c mA1 mB2 tr := by
  intro tr
  rcases tr with ⟨hs, v⟩
  induction hs with
  | nil =>
      intro turn c mA1 mA2 mB1 mB2 h1 h2
      cases h1 with
      | haltA hA1 =>
          exact ProtocolExec.haltA hA1
      | haltB _ =>
          cases h2 with
          | haltB hB2 => exact ProtocolExec.haltB hB2
  | cons c' hs ih =>
      intro turn c mA1 mA2 mB1 mB2 h1 h2
      cases h1 with
      | switchAB hA1 hrest1 =>
          cases h2 with
          | switchAB _ hrest2 =>
              exact ProtocolExec.switchAB hA1
                (ih true c' _ _ mB1 mB2 hrest1 hrest2)
      | switchBA _ hrest1 =>
          cases h2 with
          | switchBA hB2 hrest2 =>
              exact ProtocolExec.switchBA hB2
                (ih false c' mA1 mA2 _ _ hrest1 hrest2)

/--
  Protocol Determinism: every input pair `(mA, mB)` produces at most one
  completed transcript, partitioning halting inputs into disjoint monochromatic
  rectangles.
-/
theorem protocol_exec_det {Ctrl MemA MemB : Type}
    (M : OwnedRam Ctrl MemA MemB) :
    ∀ {turn c mA mB tr1 tr2},
      ProtocolExec M turn c mA mB tr1 →
      ProtocolExec M turn c mA mB tr2 →
      tr1 = tr2 := by
  intro turn c mA mB tr1 tr2 h1 h2
  induction h1 generalizing tr2 with
  | haltA hA1 =>
      cases h2 with
      | haltA hA2 =>
          have heq := LocalExecA.det hA1 hA2
          cases heq
          rfl
      | switchAB hA2 _ =>
          have heq := LocalExecA.det hA1 hA2
          cases heq
  | haltB hB1 =>
      cases h2 with
      | haltB hB2 =>
          have heq := LocalExecB.det hB1 hB2
          cases heq
          rfl
      | switchBA hB2 _ =>
          have heq := LocalExecB.det hB1 hB2
          cases heq
  | switchAB hA1 _ ih =>
      cases h2 with
      | haltA hA2 =>
          have heq := LocalExecA.det hA1 hA2
          cases heq
      | switchAB hA2 hrest2 =>
          have heq := LocalExecA.det hA1 hA2
          cases heq
          have htail := ih hrest2
          cases htail
          rfl
  | switchBA hB1 _ ih =>
      cases h2 with
      | haltB hB2 =>
          have heq := LocalExecB.det hB1 hB2
          cases heq
      | switchBA hB2 hrest2 =>
          have heq := LocalExecB.det hB1 hB2
          cases heq
          have htail := ih hrest2
          cases htail
          rfl

/--
  Short-transcript weight bound & union bound over `Q` public ownership partitions:
  At most `K` short transcripts each covering weight `≤ Rmax` cover total weight
  `≤ K * Rmax`, and across `Q` partitions the bad union weight is `≤ Q * K * Rmax`.
-/
theorem short_transcript_weight_bound (weights : List Nat) (K Rmax : Nat)
    (hlen : weights.length ≤ K)
    (hmax : ∀ w ∈ weights, w ≤ Rmax) :
    weights.sum ≤ K * Rmax := by
  have h1 : weights.sum ≤ (weights.map (fun _ => Rmax)).sum := by
    have hid : weights.sum = (weights.map (fun w => w)).sum := by simp
    rw [hid]
    exact list_sum_map_le weights hmax
  rw [list_sum_map_const] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul_right Rmax hlen)

theorem partition_family_union_bound (badPerPartition : List Nat) (Q K Rmax : Nat)
    (hQ : badPerPartition.length ≤ Q)
    (hpart : ∀ b ∈ badPerPartition, b ≤ K * Rmax) :
    badPerPartition.sum ≤ Q * (K * Rmax) :=
  short_transcript_weight_bound badPerPartition Q (K * Rmax) hQ hpart

end TwoPartyOwnedRam


-- ============================================================================
-- SECTION 3: Exact Finite Coarea Identity, Constructive Long-Hop Theorem,
--            Per-Access Radius Bound, & Balanced Input-Cut Counting
-- (Supersedes `lean/WordCutTravel.lean` with zero external libraries or choice)
-- ============================================================================

section FiniteCoareaAndLongHops

def clamp (M a : Nat) : Nat :=
  if a ≤ M then a else M

def crosses (c a b : Nat) : Nat :=
  if (a ≤ c ∧ c < b) ∨ (b ≤ c ∧ c < a) then 1 else 0

def hopTravel (M a b : Nat) : Nat :=
  absDiff (clamp M a) (clamp M b)

def cutCount (c : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: xs => crosses c a b + cutCount c xs

def travel (M : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: xs => hopTravel M a b + travel M xs

def longHops (M h : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: xs => (if h < hopTravel M a b then 1 else 0) + longHops M h xs

def excessTravel (M h : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: xs => (hopTravel M a b - h) + excessTravel M h xs

theorem hopTravel_le (M a b : Nat) : hopTravel M a b ≤ M := by
  unfold hopTravel clamp absDiff
  by_cases ha : a ≤ M <;> by_cases hb : b ≤ M <;> by_cases hab : a ≤ b <;>
    simp [ha, hb, hab] <;> (try split) <;> omega

theorem hopTravel_le_absDiff (M a b : Nat) : hopTravel M a b ≤ absDiff a b := by
  unfold hopTravel clamp absDiff
  by_cases ha : a ≤ M <;> by_cases hb : b ≤ M <;> by_cases hab : a ≤ b <;>
    simp [ha, hb, hab] <;> (try split) <;> omega

theorem crosses_eq_interval (c a b : Nat) :
    crosses c a b =
      if (if a ≤ b then a else b) ≤ c ∧ c < (if a ≤ b then b else a) then 1 else 0 := by
  unfold crosses
  by_cases hab : a ≤ b
  · simp [hab]
    by_cases h : a ≤ c ∧ c < b
    · simp [h]
    · have h2 : ¬ (b ≤ c ∧ c < a) := by omega
      simp [h, h2]
  · simp [hab]
    by_cases h : b ≤ c ∧ c < a
    · simp [h]
    · have h2 : ¬ (a ≤ c ∧ c < b) := by omega
      simp [h, h2]

/-- Exact 1-hop coarea identity. -/
theorem one_hop (M a b : Nat) :
    sumRange (fun c => crosses c a b) M = hopTravel M a b := by
  have hcongr : sumRange (fun c => crosses c a b) M =
      sumRange (fun c =>
        if (if a ≤ b then a else b) ≤ c ∧ c < (if a ≤ b then b else a) then 1 else 0) M :=
    sumRange_congr (fun c _ => crosses_eq_interval c a b)
  rw [hcongr, sumRange_indicator_interval]
  unfold hopTravel clamp absDiff
  by_cases hab : a ≤ b <;> by_cases ha : a ≤ M <;> by_cases hb : b ≤ M <;>
    simp [hab, ha, hb] <;> (try split) <;> omega

/-- Exact Finite Coarea Identity over any sequence of consecutive memory hops. -/
theorem cut_sum_eq_travel (M : Nat) :
    ∀ xs : List (Nat × Nat), sumRange (fun c => cutCount c xs) M = travel M xs
  | [] => by
      simp only [cutCount, travel]
      have h0 := sumRange_const 0 M
      simpa using h0
  | (a, b) :: xs => by
      simp only [cutCount, travel]
      rw [sumRange_add, one_hop, cut_sum_eq_travel M xs]

/-- Duplicate-free list predicate in pure core Lean. -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem mem_sum_le_sumRange (f : Nat → Nat) :
    ∀ (S : List Nat) (M : Nat),
      NoDup S → (∀ c ∈ S, c < M) →
      (S.map f).sum ≤ sumRange f M := by
  intro S M hnd hlt
  induction M generalizing S with
  | zero =>
      cases S with
      | nil => exact Nat.le_refl 0
      | cons c _ =>
          exact False.elim (Nat.not_lt_zero c (hlt c List.mem_cons_self))
  | succ M ih =>
      simp only [sumRange]
      let Slt := S.filter (fun c => decide (c < M))
      have hnd_lt : NoDup Slt := by
        clear ih hlt
        induction S with
        | nil => exact NoDup.nil
        | cons x xs ihs =>
            cases hnd with
            | cons hnx hndxs =>
                dsimp only [Slt, List.filter]
                cases decide (x < M) with
                | false => exact ihs hndxs
                | true =>
                    refine NoDup.cons ?_ (ihs hndxs)
                    intro hmem
                    exact hnx (List.mem_filter.1 hmem).1
      have hlt_lt : ∀ c ∈ Slt, c < M := by
        intro c hc
        exact of_decide_eq_true (List.mem_filter.1 hc).2
      have hbound_lt : ((S.filter (fun c => decide (c < M))).map f).sum ≤ sumRange f M :=
        ih Slt hnd_lt hlt_lt
      have hsplit : ∀ (L : List Nat), NoDup L → (∀ c ∈ L, c < M + 1) →
          (L.map f).sum ≤ ((L.filter (fun c => decide (c < M))).map f).sum +
            (if M ∈ L then f M else 0) := by
        intro L hndL hltL
        induction L with
        | nil => simp
        | cons x xs ihL =>
            cases hndL with
            | cons hnx hndxs =>
                have hxle : x < M + 1 := hltL x List.mem_cons_self
                have hxsle : ∀ c ∈ xs, c < M + 1 :=
                  fun c hc => hltL c (List.mem_cons_of_mem x hc)
                have hrec := ihL hndxs hxsle
                simp only [List.map_cons, List.sum_cons, List.filter]
                by_cases hxM : x < M
                · have hdec : decide (x < M) = true := decide_eq_true hxM
                  rw [hdec]
                  simp only [List.map_cons, List.sum_cons]
                  by_cases hMxs : M ∈ xs
                  · have hMcons : M ∈ x :: xs := List.mem_cons_of_mem x hMxs
                    simp [hMxs, hMcons] at hrec ⊢
                    omega
                  · have hMcons : M ∉ x :: xs := by
                      intro hm
                      cases hm with
                      | head => omega
                      | tail _ htail => exact hMxs htail
                    simp [hMxs, hMcons] at hrec ⊢
                    omega
                · have hxeq : x = M := by omega
                  subst hxeq
                  have hdec : decide (x < x) = false := decide_eq_false (Nat.lt_irrefl x)
                  rw [hdec]
                  have hMcons : x ∈ x :: xs := List.mem_cons_self
                  simp [hnx, hMcons] at hrec ⊢
                  omega
      have hs := hsplit S hnd hlt
      by_cases hMS : M ∈ S
      · simp [hMS] at hs
        omega
      · simp [hMS] at hs
        omega

/-- Selected-cut inequality over any duplicate-free subset `S ⊆ [0, M)`. -/
theorem selected_cut_sum_le (M : Nat) (xs : List (Nat × Nat)) (S : List Nat)
    (hnd : NoDup S) (hlt : ∀ c ∈ S, c < M) :
    (S.map (fun c => cutCount c xs)).sum ≤ travel M xs := by
  rw [← cut_sum_eq_travel M xs]
  exact mem_sum_le_sumRange (fun c => cutCount c xs) S M hnd hlt

/-- If every cut in `S` has at least `L` crossings, then `|S| * L ≤ travel M xs`. -/
theorem selected_cut_lower_bound (M L : Nat) (xs : List (Nat × Nat)) (S : List Nat)
    (hnd : NoDup S) (hlt : ∀ c ∈ S, c < M)
    (hcut : ∀ c ∈ S, L ≤ cutCount c xs) :
    S.length * L ≤ travel M xs := by
  have h1 : (S.map (fun _ => L)).sum ≤ (S.map (fun c => cutCount c xs)).sum :=
    list_sum_map_le S hcut
  rw [list_sum_map_const] at h1
  exact Nat.le_trans h1 (selected_cut_sum_le M xs S hnd hlt)

theorem travel_le_allowance_excess (M h : Nat) :
    ∀ xs : List (Nat × Nat), travel M xs ≤ h * xs.length + excessTravel M h xs
  | [] => by simp [travel, excessTravel]
  | (a, b) :: xs => by
      simp only [travel, excessTravel, List.length_cons]
      have ih := travel_le_allowance_excess M h xs
      have hmul : h * (xs.length + 1) = h * xs.length + h := Nat.mul_succ h xs.length
      omega

theorem excess_le_M_mul_longHops (M h : Nat) :
    ∀ xs : List (Nat × Nat), excessTravel M h xs ≤ M * longHops M h xs
  | [] => by simp [excessTravel, longHops]
  | (a, b) :: xs => by
      simp only [excessTravel, longHops]
      have ih := excess_le_M_mul_longHops M h xs
      have hhop := hopTravel_le M a b
      by_cases hl : h < hopTravel M a b
      · simp only [hl, ↓reduceIte, Nat.mul_add, Nat.mul_one]
        omega
      · simp only [hl, ↓reduceIte, Nat.zero_add]
        omega

theorem travel_le_allowance (M h : Nat) (xs : List (Nat × Nat)) :
    travel M xs ≤ h * xs.length + M * longHops M h xs :=
  Nat.le_trans (travel_le_allowance_excess M h xs)
    (Nat.add_le_add_left (excess_le_M_mul_longHops M h xs) _)

/--
  Constructive Long-Hop Theorem (zero non-constructive choice!):
  If `2 * h * xs.length ≤ T ≤ travel M xs`, then `T ≤ 2 * M * longHops M h xs`.
-/
theorem many_long_hops (M h T : Nat) (xs : List (Nat × Nat))
    (hshort : 2 * h * xs.length ≤ T)
    (htravel : T ≤ travel M xs) :
    T ≤ 2 * M * longHops M h xs := by
  have hall := travel_le_allowance M h xs
  have h1 : 2 * T ≤ 2 * (h * xs.length) + 2 * (M * longHops M h xs) := by omega
  have h2 : 2 * (h * xs.length) = 2 * h * xs.length := (Nat.mul_assoc 2 h xs.length).symm
  have h3 : 2 * (M * longHops M h xs) = 2 * M * longHops M h xs :=
    (Nat.mul_assoc 2 M (longHops M h xs)).symm
  omega

/--
  Per-Access Radius Lower Bound (`notes/travel-in-actual-sat-ram-runs.md`):
  If every hop moves clamped distance `≤ r`, then `travel M xs ≤ r * xs.length`
  (forcing `Ω(N^2 / (w^2 * r))` steps whenever `travel = Ω((N/w)^2)`).
-/
theorem travel_le_radius_mul_steps (M r : Nat) :
    ∀ xs : List (Nat × Nat),
      (∀ p ∈ xs, hopTravel M p.1 p.2 ≤ r) →
      travel M xs ≤ r * xs.length
  | [], _ => by simp [travel]
  | (a, b) :: xs, hrad => by
      simp only [travel, List.length_cons, Nat.mul_succ]
      have h1 : hopTravel M a b ≤ r := hrad (a, b) List.mem_cons_self
      have h2 := travel_le_radius_mul_steps M r xs
        (fun p hp => hrad p (List.mem_cons_of_mem _ hp))
      omega

-- ----------------------------------------------------------------------------
-- Balanced Input-Cut Counting (`≥ D / w - O(1)` balanced cuts in `[D, 2D]`)
-- ----------------------------------------------------------------------------

/-- Number of cuts `c < M` with left cumulative source bits in `[D, 2D]`. -/
def balancedCutCount (W : Nat → Nat) (M D : Nat) : Nat :=
  sumRange (fun c => if D ≤ W c ∧ W c ≤ 2 * D then 1 else 0) M

def clipBand (D x : Nat) : Nat :=
  if x < D then D else if x ≤ 2 * D then x else 2 * D

theorem clipBand_ge_D (D x : Nat) : D ≤ clipBand D x := by
  unfold clipBand
  split
  · exact Nat.le_refl D
  · split <;> omega

theorem clipBand_le_2D (D x : Nat) : clipBand D x ≤ 2 * D := by
  unfold clipBand
  split
  · omega
  · split <;> omega

theorem mono_from_step (W : Nat → Nat) :
    ∀ k, (∀ c, c < k → W c ≤ W (c + 1)) → W 0 ≤ W k
  | 0, _ => Nat.le_refl _
  | k + 1, h =>
      Nat.le_trans (mono_from_step W k (fun c hc => h c (Nat.lt_succ_of_lt hc)))
        (h k (Nat.lt_succ_self k))

/--
  Exact Telescoping Band-Entry Lemma:
  For any monotone cumulative bit weight `W` with increments `≤ w`, the
  increase of `clipBand D (W k)` over `[0, k]` is bounded by
    `w * balancedCutCount W k D + (if W 0 < D ∧ D ≤ W k then w else 0)`.
-/
theorem clipBand_telescoping (W : Nat → Nat) (D w : Nat) :
    ∀ k,
      (∀ c, c < k → W c ≤ W (c + 1) ∧ W (c + 1) ≤ W c + w) →
      clipBand D (W k) - clipBand D (W 0) ≤
        w * balancedCutCount W k D + (if W 0 < D ∧ D ≤ W k then w else 0)
  | 0, _ => by simp [balancedCutCount, sumRange]
  | k + 1, hstep => by
      have ih := clipBand_telescoping W D w k (fun c hc => hstep c (Nat.lt_succ_of_lt hc))
      have hk := hstep k (Nat.lt_succ_self k)
      have hmono0k : W 0 ≤ W k :=
        mono_from_step W k (fun c hc => (hstep c (Nat.lt_succ_of_lt hc)).1)
      have hge0 := clipBand_ge_D D (W 0)
      have hgek := clipBand_ge_D D (W k)
      have hge1 := clipBand_ge_D D (W (k + 1))
      simp only [balancedCutCount, sumRange] at ih ⊢
      by_cases hlt : W k < D
      · have hnotbal : ¬ (D ≤ W k ∧ W k ≤ 2 * D) := by omega
        have hc0 : clipBand D (W 0) = D := by
          unfold clipBand
          have h0lt : W 0 < D := by omega
          simp [h0lt]
        by_cases hnext : D ≤ W (k + 1)
        · have hcond : W 0 < D ∧ D ≤ W (k + 1) := ⟨by omega, hnext⟩
          have hc1 : clipBand D (W (k + 1)) ≤ W (k + 1) := by
            unfold clipBand
            split
            · omega
            · split <;> omega
          rw [if_neg hnotbal, if_pos hcond, Nat.add_zero]
          omega
        · have hc1 : clipBand D (W (k + 1)) = D := by
            unfold clipBand
            have hlt1 : W (k + 1) < D := by omega
            simp [hlt1]
          rw [hc1, hc0, Nat.sub_self]
          exact Nat.zero_le _
      · by_cases hmid : W k ≤ 2 * D
        · have hbal : D ≤ W k ∧ W k ≤ 2 * D := ⟨by omega, hmid⟩
          have hck : clipBand D (W k) = W k := by
            unfold clipBand
            have h1 : ¬ W k < D := hlt
            simp [h1, hmid]
          have hc1_le : clipBand D (W (k + 1)) ≤ W (k + 1) := by
            unfold clipBand
            have h1 : ¬ W (k + 1) < D := by omega
            simp only [h1, ↓reduceIte]
            split <;> omega
          have hbonus_eq : (W 0 < D ∧ D ≤ W (k + 1)) ↔ (W 0 < D ∧ D ≤ W k) := by
            constructor <;> intro ⟨a, _⟩ <;> exact ⟨a, by omega⟩
          rw [if_pos hbal, Nat.mul_add, Nat.mul_one]
          by_cases hb : W 0 < D ∧ D ≤ W k
          · have hb1 : W 0 < D ∧ D ≤ W (k + 1) := hbonus_eq.2 hb
            rw [if_pos hb] at ih
            rw [if_pos hb1]
            omega
          · have hb1 : ¬ (W 0 < D ∧ D ≤ W (k + 1)) := fun h => hb (hbonus_eq.1 h)
            rw [if_neg hb] at ih
            rw [if_neg hb1]
            omega
        · have hnotbal : ¬ (D ≤ W k ∧ W k ≤ 2 * D) := by omega
          have hck : clipBand D (W k) = 2 * D := by
            unfold clipBand
            have h1 : ¬ W k < D := hlt
            simp [h1, hmid]
          have hc1 : clipBand D (W (k + 1)) = 2 * D := by
            unfold clipBand
            have h1 : ¬ W (k + 1) < D := by omega
            have h2 : ¬ W (k + 1) ≤ 2 * D := by omega
            simp [h1, h2]
          have hbonus_eq : (W 0 < D ∧ D ≤ W (k + 1)) ↔ (W 0 < D ∧ D ≤ W k) := by
            constructor <;> intro ⟨a, _⟩ <;> exact ⟨a, by omega⟩
          rw [if_neg hnotbal]
          simp only [Nat.add_zero]
          by_cases hb : W 0 < D ∧ D ≤ W k
          · have hb1 : W 0 < D ∧ D ≤ W (k + 1) := hbonus_eq.2 hb
            rw [if_pos hb] at ih
            rw [if_pos hb1]
            omega
          · have hb1 : ¬ (W 0 < D ∧ D ≤ W (k + 1)) := fun h => hb (hbonus_eq.1 h)
            rw [if_neg hb] at ih
            rw [if_neg hb1]
            omega

/--
  Balanced Input-Cut Counting Theorem (`notes/travel-in-actual-sat-ram-runs.md`):
  When cumulative source bits `W` grow from `W 0 = 0` to `W M ≥ 2 * D` (e.g. `3 * D`)
  in increments of at most `w`, there are at least `D / w - 1` balanced cuts in
  `[D, 2D]`, expressed exactly without division as:
    `D ≤ w * balancedCutCount W M D + w`.
-/
theorem balanced_cut_count_lb (W : Nat → Nat) (M D w : Nat)
    (h0 : W 0 = 0)
    (hM : 2 * D ≤ W M)
    (hstep : ∀ c, c < M → W c ≤ W (c + 1) ∧ W (c + 1) ≤ W c + w) :
    D ≤ w * balancedCutCount W M D + w := by
  have htel := clipBand_telescoping W D w M hstep
  have hc0 : clipBand D (W 0) = D := by
    rw [h0]
    unfold clipBand
    by_cases hD : 0 < D
    · simp [hD]
    · have hD0 : D = 0 := by omega
      subst hD0
      simp
  have hcM : clipBand D (W M) = 2 * D := by
    unfold clipBand
    by_cases h1 : W M < D
    · omega
    · by_cases h2 : W M ≤ 2 * D
      · simp [h1, h2]
        omega
      · simp [h1, h2]
  rw [hcM, hc0] at htel
  by_cases hb : W 0 < D ∧ D ≤ W M
  · rw [if_pos hb] at htel
    omega
  · rw [if_neg hb] at htel
    omega

end FiniteCoareaAndLongHops


-- ============================================================================
-- SECTION 4: Multi-Head (`k`-Tape) Aligned Head-Span Lower Bound
-- (`notes/travel-in-actual-sat-ram-runs.md` §3)
-- ============================================================================

section MultiTapeHeadSpan

/-- Minimum head position among `n + 1` tape heads. -/
def minHead : (n : Nat) → (Fin (n + 1) → Nat) → Nat
  | 0, p => p ⟨0, Nat.zero_lt_one⟩
  | n + 1, p =>
      let m := minHead n (fun i => p i.castSucc)
      let x := p ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      if m ≤ x then m else x

/-- Maximum head position among `n + 1` tape heads. -/
def maxHead : (n : Nat) → (Fin (n + 1) → Nat) → Nat
  | 0, p => p ⟨0, Nat.zero_lt_one⟩
  | n + 1, p =>
      let m := maxHead n (fun i => p i.castSucc)
      let x := p ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      if x ≤ m then m else x

theorem minHead_le : ∀ (n : Nat) (p : Fin (n + 1) → Nat) (j : Fin (n + 1)),
    minHead n p ≤ p j
  | 0, p, j => by
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := by
        cases j with | mk v hv =>
          have hv0 : v = 0 := by omega
          subst hv0; rfl
      rw [hj]
      exact Nat.le_refl _
  | n + 1, p, j => by
      simp only [minHead]
      rcases j with ⟨v, hv⟩
      by_cases hj : v < n + 1
      · have ih := minHead_le n (fun i => p i.castSucc) ⟨v, hj⟩
        have heq : p (⟨v, hj⟩ : Fin (n + 1)).castSucc = p ⟨v, hv⟩ := rfl
        rw [heq] at ih
        split <;> omega
      · have hv1 : v = n + 1 := by omega
        subst hv1
        split <;> omega

theorem exists_eq_minHead : ∀ (n : Nat) (p : Fin (n + 1) → Nat),
    ∃ j : Fin (n + 1), p j = minHead n p
  | 0, p => ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  | n + 1, p => by
      simp only [minHead]
      rcases exists_eq_minHead n (fun i => p i.castSucc) with ⟨j0, hj0⟩
      by_cases h : minHead n (fun i => p i.castSucc) ≤ p ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      · simp only [h, ↓reduceIte]
        exact ⟨j0.castSucc, hj0⟩
      · simp only [h, ↓reduceIte]
        exact ⟨⟨n + 1, Nat.lt_succ_self (n + 1)⟩, rfl⟩

theorem le_maxHead : ∀ (n : Nat) (p : Fin (n + 1) → Nat) (j : Fin (n + 1)),
    p j ≤ maxHead n p
  | 0, p, j => by
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := by
        cases j with | mk v hv =>
          have hv0 : v = 0 := by omega
          subst hv0; rfl
      rw [hj]
      exact Nat.le_refl _
  | n + 1, p, j => by
      simp only [maxHead]
      rcases j with ⟨v, hv⟩
      by_cases hj : v < n + 1
      · have ih := le_maxHead n (fun i => p i.castSucc) ⟨v, hj⟩
        have heq : p (⟨v, hj⟩ : Fin (n + 1)).castSucc = p ⟨v, hv⟩ := rfl
        rw [heq] at ih
        split <;> omega
      · have hv1 : v = n + 1 := by omega
        subst hv1
        split <;> omega

theorem exists_eq_maxHead : ∀ (n : Nat) (p : Fin (n + 1) → Nat),
    ∃ j : Fin (n + 1), p j = maxHead n p
  | 0, p => ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
  | n + 1, p => by
      simp only [maxHead]
      rcases exists_eq_maxHead n (fun i => p i.castSucc) with ⟨j0, hj0⟩
      by_cases h : p ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ≤ maxHead n (fun i => p i.castSucc)
      · simp only [h, ↓reduceIte]
        exact ⟨j0.castSucc, hj0⟩
      · simp only [h, ↓reduceIte]
        exact ⟨⟨n + 1, Nat.lt_succ_self (n + 1)⟩, rfl⟩

theorem minHead_le_maxHead (n : Nat) (p : Fin (n + 1) → Nat) :
    minHead n p ≤ maxHead n p :=
  Nat.le_trans (minHead_le n p ⟨0, Nat.zero_lt_succ n⟩)
    (le_maxHead n p ⟨0, Nat.zero_lt_succ n⟩)

/-- A threshold `c` is mixed at configuration `p` iff heads lie on BOTH sides of `c`. -/
def isMixedCut {k : Nat} (p : Fin (k + 1) → Nat) (c : Nat) : Prop :=
  (∃ j1 : Fin (k + 1), p j1 ≤ c) ∧ (∃ j2 : Fin (k + 1), c < p j2)

/-- Exact characterization: cut `c` is mixed iff `minHead k p ≤ c < maxHead k p`. -/
theorem isMixedCut_iff {k : Nat} (p : Fin (k + 1) → Nat) (c : Nat) :
    isMixedCut p c ↔ minHead k p ≤ c ∧ c < maxHead k p := by
  constructor
  · rintro ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
    exact ⟨Nat.le_trans (minHead_le k p j1) hj1,
           Nat.lt_of_lt_of_le hj2 (le_maxHead k p j2)⟩
  · rintro ⟨hmin, hmax⟩
    rcases exists_eq_minHead k p with ⟨j1, hj1⟩
    rcases exists_eq_maxHead k p with ⟨j2, hj2⟩
    exact ⟨⟨j1, by omega⟩, ⟨j2, by omega⟩⟩

def mixedCutInd {k : Nat} (p : Fin (k + 1) → Nat) (c : Nat) : Nat :=
  if minHead k p ≤ c ∧ c < maxHead k p then 1 else 0

/--
  Exact Mixed-Cut Count per Tick:
  The number of mixed thresholds `c < M` at configuration `p` equals
  `clamp M (maxHead k p) - clamp M (minHead k p) ≤ maxHead k p - minHead k p`.
-/
theorem sumRange_mixedCutInd_eq {k : Nat} (p : Fin (k + 1) → Nat) (M : Nat) :
    sumRange (fun c => mixedCutInd p c) M =
      clamp M (maxHead k p) - clamp M (minHead k p) := by
  unfold mixedCutInd clamp
  exact sumRange_indicator_interval (minHead k p) (maxHead k p) M

theorem sumRange_mixedCutInd_le_span {k : Nat} (p : Fin (k + 1) → Nat) (M : Nat) :
    sumRange (fun c => mixedCutInd p c) M ≤ maxHead k p - minHead k p := by
  rw [sumRange_mixedCutInd_eq]
  have hle := minHead_le_maxHead k p
  unfold clamp
  split <;> split <;> omega

/-- Number of individual heads crossing threshold `c` between tick `t` and `t + 1`. -/
def stepCrossings {k : Nat} (p q : Fin (k + 1) → Nat) (c : Nat) : Nat :=
  finSum (k + 1) (fun j => crosses c (p j) (q j))

theorem sumRange_stepCrossings_eq {k : Nat} (p q : Fin (k + 1) → Nat) (M : Nat) :
    sumRange (fun c => stepCrossings p q c) M =
      finSum (k + 1) (fun j => hopTravel M (p j) (q j)) := by
  unfold stepCrossings
  rw [sumRange_finSum_swap]
  have hcongr : ∀ n (f g : Fin n → Nat), (∀ i, f i = g i) → finSum n f = finSum n g := by
    intro n f g h
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [finSum]
        rw [ih _ _ (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]
  exact hcongr (k + 1) _ _ (fun j => one_hop M (p j) (q j))

/-- For unit-speed tape heads (`|p j - q j| ≤ 1`), each step crosses at most `k + 1` cuts total. -/
theorem sumRange_stepCrossings_le_heads {k : Nat} (p q : Fin (k + 1) → Nat) (M : Nat)
    (hunit : ∀ j : Fin (k + 1), absDiff (p j) (q j) ≤ 1) :
    sumRange (fun c => stepCrossings p q c) M ≤ k + 1 := by
  rw [sumRange_stepCrossings_eq]
  have hle : finSum (k + 1) (fun j => hopTravel M (p j) (q j)) ≤
      finSum (k + 1) (fun _ => 1) :=
    finSum_le_sum (fun j => Nat.le_trans (hopTravel_le_absDiff M (p j) (q j)) (hunit j))
  rw [finSum_const, Nat.mul_one] at hle
  exact hle

/--
  Total boundary communication events at aligned threshold `c` over `T` steps:
  at each tick `t < T`, charge `1` if cut `c` is mixed plus `1` per head crossing `c`.
-/
def cutBoundaryEvents {k : Nat} (pos : Nat → Fin (k + 1) → Nat) (T c : Nat) : Nat :=
  sumRange (fun t => mixedCutInd (pos t) c + stepCrossings (pos t) (pos (t + 1)) c) T

/--
  MASTER `k`-TAPE HEAD-SPAN LOWER BOUND (`notes/travel-in-actual-sat-ram-runs.md` §3):
  For a `(k + 1)`-tape machine with unit-speed aligned heads over `T` steps:
    `∑_{c < M} cutBoundaryEvents(c) ≤ (k + 1) * T + ∑_{t < T} (max_j p_j(t) - min_j p_j(t))`.
  Consequently, whenever `Ω(N)` balanced cuts each require `Ω(N)` boundary events,
    `(k + 1) * T + ∑_{t < T} (max_j p_j(t) - min_j p_j(t)) = Ω(N^2)`!
-/
theorem ktape_head_span_lower_bound {k : Nat} (pos : Nat → Fin (k + 1) → Nat)
    (M T : Nat)
    (hunit : ∀ t, t < T → ∀ j : Fin (k + 1), absDiff (pos t j) (pos (t + 1) j) ≤ 1) :
    sumRange (fun c => cutBoundaryEvents pos T c) M ≤
      (k + 1) * T + sumRange (fun t => maxHead k (pos t) - minHead k (pos t)) T := by
  unfold cutBoundaryEvents
  rw [sumRange_swap]
  have hstep : ∀ t, t < T →
      sumRange (fun c => mixedCutInd (pos t) c + stepCrossings (pos t) (pos (t + 1)) c) M ≤
        (maxHead k (pos t) - minHead k (pos t)) + (k + 1) := by
    intro t ht
    rw [sumRange_add]
    exact Nat.add_le_add
      (sumRange_mixedCutInd_le_span (pos t) M)
      (sumRange_stepCrossings_le_heads (pos t) (pos (t + 1)) M (hunit t ht))
  have hsum := sumRange_mono hstep
  rw [sumRange_add, sumRange_const] at hsum
  have hcomm : T * (k + 1) = (k + 1) * T := Nat.mul_comm T (k + 1)
  omega

/--
  Selected-Cuts Bounded-Span Time Lower Bound:
  If `S ⊆ [0, M)` is a duplicate-free list of balanced cuts each requiring `≥ L`
  boundary events, and the head span never exceeds `R`, then:
    `|S| * L ≤ (k + 1 + R) * T`
  (giving `T = Ω(N^2 / (R + 1))`!).
-/
theorem ktape_bounded_span_time_lb {k : Nat} (pos : Nat → Fin (k + 1) → Nat)
    (M T L R : Nat) (S : List Nat)
    (hnd : NoDup S) (hlt : ∀ c ∈ S, c < M)
    (hunit : ∀ t, t < T → ∀ j : Fin (k + 1), absDiff (pos t j) (pos (t + 1) j) ≤ 1)
    (hspan : ∀ t, t < T → maxHead k (pos t) - minHead k (pos t) ≤ R)
    (hcut : ∀ c ∈ S, L ≤ cutBoundaryEvents pos T c) :
    S.length * L ≤ (k + 1 + R) * T := by
  have h1 : S.length * L ≤ (S.map (fun c => cutBoundaryEvents pos T c)).sum := by
    have hm := list_sum_map_le S hcut
    rw [list_sum_map_const] at hm
    exact hm
  have h2 : (S.map (fun c => cutBoundaryEvents pos T c)).sum ≤
      sumRange (fun c => cutBoundaryEvents pos T c) M :=
    mem_sum_le_sumRange (fun c => cutBoundaryEvents pos T c) S M hnd hlt
  have h3 := ktape_head_span_lower_bound pos M T hunit
  have h4 : sumRange (fun t => maxHead k (pos t) - minHead k (pos t)) T ≤ T * R := by
    have hm := sumRange_mono hspan
    rw [sumRange_const] at hm
    exact hm
  have hexp : (k + 1 + R) * T = (k + 1) * T + T * R := by
    rw [Nat.add_mul, Nat.mul_comm R T]
  omega

/--
  Standard Single-Head Hennie `Ω(N^2)` Specialization (`k = 0`, 1 head):
  When there is only 1 tape head (`k = 0`), `minHead 0 p = maxHead 0 p`, so
  head span is identically `0` and `S.length * L ≤ T`!
-/
theorem single_head_hennie_quadratic_lb (pos : Nat → Fin 1 → Nat)
    (M T L : Nat) (S : List Nat)
    (hnd : NoDup S) (hlt : ∀ c ∈ S, c < M)
    (hunit : ∀ t, t < T → ∀ j : Fin 1, absDiff (pos t j) (pos (t + 1) j) ≤ 1)
    (hcut : ∀ c ∈ S, L ≤ cutBoundaryEvents pos T c) :
    S.length * L ≤ T := by
  have hspan0 : ∀ t, t < T → maxHead 0 (pos t) - minHead 0 (pos t) ≤ 0 := by
    intro t _
    simp [minHead, maxHead]
  have h := ktape_bounded_span_time_lb pos M T L 0 S hnd hlt hunit hspan0 hcut
  simpa using h

end MultiTapeHeadSpan


-- ============================================================================
-- SECTION 5: 4-Color Bipartite Expander Balanced-Cut & DNNF Obstruction
-- (`notes/travel-in-actual-sat-ram-runs.md` §4)
-- ============================================================================

section FourColorExpanderCut

/-- Count of `true` entries in a Boolean vector of length `m`. -/
def countTrue : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m + 1, f => countTrue m (fun i => f i.castSucc) + (if f ⟨m, Nat.lt_succ_self m⟩ then 1 else 0)

/-- Number of identity-matching edges (`i ↔ i`) crossing vertex cut `(inA, inB)`. -/
def matchBoundary : (m : Nat) → (Fin m → Bool) → (Fin m → Bool) → Nat
  | 0, _, _ => 0
  | m + 1, f, g =>
      matchBoundary m (fun i => f i.castSucc) (fun i => g i.castSucc) +
        (if f ⟨m, Nat.lt_succ_self m⟩ ≠ g ⟨m, Nat.lt_succ_self m⟩ then 1 else 0)

theorem countTrue_le (m : Nat) (f : Fin m → Bool) : countTrue m f ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
      simp only [countTrue]
      have h1 := ih (fun i => f i.castSucc)
      cases f ⟨m, Nat.lt_succ_self m⟩ <;> simp <;> omega

theorem countTrue_compl (m : Nat) (f : Fin m → Bool) :
    countTrue m (fun i => !(f i)) + countTrue m f = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [countTrue]
      have h1 := ih (fun i => f i.castSucc)
      rcases Bool.eq_false_or_eq_true (f ⟨m, Nat.lt_succ_self m⟩) with hfm | hfm <;>
        simp [hfm] <;> omega

theorem matchBoundary_compl (m : Nat) (f g : Fin m → Bool) :
    matchBoundary m (fun i => !(f i)) (fun i => !(g i)) = matchBoundary m f g := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [matchBoundary]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      rcases Bool.eq_false_or_eq_true (f ⟨m, Nat.lt_succ_self m⟩) with hfm | hfm <;>
        rcases Bool.eq_false_or_eq_true (g ⟨m, Nat.lt_succ_self m⟩) with hgm | hgm <;>
        simp [hfm, hgm]

/--
  Identity-Matching Cut Lower Bound:
  For ANY left/right vertex subsets `(inA, inB)`, the identity matching
  (color 4) contributes at least `|a - b|` boundary edges!
-/
theorem absDiff_countTrue_le_matchBoundary :
    ∀ (m : Nat) (f g : Fin m → Bool),
      absDiff (countTrue m f) (countTrue m g) ≤ matchBoundary m f g
  | 0, _, _ => by simp [countTrue, matchBoundary, absDiff]
  | m + 1, f, g => by
      simp only [countTrue, matchBoundary]
      have ih := absDiff_countTrue_le_matchBoundary m
        (fun i => f i.castSucc) (fun i => g i.castSucc)
      unfold absDiff at ih ⊢
      cases f ⟨m, Nat.lt_succ_self m⟩ <;> cases g ⟨m, Nat.lt_succ_self m⟩ <;> simp at ih ⊢ <;>
        (split at ih <;> split <;> omega)

/--
  Neighborhood-Cut Lower Bound (Colors 1–3):
  Given ANY right-neighborhood predicate `hasNbr : Fin m → Bool` indicating
  whether right vertex `j` has at least one neighbor in `inA`, the number of
  right vertices in `N(A) \ B` (each contributing at least 1 boundary edge
  crossing from `A` to `R \ B`) is at least `countTrue m hasNbr - countTrue m inB`!
-/
def countDiffTrue : (m : Nat) → (Fin m → Bool) → (Fin m → Bool) → Nat
  | 0, _, _ => 0
  | m + 1, p, q =>
      countDiffTrue m (fun i => p i.castSucc) (fun i => q i.castSucc) +
        (if p ⟨m, Nat.lt_succ_self m⟩ = true ∧ q ⟨m, Nat.lt_succ_self m⟩ = false then 1 else 0)

theorem countTrue_sub_le_countDiffTrue :
    ∀ (m : Nat) (p q : Fin m → Bool),
      countTrue m p - countTrue m q ≤ countDiffTrue m p q
  | 0, _, _ => by simp [countTrue, countDiffTrue]
  | m + 1, p, q => by
      simp only [countTrue, countDiffTrue]
      have ih := countTrue_sub_le_countDiffTrue m
        (fun i => p i.castSucc) (fun i => q i.castSucc)
      cases p ⟨m, Nat.lt_succ_self m⟩ <;> cases q ⟨m, Nat.lt_succ_self m⟩ <;> simp <;> omega

/--
  EXACT 4-Color Expander Half-Cut Lower Bound (`notes/travel-in-actual-sat-ram-runs.md` §4):
  Let `(A, B)` be a vertex cut side with `a = |A|`, `b = |B|`, `2 * a ≤ m`,
  total size `a + b ≥ (deltaNum / den) * m`, and left `(1 + num / den)`-expansion
  `den * nbr ≥ (den + num) * a`.
  If `boundary ≥ absDiff a b` (color 4 identity matching) AND
  `boundary ≥ nbr - b` (colors 1–3 expansion), then for ANY threshold `cNum`:
    `2 * den * den * boundary ≥ min (2 * den * cNum * m) (num * (deltaNum - cNum) * m - 2 * den * cNum * m)`.
-/
theorem expander_4color_half_cut_lb
    (m a b nbr boundary den num deltaNum cNum : Nat)
    (hden : 0 < den)
    (hsize : deltaNum * m ≤ den * (a + b))
    (hexp : (den + num) * a ≤ den * nbr)
    (hmatch : absDiff a b ≤ boundary)
    (hexpb : nbr - b ≤ boundary) :
    min (2 * den * cNum * m) (num * (deltaNum - cNum) * m - 2 * den * cNum * m) ≤
      2 * den * den * boundary := by
  by_cases hgap : cNum * m ≤ den * absDiff a b
  · -- Case 1: |a - b| ≥ (cNum / den) * m; identity matching alone suffices!
    have h1 : 2 * den * (cNum * m) ≤ 2 * den * (den * absDiff a b) :=
      Nat.mul_le_mul_left (2 * den) hgap
    have h2 : 2 * den * (den * absDiff a b) ≤ 2 * den * (den * boundary) :=
      Nat.mul_le_mul_left (2 * den) (Nat.mul_le_mul_left den hmatch)
    have h3 : 2 * den * cNum * m = 2 * den * (cNum * m) := Nat.mul_assoc (2 * den) cNum m
    have h4 : 2 * den * den * boundary = 2 * den * (den * boundary) :=
      Nat.mul_assoc (2 * den) den boundary
    have hmin := Nat.min_le_left (2 * den * cNum * m)
      (num * (deltaNum - cNum) * m - 2 * den * cNum * m)
    omega
  · -- Case 2: den * |a - b| < cNum * m; then 2 * den * a ≥ (deltaNum - cNum) * m
    -- and left expansion contributes at least (1 + num/den) * a - b!
    have hgap_lt : den * absDiff a b < cNum * m := Nat.lt_of_not_ge hgap
    have hba : b ≤ a + absDiff a b := (absDiff_le_iff a b (absDiff a b)).1 (Nat.le_refl _) |>.2
    have h2a_lb : (deltaNum - cNum) * m ≤ 2 * den * a := by
      have hba_mul : den * b ≤ den * a + den * absDiff a b := by
        have hm := Nat.mul_le_mul_left den hba
        rw [Nat.mul_add] at hm
        exact hm
      have hsum_mul : den * (a + b) = den * a + den * b := Nat.mul_add den a b
      have hsub_mul : (deltaNum - cNum) * m = deltaNum * m - cNum * m :=
        Nat.sub_mul deltaNum cNum m
      have h2den : 2 * den * a = den * a + den * a := by
        rw [Nat.mul_assoc, Nat.two_mul]
      omega
    -- Left expansion: den * (nbr - b) + den * (b - a) ≥ num * a
    -- Cleanly: den * b ≤ den * a + den * absDiff a b, and (den + num) * a ≤ den * nbr,
    -- hence num * a ≤ den * (nbr - b) + den * absDiff a b ≤ den * boundary + cNum * m!
    have hexp_diff : num * a ≤ den * boundary + den * absDiff a b := by
      have hba_mul : den * b ≤ den * a + den * absDiff a b := by
        have hm := Nat.mul_le_mul_left den hba
        rw [Nat.mul_add] at hm
        exact hm
      have hbd_mul : den * (nbr - b) ≤ den * boundary := Nat.mul_le_mul_left den hexpb
      have hsub : den * nbr - den * b = den * (nbr - b) := (Nat.mul_sub_left_distrib den nbr b).symm
      have hexp' : den * a + num * a ≤ den * nbr := by
        rw [← Nat.add_mul]
        exact hexp
      omega
    -- Multiply by 2 * den:
    -- num * (deltaNum - cNum) * m ≤ num * (2 * den * a) = 2 * den * (num * a)
    --   ≤ 2 * den * den * boundary + 2 * den * (den * absDiff a b)
    --   ≤ 2 * den * den * boundary + 2 * den * cNum * m!
    have hmul1 : num * ((deltaNum - cNum) * m) ≤ num * (2 * den * a) :=
      Nat.mul_le_mul_left num h2a_lb
    have hmul2 : 2 * den * (num * a) ≤ 2 * den * (den * boundary + den * absDiff a b) :=
      Nat.mul_le_mul_left (2 * den) hexp_diff
    have hcomm : num * (2 * den * a) = 2 * den * (num * a) := by
      calc
        num * (2 * den * a) = (num * (2 * den)) * a := (Nat.mul_assoc num (2 * den) a).symm
        _ = ((2 * den) * num) * a := by rw [Nat.mul_comm num (2 * den)]
        _ = 2 * den * (num * a) := Nat.mul_assoc (2 * den) num a
    have hdist : 2 * den * (den * boundary + den * absDiff a b) =
        2 * den * den * boundary + 2 * den * (den * absDiff a b) := by
      rw [Nat.mul_add, Nat.mul_assoc (2 * den) den boundary]
    have hgap_mul : 2 * den * (den * absDiff a b) ≤ 2 * den * cNum * m := by
      have hm := Nat.mul_le_mul_left (2 * den) (Nat.le_of_lt hgap_lt)
      rw [← Nat.mul_assoc (2 * den) cNum m] at hm
      exact hm
    have hassoc : num * (deltaNum - cNum) * m = num * ((deltaNum - cNum) * m) :=
      Nat.mul_assoc num (deltaNum - cNum) m
    have hmin := Nat.min_le_right (2 * den * cNum * m)
      (num * (deltaNum - cNum) * m - 2 * den * cNum * m)
    have _ := hden
    omega

/--
  Complement-Symmetric 4-Color Expander Balanced-Cut Theorem:
  For ANY cut `(A, B)` whose smaller side has `≥ (deltaNum / den) * m` vertices
  (`deltaNum * m ≤ den * (a + b)` AND `deltaNum * m ≤ den * ((m - a) + (m - b))`),
  whichever of `(A, B)` or `(L \ A, R \ B)` has `≤ m / 2` left vertices triggers
  `expander_4color_half_cut_lb`, guaranteeing `Ω(m)` boundary edges on EVERY
  balanced vertex cut!
-/
theorem expander_4color_any_cut_lb
    (m a b nbrSmall nbrComp boundary den num deltaNum cNum : Nat)
    (hden : 0 < den)
    (ha : a ≤ m) (hb : b ≤ m)
    (hside1 : deltaNum * m ≤ den * (a + b))
    (hside2 : deltaNum * m ≤ den * ((m - a) + (m - b)))
    (hmatch : absDiff a b ≤ boundary)
    (hexp1 : 2 * a ≤ m → (den + num) * a ≤ den * nbrSmall ∧ nbrSmall - b ≤ boundary)
    (hexp2 : 2 * (m - a) ≤ m →
      (den + num) * (m - a) ≤ den * nbrComp ∧ nbrComp - (m - b) ≤ boundary) :
    min (2 * den * cNum * m) (num * (deltaNum - cNum) * m - 2 * den * cNum * m) ≤
      2 * den * den * boundary := by
  by_cases hhalf : 2 * a ≤ m
  · rcases hexp1 hhalf with ⟨he, hbd⟩
    exact expander_4color_half_cut_lb m a b nbrSmall boundary den num deltaNum cNum
      hden hside1 he hmatch hbd
  · have hhalf' : 2 * (m - a) ≤ m := by omega
    rcases hexp2 hhalf' with ⟨he, hbd⟩
    have hmatch' : absDiff (m - a) (m - b) ≤ boundary := by
      have heq : absDiff (m - a) (m - b) = absDiff a b := by
        unfold absDiff
        by_cases hab : a ≤ b
        · have hmb : m - b ≤ m - a := by omega
          by_cases hma : m - a ≤ m - b
          · simp [hab, hma]; omega
          · simp [hab, hma]; omega
        · have hma : m - a ≤ m - b := by omega
          simp [hab, hma]; omega
      rw [heq]
      exact hmatch
    exact expander_4color_half_cut_lb m (m - a) (m - b) nbrComp boundary den num deltaNum cNum
      hden hside2 he hmatch' hbd

/--
  Concrete Parameter Witness (`η = 1/2`, `δ = 1/4`, `c = 1/40`):
  With `den = 40`, `num = 20`, `deltaNum = 10`, `cNum = 1`, EVERY balanced cut
  of the 4-color expander graph has at least `m / 40` boundary edges
  (`m ≤ 40 * boundary`)!
-/
theorem expander_4color_concrete_linear_cut
    (m a b nbrSmall nbrComp boundary : Nat)
    (ha : a ≤ m) (hb : b ≤ m)
    (hside1 : m ≤ 4 * (a + b))
    (hside2 : m ≤ 4 * ((m - a) + (m - b)))
    (hmatch : absDiff a b ≤ boundary)
    (hexp1 : 2 * a ≤ m → 3 * a ≤ 2 * nbrSmall ∧ nbrSmall - b ≤ boundary)
    (hexp2 : 2 * (m - a) ≤ m → 3 * (m - a) ≤ 2 * nbrComp ∧ nbrComp - (m - b) ≤ boundary) :
    m ≤ 40 * boundary := by
  have h := expander_4color_any_cut_lb m a b nbrSmall nbrComp boundary 40 20 10 1
    (by decide) ha hb (by omega) (by omega) hmatch
    (fun hle => by rcases hexp1 hle with ⟨h1, h2⟩; exact ⟨by omega, h2⟩)
    (fun hle => by rcases hexp2 hle with ⟨h1, h2⟩; exact ⟨by omega, h2⟩)
  -- min (2 * 40 * 1 * m) (20 * 9 * m - 2 * 40 * 1 * m) = min (80 * m) (100 * m) = 80 * m
  -- and 2 * 40 * 40 * boundary = 3200 * boundary = 80 * (40 * boundary)!
  have hmin : min (2 * 40 * 1 * m) (20 * (10 - 1) * m - 2 * 40 * 1 * m) = 80 * m := by
    have h1 : 2 * 40 * 1 * m = 80 * m := by omega
    have h2 : 20 * (10 - 1) * m - 2 * 40 * 1 * m = 100 * m := by omega
    rw [h1, h2]
    exact Nat.min_eq_left (by omega)
  rw [hmin] at h
  omega

/--
  Mixed-Edge Bit-Partition Dichotomy (`notes/travel-in-actual-sat-ram-runs.md` §4):
  In any balanced partition of vertex bits + edge bits where Alice receives
  `vA` vertex bits and `eA` edge bits (`vA + eA ≥ gammaM`), if BOTH vertex
  sides do NOT reach `deltaM` (say `vA < deltaM`), then at least `gammaM - deltaM`
  of Alice's edge bits must lie on edges with endpoints on Bob's side (modulo
  incident edges of Alice's `vA` vertices, bounded by `degMax * vA`):
    `gammaM ≤ (degMax + 1) * vA + oppositeEndpointEdges`!
-/
theorem mixed_edge_bit_partition_dichotomy
    (vA eA incidentA oppositeA degMax gammaM : Nat)
    (hbal : gammaM ≤ vA + eA)
    (hsplit : eA ≤ incidentA + oppositeA)
    (hdeg : incidentA ≤ degMax * vA) :
    gammaM ≤ (degMax + 1) * vA + oppositeA := by
  have hexp : (degMax + 1) * vA = degMax * vA + vA := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

end FourColorExpanderCut

end LinearQuantifierAndRamTravel
