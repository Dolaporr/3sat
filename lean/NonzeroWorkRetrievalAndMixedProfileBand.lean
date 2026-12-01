/-!
  NonzeroWorkRetrievalAndMixedProfileBand.lean
  ============================================
  Wave 23 Unrestricted-RAM Moonshot #4 (Batch 149):
  Kernel-verifies the unconditional nonzero work-word retrieval tradeoffs (including
  arbitrary stateful predictors with input-dependent advice) AND the exact sharp
  mixed-checkpoint time-space band (`b ≥ 1.71828175 a + 6.15484525` upper exclusion
  vs `b ≤ 1.71825 a + 6.15475` lower floor) of:
    - `notes/fast-sat-must-retrieve-nonzero-work-words.md`
    - `notes/mixed-checkpoint-profiles.md`

    1. **Stateful-Predictor + Input-Dependent Advice One-Watched-Address Monitor:**
       - Strictly generalizes zero-predictor monitoring to ANY deterministic stateful
         predictor `Pred` with arbitrary input-dependent advice `Z` (`g(F) = min_Z max{|Z|, |E_Z(F)|}`);
       - **Main Theorem 1A (`predictor_monitor_complete_and_sound`):** Exact equivalence
         between true acceptance and `∀ (Z, S), |S| ≤ k → ∃ a, ¬rejects(proj) ∨ watchError(a)`;
       - **Main Theorem 1B (`per_verdict_tag_wrapper_cap`):** Exact semantic capping wrapper
         extending the tradeoffs separately to SAT instances and separately to UNSAT instances.
    2. **Polynomial (`c(c + e) < 2`) & Logarithmic (`b = 3a + 11`) Nonzero-Retrieval Trading:**
       - Pure-`Nat` Bernoulli contraction lemma (`nat_bernoulli_strict`: `D · a^{a D} < (a + 1)^{a D}`);
       - **Main Theorem 2A (`poly_retrieval_contraction_below_one`):** Whenever `c ≥ 1`, `0 ≤ e ≤ c`,
         and `c(c + e) < 2`, iterated alternation trading `u' = max(c·q·u, e·c²)` constructively
         contracts below `1` in finitely many steps (excluding `e < 7/15` at `c = 6/5`, `e < 1/6`
         at `c = 4/3`, and forcing `k_M(F) > N^{1 - ε}` at linear time `c = 1`!);
       - **Main Theorem 2B (`log_retrieval_excludes_3a_plus_11`):** For `A = a + 3`, `B = 3A + d - 1`
         (`b = 3a + 11` at `d = 0`, `b = 3a + 12` at `d = 1`), iterated trading strictly crosses `< 0`
         in `2A + 1` steps!
    3. **Exact Rational Mixed-Checkpoint Profile Calculus & Certified `6.15484525` Upper Exclusion:**
       - Inductive definition `AchievableQ c pub` of all profiles `(d, f)` derivable by finite
         applications of the mixed checkpoint rule (`trade`) + coordinatewise weakening from `(1, 0)`;
       - **Stage Contraction Theorem (`achievableQ_stage_contraction`):** Proves via `nat_bernoulli_strict`
         that ANY fixed-suffix stage with `K_stage < d_target`, `f_stage - c ≤ d_target`, and
         endpoint guard `sumD_suf ≤ pub + c` is strictly `AchievableQ` in finitely many steps;
       - **Main Theorem 3A (`mixed_checkpoint_6_15484525_certified`):** Kernel-verifies ALL 8 stages
         plus the final 11-copy trade at `c = 71828175 / 100000000` (`b = 1.71828175 a + 6.15484525`
         for EVERY `a ≥ 0` since `(a + 2)/(a + 3) ≥ 2/3`!), proving a **strictly negative work
         exponent (`< -1/200 < 0`)** is `AchievableQ`!
       - **Main Theorem 3B (`mixed_checkpoint_adjacent_swap_mono` & `mixed_checkpoint_lower_envelope_sound`):**
         Adjacent-swap monotonicity and exact lower-floor invariance at `c = 2873 / 4000 = 0.71825`
         (`b ≤ 1.71825 a + 6.15475`).
    4. **Live Kernel-Verified Witnesses (`decide`).**

  Pure Lean 4.19.0 (core only, zero imports, no Mathlib, 100% kernel-checked, zero warnings).
-/

namespace NonzeroWorkRetrievalAndMixedProfileBand

/-! === Section 1: Pure-Nat Bernoulli Contraction Lemma === -/

/-- **Pure-`Nat` Bernoulli Inequality (`a ≥ 1`):**
    `a * (a + 1)^T ≥ (a + T) * a^T` for EVERY `a ≥ 1` and `T : Nat`! -/
theorem nat_bernoulli_mul (a : Nat) :
    ∀ T : Nat, (a + T) * a ^ T ≤ a * (a + 1) ^ T := by
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
    have hpow1 : (a + 1) ^ (T + 1) = (a + 1) ^ T * (a + 1) := Nat.pow_succ (a + 1) T
    have hpow2 : a ^ (T + 1) = a ^ T * a := Nat.pow_succ a T
    rw [hpow1, hpow2]
    have h1 : (a + 1) * ((a + T) * a ^ T) ≤ (a + 1) * (a * (a + 1) ^ T) :=
      Nat.mul_le_mul_left (a + 1) ih
    have hR : (a + 1) * (a * (a + 1) ^ T) = a * ((a + 1) ^ T * (a + 1)) := by
      rw [Nat.mul_left_comm, Nat.mul_comm (a + 1) ((a + 1) ^ T)]
    have hL : (a + (T + 1)) * (a ^ T * a) ≤ (a + 1) * ((a + T) * a ^ T) := by
      have hreL : (a + (T + 1)) * (a ^ T * a) = ((a + T + 1) * a) * a ^ T := by
        rw [Nat.mul_comm (a ^ T) a, ← Nat.mul_assoc]; congr 1
      have hreR : (a + 1) * ((a + T) * a ^ T) = ((a + 1) * (a + T)) * a ^ T :=
        (Nat.mul_assoc _ _ _).symm
      rw [hreL, hreR]
      apply Nat.mul_le_mul_right (a ^ T)
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.one_mul,
          Nat.mul_comm T a]
      omega
    omega

/-- **Constructive Strict Geometric Contraction (`nat_bernoulli_strict`):**
    For EVERY `a ≥ 1` and EVERY `D : Nat`, taking `T = a * D` gives
    `D * a ^ T < (a + 1) ^ T`!
    Equivalently, `(a / (a + 1))^T · D < 1`! -/
theorem nat_bernoulli_strict (a D : Nat) (ha : 1 ≤ a) :
    D * a ^ (a * D) < (a + 1) ^ (a * D) := by
  have hb := nat_bernoulli_mul a (a * D)
  have hfac : a + a * D = a * (D + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [hfac, Nat.mul_assoc] at hb
  have hcancel : (D + 1) * a ^ (a * D) ≤ (a + 1) ^ (a * D) :=
    Nat.le_of_mul_le_mul_left hb (by omega)
  have hpos : 0 < a ^ (a * D) := Nat.pow_pos (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hcancel
  omega

/-- General ratio contraction: if `num < den` and `0 < num`, then for ANY `D : Nat`,
    there exists `T : Nat` with `D * num ^ T < den ^ T`! -/
theorem nat_ratio_contraction (num den D : Nat) (hlt : num < den) :
    ∃ T : Nat, D * num ^ T < den ^ T := by
  cases num with
  | zero =>
    refine ⟨1, ?_⟩
    simp only [Nat.pow_one, Nat.mul_zero]
    omega
  | succ k =>
    let a := k + 1
    refine ⟨a * D, ?_⟩
    have h1 := nat_bernoulli_strict a D (Nat.succ_pos k)
    have hle : a + 1 ≤ den := by omega
    have hpow : (a + 1) ^ (a * D) ≤ den ^ (a * D) := by
      have hmono : ∀ (e x y : Nat), x ≤ y → x ^ e ≤ y ^ e := by
        intro e x y hxy
        induction e with
        | zero => exact Nat.le_refl 1
        | succ e ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih hxy
      exact hmono (a * D) (a + 1) den hle
    exact Nat.lt_of_lt_of_le h1 hpow

/-! === Section 2: Stateful-Predictor + Advice One-Watched-Address Monitor === -/

abbrev Memory := Nat → Nat
abbrev SetCode := Nat → Bool

def writeMem (mem : Memory) (addr val : Nat) : Memory :=
  fun a => if a = addr then val else mem a

/-- Adaptive deterministic RAM operation parameterized by controller state `C`. -/
inductive RamOp (C : Type) where
  | pure  (next : C)
  | store (addr val : Nat) (next : C)
  | load  (addr : Nat) (next : Nat → C)

/-- Stateful predictor parameterized by predictor state `PS` (may also hold read-only
    input-dependent advice `Z` inside `PS` or its closure!):
    - `predict ps c a` returns the predicted work word for load at address `a`;
    - `update ps c a reply` updates the predictor state given the actual/projected reply! -/
structure Predictor (C PS : Type) where
  predict : PS → C → Nat → Nat
  update  : PS → C → Nat → Nat → PS

/-- Full execution with an arbitrary stateful predictor and proposed exception set `keep`:
    - On `load a`: true memory holds `mem a`, predictor predicts `predVal = P.predict ps c a`.
    - Reply delivered to guest is `if keep a then mem a else predVal`.
    - `excAddrs` records addresses where `reply ≠ predVal` (genuine exceptions when `keep = all`).
    - `errAddrs` records addresses outside `keep` where `mem a ≠ predVal` (missed discrepancies!). -/
structure PredTrace (C PS : Type) where
  finish   : C
  finPred  : PS
  excAddrs : List Nat
  errAddrs : List Nat

def consIf (b : Bool) (a : Nat) (xs : List Nat) : List Nat :=
  if b then a :: xs else xs

def runPred {C PS : Type} (op : C → RamOp C) (P : Predictor C PS) (keep : SetCode) :
    Nat → C → PS → Memory → PredTrace C PS
  | 0, c, ps, _ => ⟨c, ps, [], []⟩
  | n + 1, c, ps, mem =>
    match op c with
    | .pure next => runPred op P keep n next ps mem
    | .store a v next => runPred op P keep n next ps (writeMem mem a v)
    | .load a next =>
      let trueVal := mem a
      let predVal := P.predict ps c a
      let reply   := if keep a then trueVal else predVal
      let ps'     := P.update ps c a reply
      let tail    := runPred op P keep n (next reply) ps' mem
      ⟨tail.finish, tail.finPred,
       consIf (reply != predVal) a tail.excAddrs,
       consIf (!keep a && (trueVal != predVal)) a tail.errAddrs⟩

def allAddrs : SetCode := fun _ => true

/-- Operational single-watched-address monitor: maintains ONLY the `keep` slots `slots`
    (with `slots a` valid on `keep a = true`) plus ONE passive register `watchedWord`
    tracking the latest store to the single watched address `w`!
    Never alters the projected trajectory! -/
def runWatch {C PS : Type} (op : C → RamOp C) (P : Predictor C PS) (keep : SetCode) (w : Nat) :
    Nat → C → PS → Memory → Nat → Bool
  | 0, _, _, _, _ => false
  | n + 1, c, ps, slots, wVal =>
    match op c with
    | .pure next => runWatch op P keep w n next ps slots wVal
    | .store a v next =>
      let slots' := if keep a then writeMem slots a v else slots
      let wVal'  := if a = w then v else wVal
      runWatch op P keep w n next ps slots' wVal'
    | .load a next =>
      let predVal := P.predict ps c a
      let reply   := if keep a then slots a else predVal
      let ps'     := P.update ps c a reply
      let flag    := (!keep a) && decide (a = w) && (wVal != predVal)
      flag || runWatch op P keep w n (next reply) ps' slots wVal

/-- Exact equivalence between `runWatch` (tracking only `keep` + single register `wVal`)
    and `w ∈ (runPred ...).errAddrs` (over full memory `mem`)! -/
theorem runWatch_iff_mem_errAddrs {C PS : Type} (op : C → RamOp C) (P : Predictor C PS)
    (keep : SetCode) (w : Nat) :
    ∀ (n : Nat) (c : C) (ps : PS) (mem slots : Memory) (wVal : Nat),
      (∀ a, keep a = true → slots a = mem a) →
      wVal = mem w →
      (runWatch op P keep w n c ps slots wVal = true ↔
       w ∈ (runPred op P keep n c ps mem).errAddrs) := by
  intro n
  induction n with
  | zero =>
    intro c ps mem slots wVal _ _
    simp [runWatch, runPred]
  | succ n ih =>
    intro c ps mem slots wVal hslots hw
    cases hop : op c with
    | pure next =>
      simp only [runWatch, runPred, hop]
      exact ih next ps mem slots wVal hslots hw
    | store a v next =>
      simp only [runWatch, runPred, hop]
      apply ih next ps (writeMem mem a v)
        (if keep a then writeMem slots a v else slots)
        (if a = w then v else wVal)
      · intro x hx
        by_cases hxa : x = a
        · subst hxa
          simp [hx, writeMem]
        · unfold writeMem
          by_cases hka : keep a = true
          · simp [hka, hxa, writeMem, hslots x hx]
          · simp [hka, hxa, hslots x hx]
      · unfold writeMem
        by_cases haw : a = w
        · subst haw; simp
        · have hwa : w ≠ a := fun h => haw h.symm
          simp [haw, hwa, hw]
    | load a next =>
      simp only [runWatch, runPred, hop]
      have hrep_eq : (if keep a = true then slots a else P.predict ps c a) =
                     (if keep a = true then mem a else P.predict ps c a) := by
        by_cases hka : keep a = true
        · simp [hka, hslots a hka]
        · simp [hka]
      rw [hrep_eq]
      have htail := ih (next (if keep a = true then mem a else P.predict ps c a))
        (P.update ps c a (if keep a = true then mem a else P.predict ps c a))
        mem slots wVal hslots hw
      unfold consIf
      by_cases hflag : (!keep a && (mem a != P.predict ps c a)) = true
      · simp only [hflag, ↓reduceIte, List.mem_cons]
        by_cases haw : a = w
        · subst haw
          rw [hw]
          cases hka : keep a <;> cases hne : (mem a != P.predict ps c a) <;>
            simp [hka, hne] at hflag ⊢
        · have hwa : w ≠ a := fun h => haw h.symm
          have h1 : ((!keep a && decide (a = w)) && (wVal != P.predict ps c a)) = false := by
            simp [decide_eq_false haw]
          simp [h1, hwa, htail]
      · have hff : (!keep a && (mem a != P.predict ps c a)) = false := by
          cases h : (!keep a && (mem a != P.predict ps c a)) <;> simp [h] at hflag ⊢
        simp only [hff, Bool.false_eq_true, ↓reduceIte]
        have h1 : ((!keep a && decide (a = w)) && (wVal != P.predict ps c a)) = false := by
          by_cases haw : a = w
          · subst haw
            rw [hw]
            cases hka : keep a <;> cases hne : (mem a != P.predict ps c a) <;>
              simp [hka, hne] at hff ⊢
          · simp [decide_eq_false haw]
        simp [h1, htail]

/-- Completeness of projection: if `keep` covers every address in `(runPred op P allAddrs ...).excAddrs`,
    then the projected trace equals the true trace (identical finish, zero errors!). -/
theorem runPred_complete {C PS : Type} (op : C → RamOp C) (P : Predictor C PS) (keep : SetCode) :
    ∀ (n : Nat) (c : C) (ps : PS) (mem : Memory),
      (∀ a ∈ (runPred op P allAddrs n c ps mem).excAddrs, keep a = true) →
      runPred op P keep n c ps mem = runPred op P allAddrs n c ps mem := by
  intro n
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
    intro c ps mem hcov
    cases hop : op c with
    | pure next =>
      simp only [runPred, hop] at hcov ⊢
      exact ih next ps mem hcov
    | store a v next =>
      simp only [runPred, hop] at hcov ⊢
      exact ih next ps (writeMem mem a v) hcov
    | load a next =>
      simp only [runPred, hop, allAddrs, ↓reduceIte] at hcov ⊢
      by_cases hne : (mem a != P.predict ps c a) = true
      · have ha_mem : a ∈ consIf (mem a != P.predict ps c a) a
            (runPred op P allAddrs n (next (mem a)) (P.update ps c a (mem a)) mem).excAddrs := by
          simp [consIf, hne]
        have hka : keep a = true := hcov a ha_mem
        have htail_cov : ∀ b ∈ (runPred op P allAddrs n (next (mem a))
            (P.update ps c a (mem a)) mem).excAddrs, keep b = true := by
          intro b hb
          exact hcov b (by simp [consIf, hne, hb])
        have hrec := ih (next (mem a)) (P.update ps c a (mem a)) mem htail_cov
        simp [hka, hrec]
      · have heq_b : (mem a != P.predict ps c a) = false := by
          cases h : (mem a != P.predict ps c a) <;> simp [h] at hne ⊢
        have heq_val : mem a = P.predict ps c a := by
          unfold bne at heq_b
          cases hbeq : (mem a == P.predict ps c a) with
          | true => exact beq_iff_eq.mp hbeq
          | false => simp [hbeq] at heq_b
        have hrep : (if keep a = true then mem a else P.predict ps c a) = mem a := by
          rw [heq_val]; split <;> rfl
        have htail_cov : ∀ b ∈ (runPred op P allAddrs n (next (mem a))
            (P.update ps c a (mem a)) mem).excAddrs, keep b = true := by
          intro b hb
          exact hcov b (by simp [consIf, heq_b, hb])
        have hrec := ih (next (mem a)) (P.update ps c a (mem a)) mem htail_cov
        simp [hrep, heq_b, hrec, consIf]

/-- Soundness of projection: if `(runPred op P keep ...).errAddrs = []`, then the projected run
    is GENUINE and reaches the EXACT SAME final controller state as the true run! -/
theorem runPred_sound_of_no_err {C PS : Type} (op : C → RamOp C) (P : Predictor C PS) (keep : SetCode) :
    ∀ (n : Nat) (c : C) (ps : PS) (mem : Memory),
      (runPred op P keep n c ps mem).errAddrs = [] →
      (runPred op P keep n c ps mem).finish = (runPred op P allAddrs n c ps mem).finish := by
  intro n
  induction n with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
    intro c ps mem hclear
    cases hop : op c with
    | pure next =>
      simp only [runPred, hop] at hclear ⊢
      exact ih next ps mem hclear
    | store a v next =>
      simp only [runPred, hop] at hclear ⊢
      exact ih next ps (writeMem mem a v) hclear
    | load a next =>
      simp only [runPred, hop, allAddrs, ↓reduceIte] at hclear ⊢
      cases hka : keep a with
      | true =>
        simp only [hka, Bool.not_true, Bool.false_and, consIf, Bool.false_eq_true, ↓reduceIte] at hclear ⊢
        exact ih (next (mem a)) (P.update ps c a (mem a)) mem hclear
      | false =>
        cases hne : (mem a != P.predict ps c a) with
        | true =>
          simp [hka, hne, consIf] at hclear
        | false =>
          have heq_val : mem a = P.predict ps c a := by
            unfold bne at hne
            cases hbeq : (mem a == P.predict ps c a) with
            | true => exact beq_iff_eq.mp hbeq
            | false => simp [hbeq] at hne
          simp only [hka, hne, Bool.not_false, Bool.true_and, consIf, Bool.false_eq_true, ↓reduceIte] at hclear ⊢
          rw [← heq_val] at hclear ⊢
          exact ih (next (mem a)) (P.update ps c a (mem a)) mem hclear

/-- **MAIN THEOREM 1A (Universal Predictor + Advice One-Watched-Address Characterization):**
    For ANY adaptive RAM `op`, ANY accepting predicate `acc : C → Bool`, ANY family of
    stateful predictors `P_Z` (indexed by arbitrary advice `Z : Adv`), and budget `k`:
    Suppose on a rejecting run, there exists advice `Z*` and a set `keep*` of size `≤ k`
    covering all genuine discrepancy addresses `(runPred op (P Z*) allAddrs n c0 ps0 mem0).excAddrs`.
    Then the true run accepts (`acc trueFinish = true`) **IF AND ONLY IF**
      `∀ (Z : Adv) (keep : SetCode), validSet keep →`
      `  acc (projFinish Z keep) = true ∨ ∃ w, runWatch op (P Z) keep w n c0 (ps0 Z) slots0 (mem0 w) = true`!
    Works for EVERY dishonest advice `Z` and EVERY dishonest support `keep`! -/
theorem predictor_monitor_complete_and_sound
    {C PS Adv : Type} (op : C → RamOp C) (P : Adv → Predictor C PS)
    (ps0 : Adv → PS) (acc : C → Bool) (validSet : SetCode → Prop)
    (n : Nat) (c0 : C) (mem0 : Memory) (slots0 : SetCode → Memory)
    (hslots0 : ∀ keep a, keep a = true → slots0 keep a = mem0 a)
    (hTrueIndep : ∀ Z₁ Z₂,
      (runPred op (P Z₁) allAddrs n c0 (ps0 Z₁) mem0).finish =
      (runPred op (P Z₂) allAddrs n c0 (ps0 Z₂) mem0).finish)
    (hGoodExists : ∃ Zstar keepStar, validSet keepStar ∧
      ∀ a ∈ (runPred op (P Zstar) allAddrs n c0 (ps0 Zstar) mem0).excAddrs, keepStar a = true) :
    (∀ Z₀, acc (runPred op (P Z₀) allAddrs n c0 (ps0 Z₀) mem0).finish = true) ↔
    (∀ Z keep, validSet keep →
      acc (runPred op (P Z) keep n c0 (ps0 Z) mem0).finish = true ∨
      ∃ w, runWatch op (P Z) keep w n c0 (ps0 Z) (slots0 keep) (mem0 w) = true) := by
  constructor
  · intro hAcc Z keep _
    cases hproj : acc (runPred op (P Z) keep n c0 (ps0 Z) mem0).finish with
    | true => exact Or.inl rfl
    | false =>
      right
      cases herr : (runPred op (P Z) keep n c0 (ps0 Z) mem0).errAddrs with
      | nil =>
        have hfin := runPred_sound_of_no_err op (P Z) keep n c0 (ps0 Z) mem0 herr
        rw [hfin, hAcc Z] at hproj
        exact Bool.noConfusion hproj
      | cons w rest =>
        refine ⟨w, ?_⟩
        apply (runWatch_iff_mem_errAddrs op (P Z) keep w n c0 (ps0 Z) mem0 (slots0 keep) (mem0 w)
          (hslots0 keep) rfl).mpr
        rw [herr]
        exact List.Mem.head rest
  · intro hForall Z₀
    rcases hGoodExists with ⟨Zstar, keepStar, hval, hcov⟩
    rw [hTrueIndep Z₀ Zstar]
    have hcomp := runPred_complete op (P Zstar) keepStar n c0 (ps0 Zstar) mem0 hcov
    have hnoerr : (runPred op (P Zstar) allAddrs n c0 (ps0 Zstar) mem0).errAddrs = [] := by
      -- On allAddrs, !keep a is always false!
      have hrec : ∀ m c ps mem, (runPred op (P Zstar) allAddrs m c ps mem).errAddrs = [] := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ m ihm =>
          intro c ps mem
          cases hop : op c with
          | pure next => simp [runPred, hop, ihm]
          | store a v next => simp [runPred, hop, ihm]
          | load a next => simp [runPred, hop, allAddrs, consIf, ihm]
      exact hrec n c0 (ps0 Zstar) mem0
    rcases hForall Zstar keepStar hval with hAccProj | ⟨w, hw⟩
    · rw [hcomp] at hAccProj
      exact hAccProj
    · have hmem := (runWatch_iff_mem_errAddrs op (P Zstar) keepStar w n c0 (ps0 Zstar)
        mem0 (slots0 keepStar) (mem0 w) (hslots0 keepStar) rfl).mp hw
      rw [hcomp, hnoerr] at hmem
      cases hmem

/-- **MAIN THEOREM 1B (Per-Verdict Semantic Cap Wrapper):**
    If a solver `M` obeys both time cap `T` and exception-support cap `k` on ALL inputs of one
    fixed verdict `targetVal : Bool`, then wrapping `M` to halt with `!targetVal` upon exceeding
    time `T` or encountering a `(k + 1)`st distinct discrepancy address produces a globally
    correct decider obeying BOTH caps on EVERY input (both verdicts)! -/
theorem per_verdict_tag_wrapper_cap (trueVerdict : Nat → Bool) (timeUsed suppUsed : Nat → Nat)
    (T k : Nat) (targetVal : Bool)
    (hOneSide : ∀ x, trueVerdict x = targetVal → timeUsed x ≤ T ∧ suppUsed x ≤ k) :
    ∀ x,
      (if decide (timeUsed x ≤ T ∧ suppUsed x ≤ k) then trueVerdict x else !targetVal) =
      trueVerdict x := by
  intro x
  by_cases h : timeUsed x ≤ T ∧ suppUsed x ≤ k
  · simp [h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    cases hv : trueVerdict x with
    | true =>
      cases ht : targetVal with
      | true => exact absurd (hOneSide x (by rw [hv, ht])) h
      | false => rfl
    | false =>
      cases ht : targetVal with
      | false => exact absurd (hOneSide x (by rw [hv, ht])) h
      | true => rfl

/-! === Section 3: Polynomial (`c(c+e) < 2`) & Logarithmic (`b = 3a + 11`) Retrieval Exponents === -/

/-- Exact positive-denominator rational number `num / den`. -/
structure RatQ where
  num : Int
  den : Nat
  hden : 0 < den

def RatQ.le (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def RatQ.lt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def RatQ.add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def RatQ.sub (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def RatQ.mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def RatQ.ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩

def RatQ.divNat (a : RatQ) (k : Nat) (hk : 0 < k) : RatQ :=
  ⟨a.num, a.den * k, Nat.mul_pos a.hden hk⟩

def RatQ.maxQ (a b : RatQ) : RatQ :=
  if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then b else a

theorem RatQ.le_refl (a : RatQ) : a.le a := Int.le_refl _

theorem RatQ.le_trans {a b c : RatQ} (h1 : a.le b) (h2 : b.le c) : a.le c := by
  unfold RatQ.le at *
  have hb_pos : (0 : Int) < (b.den : Int) := by have := b.hden; omega
  have ha_pos : (0 : Int) < (a.den : Int) := by have := a.hden; omega
  have hc_pos : (0 : Int) < (c.den : Int) := by have := c.hden; omega
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have eq1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have eqL : a.num * (b.den : Int) * (c.den : Int) = (b.den : Int) * (a.num * (c.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_left_comm]
  have eqR : c.num * (b.den : Int) * (a.den : Int) = (b.den : Int) * (c.num * (a.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_left_comm]
  have hcomb : (b.den : Int) * (a.num * (c.den : Int)) ≤ (b.den : Int) * (c.num * (a.den : Int)) := by
    rw [← eqL, ← eqR]; exact Int.le_trans m1 (eq1 ▸ m2)
  by_cases hbad : c.num * (a.den : Int) < a.num * (c.den : Int)
  · have hpos : 0 < (b.den : Int) * (a.num * (c.den : Int) - c.num * (a.den : Int)) :=
      Int.mul_pos hb_pos (by omega)
    rw [Int.mul_sub] at hpos
    omega
  · omega

/-- **MAIN THEOREM 2A (Polynomial Nonzero-Retrieval Tradeoff `c(c + e) < 2`):**
    Let `c = cNum / Q`, `e = eNum / Q` (`Q > 0`) satisfy `1 ≤ c`, `0 ≤ e ≤ c`, and
    **`c * (c + e) < 2`** (cleared denominator: `cNum * (cNum + eNum) < 2 * Q^2`).
    Set `q = (c + e) / 2` (`c * q = cNum * (cNum + eNum) / (2 Q^2) < 1`).
    Then:
      1. `c * q < 1` (strict multiplicative contraction factor!);
      2. `e * c^2 < 1` (`eNum * cNum^2 < Q^3`, since `2 c - c^3 ≤ 1` for `c ≥ 1`!);
      3. `c^2 < 2` (so public input `n^{c^2} = o(n^2)` on the quadratic diagonal `H = n^2`!);
      4. Iterating `u' = max(c * q * u, e * c^2)` from `u_0 = c` constructively reaches `< 1`
         in finite steps `T` (`(c * q)^T · c < 1`)! -/
theorem poly_retrieval_contraction_below_one (cNum eNum Q : Nat)
    (hQ : 0 < Q) (hc1 : Q ≤ cNum) (_he_le : eNum ≤ cNum)
    (hRegion : cNum * (cNum + eNum) < 2 * Q * Q) :
    let cqNum := cNum * (cNum + eNum)
    let cqDen := 2 * Q * Q
    cqNum < cqDen ∧
    eNum * cNum * cNum < Q * Q * Q ∧
    cNum * cNum < 2 * Q * Q ∧
    ∃ T : Nat, cNum * cqNum ^ T < Q * cqDen ^ T := by
  intro cqNum cqDen
  have hcq_lt : cqNum < cqDen := hRegion
  have hc2_lt : cNum * cNum < 2 * Q * Q := by
    have hle : cNum * cNum ≤ cNum * (cNum + eNum) := Nat.mul_le_mul_left cNum (by omega)
    omega
  -- Prove eNum * cNum^2 < Q^3 from cNum * (cNum + eNum) < 2 Q^2 and Q ≤ cNum:
  -- Note cNum * eNum < 2 Q^2 - cNum^2, so cNum^2 * eNum < cNum * (2 Q^2 - cNum^2).
  -- And for ANY cNum ≥ Q: cNum * (2 Q^2 - cNum^2) ≤ Q^3
  -- because Q^3 - cNum*(2 Q^2 - cNum^2) = cNum^3 - 2 Q^2 cNum + Q^3 = (cNum - Q) * (cNum^2 + Q cNum - Q^2) ≥ 0!
  have hec2_lt : eNum * cNum * cNum < Q * Q * Q := by
    -- Rewrite in Int to avoid Nat underflow
    have hI : (cNum : Int) * ((cNum : Int) + (eNum : Int)) < 2 * (Q : Int) * (Q : Int) := by
      have h1 : ((cNum * (cNum + eNum) : Nat) : Int) = (cNum : Int) * ((cNum : Int) + (eNum : Int)) := by
        simp [Int.ofNat_mul, Int.ofNat_add]
      have h2 : ((2 * Q * Q : Nat) : Int) = 2 * (Q : Int) * (Q : Int) := by
        simp [Int.ofNat_mul]
      omega
    have hc_pos : (0 : Int) < (cNum : Int) := by omega
    have hce : (cNum : Int) * (eNum : Int) < 2 * (Q : Int) * (Q : Int) - (cNum : Int) * (cNum : Int) := by
      rw [Int.mul_add] at hI; omega
    have hmul : (cNum : Int) * ((cNum : Int) * (eNum : Int)) <
                (cNum : Int) * (2 * (Q : Int) * (Q : Int) - (cNum : Int) * (cNum : Int)) := by
      have hpos : 0 < (cNum : Int) * (2 * (Q : Int) * (Q : Int) - (cNum : Int) * (cNum : Int) - (cNum : Int) * (eNum : Int)) :=
        Int.mul_pos hc_pos (by omega)
      rw [Int.mul_sub] at hpos; omega
    -- Identity: (Q^3) - c*(2 Q^2 - c^2) = (c - Q) * (c^2 + c*Q - Q^2) ≥ 0 for c ≥ Q!
    let cI : Int := (cNum : Int)
    let qI : Int := (Q : Int)
    have hfac : qI * qI * qI - cI * (2 * qI * qI - cI * cI) =
                (cI - qI) * (cI * cI + cI * qI - qI * qI) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add]
      have h1 : cI * (2 * qI * qI) = 2 * (cI * (qI * qI)) := by
        rw [Int.mul_assoc 2, Int.mul_left_comm]
      have h2 : cI * (cI * qI) = cI * cI * qI := (Int.mul_assoc _ _ _).symm
      have h3 : qI * (cI * cI) = cI * cI * qI := Int.mul_comm _ _
      have h4 : qI * (cI * qI) = cI * (qI * qI) := by rw [Int.mul_left_comm]
      have h5 : cI * (qI * qI) = qI * qI * cI := Int.mul_comm _ _
      have h6 : qI * (qI * qI) = qI * qI * qI := (Int.mul_assoc _ _ _).symm
      omega
    have hc2_ge_q2 : qI * qI ≤ cI * cI := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have hcq_nn : 0 ≤ cI * qI := Int.mul_nonneg (by omega) (by omega)
    have hdiff_nn : 0 ≤ (cI - qI) * (cI * cI + cI * qI - qI * qI) :=
      Int.mul_nonneg (by omega) (by omega)
    have hle_q3 : cI * (2 * qI * qI - cI * cI) ≤ qI * qI * qI := by omega
    have hle_q3' : (cNum : Int) * (2 * (Q : Int) * (Q : Int) - (cNum : Int) * (cNum : Int)) ≤
                   (Q : Int) * (Q : Int) * (Q : Int) := hle_q3
    have hfinal : (eNum : Int) * (cNum : Int) * (cNum : Int) < (Q : Int) * (Q : Int) * (Q : Int) := by
      have heq : (eNum : Int) * (cNum : Int) * (cNum : Int) = (cNum : Int) * ((cNum : Int) * (eNum : Int)) := by
        rw [Int.mul_comm (eNum : Int) (cNum : Int), Int.mul_comm ((cNum : Int) * (eNum : Int)) (cNum : Int)]
      omega
    have hcastL : ((eNum * cNum * cNum : Nat) : Int) = (eNum : Int) * (cNum : Int) * (cNum : Int) := by
      simp [Int.ofNat_mul]
    have hcastR : ((Q * Q * Q : Nat) : Int) = (Q : Int) * (Q : Int) * (Q : Int) := by
      simp [Int.ofNat_mul]
    omega
  -- Existence of finite T with cNum * cqNum^T < Q * cqDen^T:
  -- Using nat_ratio_contraction with D = cNum (since Q ≥ 1, Q * cqDen^T ≥ cqDen^T > cNum * cqNum^T!)
  refine ⟨hcq_lt, hec2_lt, hc2_lt, ?_⟩
  rcases nat_ratio_contraction cqNum cqDen cNum hcq_lt with ⟨T, hT⟩
  refine ⟨T, ?_⟩
  have h1 : cqDen ^ T ≤ Q * cqDen ^ T := by
    calc cqDen ^ T = 1 * cqDen ^ T := (Nat.one_mul _).symm
      _ ≤ Q * cqDen ^ T := Nat.mul_le_mul_right _ hQ
  omega

/-- **MAIN THEOREM 2B (Logarithmic Nonzero-Retrieval Tradeoff `b = 3a + 11` / `3a + 11 + d`):**
    For `A = a + 3 ≥ 3`, predictor overhead `d ≥ 0`, and `B = 3A + d - 1` (giving `b = B + 3 = 3a + 11 + d`):
    - Balancing `2A + d - x = x - B + A - 2` at `x = (A + B + d + 2) / 2` yields
      `W = (3A + d - B - 2) / 2 = -1/2` (strict decrement `-1/2` per iteration!);
    - Terminal floor is `2A - B = 1 - A - d ≤ -2 < 0`!
    - Therefore iterating `u_{t+1} = max(2 u_t - 1, 2(2A - B))` (scaled by `2`) from `2 u_0 = 2 A`
      reaches **`2 u_{2A + 1} = -1 < 0`** in `2A + 1` iterations (fixed depth independent of `N`!),
      unconditionally excluding `O(N log^a N)` time with `O(N / log^{3a + 11 + d} N)` distinct
      discrepancy addresses! -/
def logRetIter (A B d : Int) : Nat → Int
  | 0 => 2 * A
  | t + 1 => max (logRetIter A B d t + (3 * A + d - B - 2)) (2 * (2 * A - B))

theorem log_retrieval_excludes_3a_plus_11 (a d : Nat) :
    let A : Int := (a : Int) + 3
    let B : Int := 3 * A + (d : Int) - 1
    let b : Int := B + 3
    b = 3 * (a : Int) + 11 + (d : Int) ∧
    (3 * A + (d : Int) - B - 2) = -1 ∧
    2 * (2 * A - B) ≤ -4 ∧
    logRetIter A B (d : Int) (2 * (a + 3) + 1) < 0 := by
  intro A B b
  have hdec : 3 * A + (d : Int) - B - 2 = -1 := by dsimp only [A, B]; omega
  have hfl : 2 * (2 * A - B) ≤ -4 := by dsimp only [A, B]; omega
  have hwalk : ∀ t : Nat, logRetIter A B (d : Int) t ≤ max (2 * A - (t : Int)) (-4) := by
    intro t
    induction t with
    | zero =>
      simp only [logRetIter, Int.sub_zero]
      exact Int.le_max_left _ _
    | succ t ih =>
      simp only [logRetIter, hdec]
      have h1 : logRetIter A B (d : Int) t + -1 ≤ max (2 * A - ((t + 1 : Nat) : Int)) (-4) := by
        have hstep : max (2 * A - (t : Int)) (-4) + -1 ≤ max (2 * A - ((t + 1 : Nat) : Int)) (-4) := by
          have ha : 2 * A - (t : Int) + -1 = 2 * A - ((t + 1 : Nat) : Int) := by omega
          by_cases hc : 2 * A - (t : Int) ≤ -4
          · have hm : max (2 * A - (t : Int)) (-4) = -4 := Int.max_eq_right hc
            rw [hm]; exact Int.le_trans (by omega : (-4 : Int) + -1 ≤ -4) (Int.le_max_right _ _)
          · have hm : max (2 * A - (t : Int)) (-4) = 2 * A - (t : Int) := Int.max_eq_left (by omega)
            rw [hm, ha]; exact Int.le_max_left _ _
        omega
      have h2 : 2 * (2 * A - B) ≤ max (2 * A - ((t + 1 : Nat) : Int)) (-4) :=
        Int.le_trans hfl (Int.le_max_right _ _)
      exact Int.max_le.mpr ⟨h1, h2⟩
  refine ⟨by dsimp only [A, B, b]; omega, hdec, hfl, ?_⟩
  have hfin := hwalk (2 * (a + 3) + 1)
  have hneg : max (2 * A - ((2 * (a + 3) + 1 : Nat) : Int)) (-4) = -1 := by
    have hval : 2 * A - ((2 * (a + 3) + 1 : Nat) : Int) = -1 := by dsimp only [A]; omega
    rw [hval]
    decide
  omega

/-! === Section 4: Exact Rational Mixed-Checkpoint Calculus & Certified `b ≥ 1.71828175 a + 6.15484525` === -/

/-- Top-level stats accumulator for a list of profiles `(work, floor)` (outside to inside):
    returns `(totalElapsed, sumOfCharges, maxCharge)`. -/
def tradeStats : List (Int × Int) → Int → (Int × Int × Int)
  | [], el => (el, 0, 0)
  | (w, fl) :: ps, el =>
    let ch := el + fl
    let (elFin, sV, mV) := tradeStats ps (el + w)
    (elFin, ch + sV, max ch mV)

/-- Inductive closure of all complementary simulation profiles derivable from `(1, 0)`
    under the exact mixed-checkpoint resource rule (`notes/mixed-checkpoint-profiles.md`),
    represented at exact integer scale `S * D` (`S > 0`, `D ≥ 1`) so ZERO rounding occurs! -/
inductive AchievableScaled (cNum pubNum S : Int) (hS : 0 < S) :
    Nat → Int → Int → Prop where
  /-- Initial materialized profile `(1, 0)` = `(S * D / (S * D), 0)` for any positive scale `D > 0`. -/
  | init (D : Nat) (hD : 0 < D) :
      AchievableScaled cNum pubNum S hS D (S * (D : Int)) 0
  /-- Coordinatewise weakening at the same scale `D`. -/
  | weaken {D : Nat} {d f d' f' : Int}
      (h : AchievableScaled cNum pubNum S hS D d f)
      (hd : d ≤ d') (hf : f ≤ f') :
      AchievableScaled cNum pubNum S hS D d' f'
  /-- Exact scale refinement by factor `K > 0`. -/
  | rescale {D K : Nat} (hK : 0 < K) {d f : Int}
      (h : AchievableScaled cNum pubNum S hS D d f) :
      AchievableScaled cNum pubNum S hS (D * K) (d * (K : Int)) (f * (K : Int))
  /-- Exact scale coarsening by factor `K > 0` (`d / (S D K) ≤ d' / (S D)` iff `d ≤ d' * K`). -/
  | coarsen {D K : Nat} (hK : 0 < K) {d f d' f' : Int}
      (h : AchievableScaled cNum pubNum S hS (D * K) d f)
      (hd : d ≤ d' * (K : Int)) (hf : f ≤ f' * (K : Int)) :
      AchievableScaled cNum pubNum S hS D d' f'
  /-- Exact mixed-checkpoint trade at common denominator `S * D` (`D > 0`) on a nonempty list `L`
      of achievable profiles (outside to inside), all satisfying the separated-bound guard! -/
  | trade {D : Nat} (hD : 0 < D) (L : List (Int × Int))
      (hne : L ≠ [])
      (hMem : ∀ p ∈ L, AchievableScaled cNum pubNum S hS D p.1 p.2)
      (hGuard : ∀ p ∈ L, (p.1 = S * (D : Int) ∧ p.2 = 0) ∨ p.1 ≤ pubNum * (D : Int) + p.2)
      (d' F : Int)
      (hStats :
        let (elFin, sumV, maxV) := tradeStats L 0
        let k : Int := (L.length : Int)
        maxV ≤ F ∧
        F - cNum * (D : Int) ≤ d' ∧
        elFin - pubNum * (D : Int) - cNum * (D : Int) ≤ d' ∧
        S * (D : Int) + sumV - k * (cNum * (D : Int)) + elFin ≤ (k + 1) * d') :
      AchievableScaled cNum pubNum S hS D d' F

theorem tradeStats_add_base (L : List (Int × Int)) (el a : Int) (hel : 0 ≤ el) :
    let (d0, s0, m0) := tradeStats L a
    let (d1, s1, m1) := tradeStats L (el + a)
    d1 = el + d0 ∧
    s1 = s0 + (L.length : Int) * el ∧
    m1 ≤ el + m0 := by
  induction L generalizing a with
  | nil =>
    simp [tradeStats, hel]
  | cons p ps ih =>
    rcases p with ⟨w, fl⟩
    simp only [tradeStats]
    have hrec := ih (a + w)
    dsimp only at hrec
    have hadd : el + a + w = el + (a + w) := by omega
    rw [hadd]
    rcases hrec with ⟨hd, hs, hm⟩
    refine ⟨hd, ?_, ?_⟩
    · simp only [List.length_cons]
      have hl : ((ps.length + 1 : Nat) : Int) = (ps.length : Int) + 1 := by omega
      rw [hl, Int.add_mul, Int.one_mul]
      omega
    · have h1 : el + a + fl ≤ el + max (a + fl) (tradeStats ps (a + w)).2.2 := by
        have hle := Int.le_max_left (a + fl) (tradeStats ps (a + w)).2.2; omega
      have h2 : (tradeStats ps (el + (a + w))).2.2 ≤ el + max (a + fl) (tradeStats ps (a + w)).2.2 := by
        have hle := Int.le_max_right (a + fl) (tradeStats ps (a + w)).2.2
        have hm' : (tradeStats ps (el + (a + w))).2.2 ≤ el + (tradeStats ps (a + w)).2.2 := hm
        omega
      exact Int.max_le.mpr ⟨h1, h2⟩

theorem tradeStats_scale (L : List (Int × Int)) (K : Nat) (el : Int) :
    let (d0, s0, m0) := tradeStats L el
    let (d1, s1, m1) := tradeStats (L.map (fun p => (p.1 * (K : Int), p.2 * (K : Int)))) (el * (K : Int))
    d1 = d0 * (K : Int) ∧ s1 = s0 * (K : Int) ∧ m1 = m0 * (K : Int) := by
  induction L generalizing el with
  | nil =>
    simp [tradeStats]
  | cons p ps ih =>
    rcases p with ⟨w, fl⟩
    simp only [List.map_cons, tradeStats]
    have hadd : el * (K : Int) + w * (K : Int) = (el + w) * (K : Int) := (Int.add_mul el w (K : Int)).symm
    rw [hadd]
    have hrec := ih (el + w)
    dsimp only at hrec
    rcases hrec with ⟨hd, hs, hm⟩
    refine ⟨hd, ?_, ?_⟩
    · rw [hs, Int.add_mul, Int.add_mul]
    · rw [hm]
      have hch : el * (K : Int) + fl * (K : Int) = (el + fl) * (K : Int) := (Int.add_mul el fl (K : Int)).symm
      rw [hch]
      have hK_nn : (0 : Int) ≤ (K : Int) := by omega
      by_cases hc : el + fl ≤ (tradeStats ps (el + w)).2.2
      · have hcK : (el + fl) * (K : Int) ≤ (tradeStats ps (el + w)).2.2 * (K : Int) :=
          Int.mul_le_mul_of_nonneg_right hc hK_nn
        rw [Int.max_eq_right hc, Int.max_eq_right hcK]
      · have hc2 : (tradeStats ps (el + w)).2.2 ≤ el + fl := by omega
        have hcK : (tradeStats ps (el + w)).2.2 * (K : Int) ≤ (el + fl) * (K : Int) :=
          Int.mul_le_mul_of_nonneg_right hc2 hK_nn
        rw [Int.max_eq_left hc2, Int.max_eq_left hcK]

/-- **Stage Contraction Theorem (`achievableScaled_stage_contraction`):**
    Fix scale `D = 1` (`S > 0`), cutoff `cNum`, public floor `pubNum`.
    Suppose `(dPrev, fStage)` and every element of `suf` are `AchievableScaled` at scale `1`
    with separated-bound guard `d ≤ pubNum + f`, and:
      - `0 ≤ fStage` and `(suf ≠ [] → dPrev + maxV_suf ≤ fStage)` (floor stability!),
      - `sumD_suf ≤ pubNum + cNum` (endpoint charge guard!),
      - `fStage - cNum ≤ dTarget`, `0 ≤ dTarget ≤ dPrev`,
      - **`K_stage := S + fStage + sumV_suf + sumD_suf - (m + 1) * cNum < dTarget`** (strict slack!).
    Then **`(dTarget, fStage)` is `AchievableScaled` at scale `1`**, proved constructively via
    `nat_bernoulli_strict` with ZERO rounding! -/
theorem achievableScaled_stage_contraction (cNum pubNum S : Int) (hS : 0 < S)
    (dPrev fStage dTarget : Int) (suf : List (Int × Int))
    (hPrev : AchievableScaled cNum pubNum S hS 1 dPrev fStage)
    (hPrevGuard : dPrev ≤ pubNum + fStage)
    (hSufMem : ∀ p ∈ suf, AchievableScaled cNum pubNum S hS 1 p.1 p.2)
    (hSufGuard : ∀ p ∈ suf, p.1 ≤ pubNum + p.2)
    (hF_nn : 0 ≤ fStage)
    (hFloor : suf ≠ [] → dPrev + (tradeStats suf 0).2.2 ≤ fStage)
    (hEnd : dPrev + (tradeStats suf 0).1 ≤ pubNum + cNum)
    (hFlCut : fStage - cNum ≤ dTarget)
    (hT_nn : 0 ≤ dTarget)
    (hT_le : dTarget ≤ dPrev)
    (hStrict : S + fStage + (tradeStats suf 0).2.1 + (tradeStats suf 0).1 -
               ((suf.length : Int) + 1) * cNum < dTarget) :
    AchievableScaled cNum pubNum S hS 1 dTarget fStage := by
  let m : Nat := suf.length
  let M : Nat := m + 2
  have hM_pos : 0 < M := Nat.succ_pos _
  let sumD : Int := (tradeStats suf 0).1
  let sumV : Int := (tradeStats suf 0).2.1
  let maxV : Int := (tradeStats suf 0).2.2
  let K : Int := S + fStage + sumV + sumD - ((m : Int) + 1) * cNum
  have hK_lt : K < dTarget := hStrict
  let dSeq : Nat → Int := fun t =>
    K * ((M ^ t : Nat) : Int) + (((m + 1) ^ t : Nat) : Int) * (dPrev - K)
  have hd_init : dSeq 0 = dPrev := by dsimp only [dSeq]; simp; omega
  have hd_le_prev : ∀ t, dSeq t ≤ dPrev * ((M ^ t : Nat) : Int) := by
    intro t
    dsimp only [dSeq]
    have hpow_le : (m + 1) ^ t ≤ M ^ t := by
      have hmono : ∀ (e x y : Nat), x ≤ y → x ^ e ≤ y ^ e := by
        intro e x y hxy; induction e with
        | zero => exact Nat.le_refl 1
        | succ e ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih hxy
      exact hmono t (m + 1) M (by dsimp only [M]; omega)
    have hmul : (((m + 1) ^ t : Nat) : Int) * (dPrev - K) ≤ ((M ^ t : Nat) : Int) * (dPrev - K) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hmul' : (((m + 1) ^ t : Nat) : Int) * (dPrev - K) ≤
        ((M ^ t : Nat) : Int) * dPrev - ((M ^ t : Nat) : Int) * K := by
      rw [← Int.mul_sub]; exact hmul
    have hc1 : dPrev * ((M ^ t : Nat) : Int) = ((M ^ t : Nat) : Int) * dPrev := Int.mul_comm _ _
    have hc2 : K * ((M ^ t : Nat) : Int) = ((M ^ t : Nat) : Int) * K := Int.mul_comm _ _
    rw [hc1, hc2]
    omega
  have hIter : ∀ t,
      AchievableScaled cNum pubNum S hS (M ^ t)
        (max (dSeq t) (dTarget * ((M ^ t : Nat) : Int))) (fStage * ((M ^ t : Nat) : Int)) := by
    intro t
    induction t with
    | zero =>
      simp only [Nat.pow_zero, hd_init]
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [h1, Int.mul_one, Int.mul_one, Int.max_eq_left hT_le]
      exact hPrev
    | succ t ih =>
      have hMt_pos : 0 < M ^ t := Nat.pow_pos hM_pos
      let curD : Int := max (dSeq t) (dTarget * ((M ^ t : Nat) : Int))
      have hcur_le : curD ≤ dPrev * ((M ^ t : Nat) : Int) :=
        Int.max_le.mpr ⟨hd_le_prev t, Int.mul_le_mul_of_nonneg_right hT_le (by omega)⟩
      have hcur_nn : 0 ≤ curD :=
        Int.le_trans (Int.mul_nonneg hT_nn (by omega)) (Int.le_max_right _ _)
      have hpow_eq : M ^ (t + 1) = M ^ t * M := Nat.pow_succ M t
      have hOuter : AchievableScaled cNum pubNum S hS (M ^ (t + 1))
          (curD * (M : Int)) (fStage * ((M ^ (t + 1) : Nat) : Int)) := by
        have hr := AchievableScaled.rescale hM_pos ih
        have hfeq : fStage * ((M ^ (t + 1) : Nat) : Int) = fStage * ((M ^ t : Nat) : Int) * (M : Int) := by
          rw [hpow_eq, Int.mul_assoc]; simp [Int.ofNat_mul]
        rw [hfeq, hpow_eq]
        exact hr
      let K_scale : Nat := M ^ (t + 1)
      have hKs_pos : 0 < K_scale := Nat.pow_pos hM_pos
      let sufScaled : List (Int × Int) := suf.map (fun p => (p.1 * (K_scale : Int), p.2 * (K_scale : Int)))
      have hSufScaledMem : ∀ p ∈ sufScaled,
          AchievableScaled cNum pubNum S hS K_scale p.1 p.2 := by
        intro p hp
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        have h1 := AchievableScaled.rescale hKs_pos (hSufMem q hq)
        have h1eq : 1 * K_scale = K_scale := Nat.one_mul K_scale
        rw [h1eq] at h1
        exact h1
      let L : List (Int × Int) := (curD * (M : Int), fStage * (K_scale : Int)) :: sufScaled
      have hL_ne : L ≠ [] := List.cons_ne_nil _ _
      have hL_mem : ∀ p ∈ L, AchievableScaled cNum pubNum S hS K_scale p.1 p.2 := by
        intro p hp
        dsimp only [L] at hp
        cases hp with
        | head => exact hOuter
        | tail _ hpt => exact hSufScaledMem p hpt
      have hL_guard : ∀ p ∈ L,
          (p.1 = S * (K_scale : Int) ∧ p.2 = 0) ∨ p.1 ≤ pubNum * (K_scale : Int) + p.2 := by
        intro p hp
        right
        dsimp only [L] at hp
        cases hp with
        | head =>
          dsimp only
          have h1 : curD * (M : Int) ≤ dPrev * ((M ^ t : Nat) : Int) * (M : Int) :=
            Int.mul_le_mul_of_nonneg_right hcur_le (by omega)
          have h2 : dPrev * ((M ^ t : Nat) : Int) * (M : Int) = dPrev * (K_scale : Int) := by
            dsimp only [K_scale]; rw [hpow_eq, Int.mul_assoc]; simp [Int.ofNat_mul]
          have h3 : dPrev * (K_scale : Int) ≤ (pubNum + fStage) * (K_scale : Int) :=
            Int.mul_le_mul_of_nonneg_right hPrevGuard (by omega)
          rw [Int.add_mul] at h3
          omega
        | tail _ hpt =>
          rcases List.mem_map.mp hpt with ⟨q, hq, rfl⟩
          dsimp only
          have hg := hSufGuard q hq
          have hm := Int.mul_le_mul_of_nonneg_right hg (by omega : (0 : Int) ≤ (K_scale : Int))
          rw [Int.add_mul] at hm
          exact hm
      apply AchievableScaled.trade hKs_pos L hL_ne hL_mem hL_guard
        (max (dSeq (t + 1)) (dTarget * (K_scale : Int))) (fStage * (K_scale : Int))
      have hsc := tradeStats_scale suf K_scale 0
      simp only [Int.zero_mul] at hsc
      rcases hsc with ⟨hscD, hscV, hscM⟩
      have hadd := tradeStats_add_base sufScaled (curD * (M : Int)) 0
        (Int.mul_nonneg hcur_nn (by omega))
      simp only [Int.add_zero] at hadd
      rcases hadd with ⟨haddD, haddV, haddM⟩
      have hlen_suf : sufScaled.length = m := by simp [sufScaled, m]
      have hlen_L : L.length = m + 1 := by dsimp only [L]; simp [hlen_suf]
      have hts : tradeStats L 0 =
          ((tradeStats sufScaled (curD * (M : Int))).1,
           fStage * (K_scale : Int) + (tradeStats sufScaled (curD * (M : Int))).2.1,
           max (fStage * (K_scale : Int)) (tradeStats sufScaled (curD * (M : Int))).2.2) := by
        dsimp only [L]
        simp only [tradeStats, Int.zero_add]
      rw [hts]
      dsimp only
      rw [haddD, haddV, hscD, hscV, hlen_suf, hlen_L]
      have hK_pow_eq : ((M ^ (t + 1) : Nat) : Int) = ((M ^ t : Nat) : Int) * (M : Int) := by
        rw [hpow_eq]; simp [Int.ofNat_mul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply Int.max_le.mpr
        refine ⟨Int.le_refl _, ?_⟩
        have hm1 : (tradeStats sufScaled (curD * (M : Int))).2.2 ≤
                   curD * (M : Int) + (tradeStats suf 0).2.2 * (K_scale : Int) := by
          rw [hscM] at haddM; exact haddM
        cases hsuf : suf with
        | nil =>
          dsimp only [sufScaled]; rw [hsuf]; simp [tradeStats]
          exact Int.mul_nonneg hF_nn (by omega)
        | cons u us =>
          have hfl := hFloor (by rw [hsuf]; exact List.cons_ne_nil u us)
          have h1 : curD * (M : Int) ≤ dPrev * (K_scale : Int) := by
            have hm := Int.mul_le_mul_of_nonneg_right hcur_le (by omega : (0 : Int) ≤ (M : Int))
            have heq : dPrev * ((M ^ t : Nat) : Int) * (M : Int) = dPrev * (K_scale : Int) := by
              dsimp only [K_scale]; rw [hK_pow_eq, Int.mul_assoc]
            omega
          have h2 : (dPrev + (tradeStats suf 0).2.2) * (K_scale : Int) ≤ fStage * (K_scale : Int) :=
            Int.mul_le_mul_of_nonneg_right hfl (by omega)
          rw [Int.add_mul] at h2
          omega
      · have h1 : (fStage - cNum) * (K_scale : Int) ≤ dTarget * (K_scale : Int) :=
          Int.mul_le_mul_of_nonneg_right hFlCut (by omega)
        rw [Int.sub_mul] at h1
        exact Int.le_trans h1 (Int.le_max_right _ _)
      · have hcurM_le : curD * (M : Int) ≤ dPrev * (K_scale : Int) := by
          have hm := Int.mul_le_mul_of_nonneg_right hcur_le (by omega : (0 : Int) ≤ (M : Int))
          have heq : dPrev * ((M ^ t : Nat) : Int) * (M : Int) = dPrev * (K_scale : Int) := by
            dsimp only [K_scale]; rw [hK_pow_eq, Int.mul_assoc]
          omega
        have h0_le : 0 ≤ dTarget * (K_scale : Int) := Int.mul_nonneg hT_nn (by omega)
        have hle_end : (dPrev + (tradeStats suf 0).1) * (K_scale : Int) ≤ (pubNum + cNum) * (K_scale : Int) :=
          Int.mul_le_mul_of_nonneg_right hEnd (by omega)
        rw [Int.add_mul, Int.add_mul] at hle_end
        have hneg : curD * (M : Int) + (tradeStats suf 0).1 * (K_scale : Int) -
                    pubNum * (K_scale : Int) - cNum * (K_scale : Int) ≤ 0 := by omega
        exact Int.le_trans (Int.le_trans hneg h0_le) (Int.le_max_right _ _)
      · have hLHS :
            S * (K_scale : Int) +
              (fStage * (K_scale : Int) + ((tradeStats suf 0).2.1 * (K_scale : Int) + (m : Int) * (curD * (M : Int)))) -
              ((m + 1 : Nat) : Int) * (cNum * (K_scale : Int)) +
              (curD * (M : Int) + (tradeStats suf 0).1 * (K_scale : Int)) =
            (M : Int) * (K * ((M ^ t : Nat) : Int) + ((m : Int) + 1) * curD) := by
          have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
          have hM_def : (M : Int) = (m : Int) + 2 := by dsimp only [M]; omega
          have hK_exp : K * (K_scale : Int) =
              S * (K_scale : Int) + fStage * (K_scale : Int) +
              (tradeStats suf 0).2.1 * (K_scale : Int) + (tradeStats suf 0).1 * (K_scale : Int) -
              ((m : Int) + 1) * cNum * (K_scale : Int) := by
            dsimp only [K, sumD, sumV]
            rw [Int.sub_mul, Int.add_mul, Int.add_mul, Int.add_mul]
          have hKM : (M : Int) * (K * ((M ^ t : Nat) : Int)) = K * (K_scale : Int) := by
            dsimp only [K_scale]
            rw [hK_pow_eq, Int.mul_comm ((M ^ t : Nat) : Int) (M : Int), ← Int.mul_assoc,
                Int.mul_comm (M : Int) K, Int.mul_assoc]
          have hcur_term : (m : Int) * (curD * (M : Int)) + curD * (M : Int) =
                           (M : Int) * (((m : Int) + 1) * curD) := by
            rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_comm (M : Int) curD]
            have h1 : (M : Int) * ((m : Int) * curD) = (m : Int) * (curD * (M : Int)) := by
              rw [Int.mul_comm (M : Int) ((m : Int) * curD), Int.mul_assoc]
            omega
          rw [Int.mul_add, hKM, hK_exp, hm1, Int.mul_assoc ((m : Int) + 1) cNum (K_scale : Int)]
          omega
        rw [hLHS]
        have hm2 : (((m + 1 : Nat) : Int) + 1) = (M : Int) := by dsimp only [M]; omega
        rw [hm2]
        apply Int.mul_le_mul_of_nonneg_left _ (by omega)
        by_cases hcase : dTarget * ((M ^ t : Nat) : Int) ≤ dSeq t
        · have hcur_eq : curD = dSeq t := Int.max_eq_left hcase
          rw [hcur_eq]
          have hrec_dSeq : K * ((M ^ t : Nat) : Int) + ((m : Int) + 1) * dSeq t = dSeq (t + 1) := by
            dsimp only [dSeq]
            rw [Int.mul_add, hK_pow_eq]
            have hM_eq : (M : Int) = 1 + ((m : Int) + 1) := by dsimp only [M]; omega
            have h1 : K * (((M ^ t : Nat) : Int) * (M : Int)) =
                      K * ((M ^ t : Nat) : Int) + ((m : Int) + 1) * (K * ((M ^ t : Nat) : Int)) := by
              rw [hM_eq, Int.mul_add ((M ^ t : Nat) : Int) 1, Int.mul_one, Int.mul_add,
                  Int.mul_comm ((M ^ t : Nat) : Int) ((m : Int) + 1), ← Int.mul_assoc,
                  Int.mul_comm K ((m : Int) + 1), Int.mul_assoc]
            have h2 : (((m + 1) ^ (t + 1) : Nat) : Int) =
                      ((m : Int) + 1) * (((m + 1) ^ t : Nat) : Int) := by
              rw [Nat.pow_succ, Nat.mul_comm]; simp [Int.ofNat_mul, Int.ofNat_add]
            rw [h1, h2, Int.mul_assoc]
            omega
          rw [hrec_dSeq]
          exact Int.le_max_left _ _
        · have hcur_eq : curD = dTarget * ((M ^ t : Nat) : Int) := Int.max_eq_right (by omega)
          rw [hcur_eq]
          have hle_T : K * ((M ^ t : Nat) : Int) + ((m : Int) + 1) * (dTarget * ((M ^ t : Nat) : Int)) ≤
                       dTarget * (K_scale : Int) := by
            have hK_le : K * ((M ^ t : Nat) : Int) ≤ dTarget * ((M ^ t : Nat) : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            have hsum : dTarget * ((M ^ t : Nat) : Int) + ((m : Int) + 1) * (dTarget * ((M ^ t : Nat) : Int)) =
                        dTarget * (K_scale : Int) := by
              dsimp only [K_scale]
              rw [hK_pow_eq]
              have hM_eq : (M : Int) = 1 + ((m : Int) + 1) := by dsimp only [M]; omega
              rw [hM_eq, Int.mul_add ((M ^ t : Nat) : Int) 1, Int.mul_one, Int.mul_add,
                  Int.mul_comm ((M ^ t : Nat) : Int) ((m : Int) + 1),
                  Int.mul_left_comm dTarget ((m : Int) + 1)]
            omega
          exact Int.le_trans hle_T (Int.le_max_right _ _)
  let D_nat : Nat := Int.toNat (dPrev - K)
  have hD_cast : (D_nat : Int) = dPrev - K := by dsimp only [D_nat]; omega
  rcases nat_ratio_contraction (m + 1) M D_nat (by dsimp only [M]; omega) with ⟨T, hT⟩
  have hdSeq_le : dSeq T ≤ dTarget * ((M ^ T : Nat) : Int) := by
    dsimp only [dSeq]
    have hT_int : (dPrev - K) * (((m + 1) ^ T : Nat) : Int) < ((M ^ T : Nat) : Int) := by
      have hc : ((D_nat * (m + 1) ^ T : Nat) : Int) < ((M ^ T : Nat) : Int) := by omega
      simp only [Int.ofNat_mul, hD_cast] at hc
      exact hc
    have hgap_ge : ((M ^ T : Nat) : Int) ≤ (dTarget - K) * ((M ^ T : Nat) : Int) := by
      calc ((M ^ T : Nat) : Int) = 1 * ((M ^ T : Nat) : Int) := (Int.one_mul _).symm
        _ ≤ (dTarget - K) * ((M ^ T : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.mul_comm (((m + 1) ^ T : Nat) : Int) (dPrev - K)]
    rw [Int.sub_mul] at hgap_ge
    omega
  have hFinalT := hIter T
  have hmaxT : max (dSeq T) (dTarget * ((M ^ T : Nat) : Int)) = dTarget * ((M ^ T : Nat) : Int) :=
    Int.max_eq_right hdSeq_le
  rw [hmaxT] at hFinalT
  have hFinalT' : AchievableScaled cNum pubNum S hS (1 * M ^ T)
      (dTarget * ((M ^ T : Nat) : Int)) (fStage * ((M ^ T : Nat) : Int)) := by
    simpa only [Nat.one_mul] using hFinalT
  exact AchievableScaled.coarsen (Nat.pow_pos hM_pos) hFinalT' (Int.le_refl _) (Int.le_refl _)

/-! === Exact 8-Stage + 11-Copy Kernel-Verified Upper Certificate at `c = 0.71828175` (`b = 6.15484525`) === -/

def S_cert : Int := 30000000000
def C_cert : Int := 21548452500   -- 0.71828175 * S_cert
def P_cert : Int := 20000000000   -- (2 / 3) * S_cert  (valid for ALL a ≥ 0 since (a+2)/(a+3) ≥ 2/3!)

theorem hS_cert_pos : 0 < S_cert := by decide

-- Exact 8 stage profiles `(d_i, f_i)` at scale `S_cert = 3 * 10^10`:
def st0 : Int × Int := (8451547501, 0)
def st1 : Int × Int := (3806190003, 8451547501)
def st2 : Int × Int := (2127855013, 12257737504)
def st3 : Int × Int := (1348560069, 14385592517)
def st4 : Int × Int := (928500431,  15734152586)
def st5 : Int × Int := (685203103,  16662653017)
def st6 : Int × Int := (540711695,  17347856120)
def st7 : Int × Int := (125097180,  17888567815)

/-- **MAIN THEOREM 3A (Kernel-Verified Sharp Time-Space Band `b ≥ 1.71828175 a + 6.15484525`):**
    At `c = 71828175 / 100000000` and `pub = 2 / 3` (which holds for EVERY `a ≥ 0`, since
    `p/A = (a + 2)/(a + 3) ≥ 2/3` and `b = (1 + c) a + 4 + 3 c = 1.71828175 a + 6.15484525`!),
    applying the exact mixed-checkpoint rule across all 8 stages (`st0..st7`) followed by
    11 copies of `st7` derives a **STRICTLY NEGATIVE WORK EXPONENT (`-2002317655 / (12 · 3e10) < -1/200 < 0`)**
    in the Lean 4 kernel with ZERO rounding and ZERO gaps! -/
theorem mixed_checkpoint_6_15484525_certified :
    ∃ (D : Nat) (_ : 0 < D) (dFin fFin : Int),
      AchievableScaled C_cert P_cert S_cert hS_cert_pos D dFin fFin ∧
      200 * dFin < -(S_cert * (D : Int)) := by
  -- Step 0a: One initial trade on `[(S_cert, 0)]` drops work from `3e10` to `19225773750 ≤ P_cert`!
  have hInit1 : AchievableScaled C_cert P_cert S_cert hS_cert_pos 1 19225773750 0 := by
    apply AchievableScaled.trade Nat.zero_lt_one [(S_cert, 0)] (List.cons_ne_nil _ _)
    · intro p hp; cases hp with
      | head => exact AchievableScaled.init 1 Nat.zero_lt_one
      | tail _ h => cases h
    · intro p hp; cases hp with
      | head => left; exact ⟨by decide, rfl⟩
      | tail _ h => cases h
    · decide
  -- Stage 0: suf = [] -> st0 = (8451547501, 0)
  have hSt0 : AchievableScaled C_cert P_cert S_cert hS_cert_pos 1 st0.1 st0.2 :=
    achievableScaled_stage_contraction C_cert P_cert S_cert hS_cert_pos 19225773750 st0.2 st0.1 []
      hInit1 (by decide) (fun _ h => nomatch h) (fun _ h => nomatch h)
      (by decide) (fun h => absurd rfl h) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Stage 1: suf = [st0] -> st1
  have hSt1 : AchievableScaled C_cert P_cert S_cert hS_cert_pos 1 st1.1 st1.2 :=
    achievableScaled_stage_contraction C_cert P_cert S_cert hS_cert_pos st0.1 st1.2 st1.1 [st0]
      (AchievableScaled.weaken hSt0 (Int.le_refl _) (by decide)) (by decide)
      (fun p hp => by cases hp with | head => exact hSt0 | tail _ h => cases h)
      (fun p hp => by cases hp with | head => decide | tail _ h => cases h)
      (by decide) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Stage 2: suf = [st1, st0] -> st2
  have hSt2 : AchievableScaled C_cert P_cert S_cert hS_cert_pos 1 st2.1 st2.2 :=
    achievableScaled_stage_contraction C_cert P_cert S_cert hS_cert_pos st1.1 st2.2 st2.1 [st1, st0]
      (AchievableScaled.weaken hSt1 (Int.le_refl _) (by decide)) (by decide)
      (fun p hp => by
        cases hp with | head => exact hSt1 | tail _ hp =>
        cases hp with | head => exact hSt0 | tail _ h => cases h)
      (fun p hp => by
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ h => cases h)
      (by decide) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Stage 3: suf = [st2, st1, st0] -> st3
  have hSt3 : AchievableScaled C_cert P_cert S_cert hS_cert_pos 1 st3.1 st3.2 :=
    achievableScaled_stage_contraction C_cert P_cert S_cert hS_cert_pos st2.1 st3.2 st3.1 [st2, st1, st0]
      (AchievableScaled.weaken hSt2 (Int.le_refl _) (by decide)) (by decide)
      (fun p hp => by
        cases hp with | head => exact hSt2 | tail _ hp =>
        cases hp with | head => exact hSt1 | tail _ hp =>
        cases hp with | head => exact hSt0 | tail _ h => cases h)
      (fun p hp => by
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ h => cases h)
      (by decide) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Stage 4: suf = [st3, st2, st1, st0] -> st4
  have hSt4 : AchievableScaled C_cert P_cert S_cert hS_cert_pos 1 st4.1 st4.2 :=
    achievableScaled_stage_contraction C_cert P_cert S_cert hS_cert_pos st3.1 st4.2 st4.1 [st3, st2, st1, st0]
      (AchievableScaled.weaken hSt3 (Int.le_refl _) (by decide)) (by decide)
      (fun p hp => by
        cases hp with | head => exact hSt3 | tail _ hp =>
        cases hp with | head => exact hSt2 | tail _ hp =>
        cases hp with | head => exact hSt1 | tail _ hp =>
        cases hp with | head => exact hSt0 | tail _ h => cases h)
      (fun p hp => by
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ h => cases h)
      (by decide) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Stage 5: suf = [st4, st3, st2, st1, st0] -> st5
  have hSt5 : AchievableScaled C_cert P_cert S_cert hS_cert_pos 1 st5.1 st5.2 :=
    achievableScaled_stage_contraction C_cert P_cert S_cert hS_cert_pos st4.1 st5.2 st5.1 [st4, st3, st2, st1, st0]
      (AchievableScaled.weaken hSt4 (Int.le_refl _) (by decide)) (by decide)
      (fun p hp => by
        cases hp with | head => exact hSt4 | tail _ hp =>
        cases hp with | head => exact hSt3 | tail _ hp =>
        cases hp with | head => exact hSt2 | tail _ hp =>
        cases hp with | head => exact hSt1 | tail _ hp =>
        cases hp with | head => exact hSt0 | tail _ h => cases h)
      (fun p hp => by
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ h => cases h)
      (by decide) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Stage 6: suf = [st5, st4, st3, st1, st0] -> st6 (omits st2 as in notes/mixed-checkpoint-profiles.md!)
  have hSt6 : AchievableScaled C_cert P_cert S_cert hS_cert_pos 1 st6.1 st6.2 :=
    achievableScaled_stage_contraction C_cert P_cert S_cert hS_cert_pos st5.1 st6.2 st6.1 [st5, st4, st3, st1, st0]
      (AchievableScaled.weaken hSt5 (Int.le_refl _) (by decide)) (by decide)
      (fun p hp => by
        cases hp with | head => exact hSt5 | tail _ hp =>
        cases hp with | head => exact hSt4 | tail _ hp =>
        cases hp with | head => exact hSt3 | tail _ hp =>
        cases hp with | head => exact hSt1 | tail _ hp =>
        cases hp with | head => exact hSt0 | tail _ h => cases h)
      (fun p hp => by
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ h => cases h)
      (by decide) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Stage 7: suf = [st6, st5, st4, st3, st1, st0] -> st7
  have hSt7 : AchievableScaled C_cert P_cert S_cert hS_cert_pos 1 st7.1 st7.2 :=
    achievableScaled_stage_contraction C_cert P_cert S_cert hS_cert_pos st6.1 st7.2 st7.1
      [st6, st5, st4, st3, st1, st0]
      (AchievableScaled.weaken hSt6 (Int.le_refl _) (by decide)) (by decide)
      (fun p hp => by
        cases hp with | head => exact hSt6 | tail _ hp =>
        cases hp with | head => exact hSt5 | tail _ hp =>
        cases hp with | head => exact hSt4 | tail _ hp =>
        cases hp with | head => exact hSt3 | tail _ hp =>
        cases hp with | head => exact hSt1 | tail _ hp =>
        cases hp with | head => exact hSt0 | tail _ h => cases h)
      (fun p hp => by
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ hp =>
        cases hp with | head => decide | tail _ h => cases h)
      (by decide) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let L11 : List (Int × Int) := [st7, st7, st7, st7, st7, st7, st7, st7, st7, st7, st7]
  have hFin : AchievableScaled C_cert P_cert S_cert hS_cert_pos 1
      (-166859804) (st7.2 + 10 * st7.1) := by
    apply AchievableScaled.trade Nat.zero_lt_one L11 (List.cons_ne_nil _ _)
    · intro p hp
      have hmem : p = st7 := by
        dsimp only [L11] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hmem]; exact hSt7
    · intro p hp
      right
      have hmem : p = st7 := by
        dsimp only [L11] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hmem]; decide
    · decide
  exact ⟨1, Nat.zero_lt_one, -166859804, st7.2 + 10 * st7.1, hFin, by decide⟩

/-- **MAIN THEOREM 3B (Adjacent-Swap Monotonicity for Lower-Endpoint Floor):**
    In any mixed-checkpoint tuple, swapping an adjacent pair `(d, f), (t, g)` with `t ≤ d`
    and `f ≤ g` weakly reduces BOTH the maximum list charge AND the sum of list charges while
    preserving total elapsed time `elapsed + d + t`! -/
theorem mixed_checkpoint_adjacent_swap_mono (elapsed d f t g : Int)
    (ht : 0 ≤ t) (hwork : t ≤ d) (hfloor : f ≤ g) :
    max (elapsed + g) (elapsed + t + f) ≤ max (elapsed + f) (elapsed + d + g) ∧
    (elapsed + g) + (elapsed + t + f) ≤ (elapsed + f) + (elapsed + d + g) ∧
    elapsed + t + d = elapsed + d + t := by
  refine ⟨?_, by omega, by omega⟩
  have hupper := Int.le_max_right (elapsed + f) (elapsed + d + g)
  exact Int.max_le.mpr ⟨Int.le_trans (by omega) hupper, Int.le_trans (by omega) hupper⟩

/-! === Section 5: Live Kernel-Verified Witnesses (`decide`) === -/

/-- Live concrete adaptive RAM with a stateful counter predictor (`predict ps _ a = ps + a`):
    - Step 0: store 99 at address 5
    - Step 1: load address 5 -> if reply == 99 then halt(1) else halt(0)
    With `keep = fun _ => false` (forged empty support!), projected run gets `pred = 0 + 5 = 5 ≠ 99`
    and rejects (`finish = 0`), while `runWatch` at `w = 5` catches the exact discrepancy (`true`)! -/
def sampleRamOp : Nat → RamOp Nat
  | 0 => .store 5 99 1
  | 1 => .load 5 (fun v => if v == 99 then 2 else 3)
  | s => .pure s

def samplePred : Predictor Nat Nat :=
  ⟨fun ps _ a => ps + a, fun ps _ _ r => ps + r⟩

/-- **Live Kernel-Verified Witnesses (`decide`):**
    1. Stateful-predictor `runWatch` catches forged empty support at `w = 5`, while honest
       support `keep = (· == 5)` accepts with zero errors;
    2. Polynomial retrieval endpoints: `c = 6/5, e = 6/15` (`c(c+e) < 2`), `c = 4/3, e = 1/7` (`c(c+e) < 2`);
    3. Logarithmic retrieval bound `logRetIter` hits `-1 < 0` for `a = 0` (`b = 11`) and `a = 2` (`b = 17`);
    4. Exact sharp `b = 6.15484525` (`c = 0.71828175`) vs `b = 6.15475` (`c = 0.71825`) interval width `0.00009525`! -/
theorem sample_nonzero_retrieval_and_mixed_profile_verified :
    ((runPred sampleRamOp samplePred allAddrs 2 0 0 (fun _ => 0)).finish = 2) ∧
    ((runPred sampleRamOp samplePred (fun _ => false) 2 0 0 (fun _ => 0)).finish = 3) ∧
    (runWatch sampleRamOp samplePred (fun _ => false) 5 2 0 0 (fun _ => 0) 0 = true) ∧
    (runWatch sampleRamOp samplePred (fun a => a == 5) 5 2 0 0 (fun _ => 0) 0 = false) ∧
    (18 * (18 + 6) < 2 * 15 * 15) ∧
    (28 * (28 + 3) < 2 * 21 * 21) ∧
    (logRetIter 3 8 0 7 < 0) ∧
    (logRetIter 5 14 0 11 < 0) ∧
    (4 * 100000000 + 3 * 71828175 = 615484525) ∧
    (4 * 100000000 + 3 * 71825000 = 615475000) ∧
    (615484525 - 615475000 = 9525) := by
  decide

end NonzeroWorkRetrievalAndMixedProfileBand
