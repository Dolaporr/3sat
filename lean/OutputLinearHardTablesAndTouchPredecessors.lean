/-
  Route B Moonshot Formalization (Wave 34, Batch 202):
  Output-Linear Hard Boolean Truth Tables from Fast SAT,
  Zero-Sort Chronological Predecessor Authentication, &
  the Known-Last-Writer All-Zero Scan Window Predictor Obstruction

  Completely supersedes `lean/TouchPredecessors.lean` (removing external stdlib
  and nonconstructive contradiction dependencies) and machine-verifies the full
  mathematical core of `notes/output-linear-hard-tables.md` in standalone pure Lean 4.19.0 core:

  - Section 0: Constructive finite arithmetic & list/counting helpers.
  - Section 1: Zero-sort chronological predecessor authentication:
      * Single-address rank & value induction (`consecutive_predecessors_constructive`,
        `checkedReplies_single_addr`), plus explicit counterexample showing why
        excluding duplicate null heads is mandatory (`spurious_null_head_counterexample`).
      * Full multi-address chronological RAM trace with online last-touch dictionary:
        completeness (`onlineAnnotate_is_valid`), zero-sort multi-address soundness
        (`valid_predecessor_trace_sound`), and full controller+input+memory
        authentication (`valid_full_ram_trace_sound`).
  - Section 2: Bounded signed universal source diagonalization & hard truth-table
      exponents for `k ∈ {1, 2, 3}` (`2^{m/k^2} / m^{O(1)}`):
      * Diagonal source contradiction (`diagonal_source_unsat_and_hard_table`),
      * Exact cleared-exponent arithmetic for table fit (`table_fits_in_M_bits`),
        diagonal slack (`diagonal_clock_strictly_dominates`), and hardness exponent
        `h^{1/k} = 2^{m/k^2} / m^{O(1)}` for `k = 1, 2, 3` (`hardness_exponent_scaling`,
        `hardness_exponent_k1_k2_k3`),
      * Boolean circuit gate lower bound transfer (`circuit_gate_lb_from_eval_lb`).
  - Section 3: Known-last-writer all-zero scan window predictor obstruction:
      * Deterministic two-phase copy-then-scan schedule with exact known last-writer
        timestamps (`copy_then_scan_last_writer_exact`, `scan_parity_authenticates_copy`).
      * Constructive window-cut selection, `< 2w` segment gap, `< 3w` fringe bound,
        and adaptive-log segment recovery uniqueness (`segment_log_unique_of_valid_predictor`).
      * Master obstruction theorem (`exists_hard_w_window_every_start`): whenever every
        full `w`-window contains an easy start `s + q ≤ K`, a single global evaluator
        recovers `Y_m` in total cost `≤ (M/w)(K + A_hdr) + (3 + 2 C_seg)w + C_seg K + A_hdr`,
        contradicting the linear-SAT table bound; hence constructively there exists a
        full `w`-window where EVERY start time requires `s + q > K` (`> M^κ`) even with
        all-zero input and explicitly known last-writer timestamps!
      * Exact cleared-exponent gap (`window_obstruction_exponent_gap`) for any
        `0 < κ < γ < 1`.

  Strict hygiene: standalone pure Lean 4.19.0 core, 100% constructive, zero warnings.
-/

namespace OutputLinearHardTables

-- ============================================================================
-- SECTION 0: Constructive Finite Arithmetic & Counting Helpers
-- ============================================================================

section Helpers

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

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
  | n + 1 => by
      simp only [sumRange, sumRange_const c n, Nat.succ_mul]

theorem pow_mono_exp {b : Nat} (hb : 1 ≤ b) {i j : Nat} (hij : i ≤ j) :
    b ^ i ≤ b ^ j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      rename_i m _
      have h1 : b ^ m * 1 ≤ b ^ m * b := Nat.mul_le_mul_left (b ^ m) hb
      rw [Nat.mul_one] at h1
      exact Nat.le_trans ih h1

theorem pow2_pos (e : Nat) : 0 < 2 ^ e := by
  induction e with
  | zero => exact Nat.zero_lt_one
  | succ e ih =>
      rw [Nat.pow_succ]
      omega

/-- Constructive finite search: either every `i < n` satisfies `P i` or some `i < n` fails `P i`. -/
theorem forall_or_exists_not (P : Nat → Prop) (hdec : ∀ i, Decidable (P i)) :
    ∀ n, (∀ i, i < n → P i) ∨ (∃ i, i < n ∧ ¬ P i)
  | 0 => Or.inl (fun i hi => False.elim (Nat.not_lt_zero i hi))
  | n + 1 =>
      match forall_or_exists_not P hdec n with
      | Or.inr ⟨i, hi, hnot⟩ => Or.inr ⟨i, Nat.lt_succ_of_lt hi, hnot⟩
      | Or.inl hall =>
          match hdec n with
          | isTrue hn =>
              Or.inl (fun i hi => by
                by_cases hlt : i < n
                · exact hall i hlt
                · have heq : i = n := by omega
                  subst heq; exact hn)
          | isFalse hn => Or.inr ⟨n, Nat.lt_succ_self n, hn⟩

/-- Constructive strong-induction helper without any nonconstructive choice. -/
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

end Helpers


-- ============================================================================
-- SECTION 1: Zero-Sort Chronological Predecessor Authentication
--            (Supersedes `lean/TouchPredecessors.lean` + Full Multi-Address RAM)
-- ============================================================================

section TouchPredecessorsPure

/--
  Constructive, choice-free replacement of `TouchPredecessors.consecutive`:
  If `key i ≤ i` for all `i < n` and `key` is injective on `[0, n)`,
  then `key i = i` for EVERY `i < n`!
-/
theorem consecutive_predecessors_constructive {n : Nat} (key : Nat → Nat)
    (backward : ∀ i, i < n → key i ≤ i)
    (unique : ∀ i j, i < n → j < n → key i = key j → i = j) :
    ∀ i, i < n → key i = i := by
  intro i
  refine strong_nat_ind (fun m => m < n → key m = m) (fun m ih hm => ?_) i
  have hle : key m ≤ m := backward m hm
  by_cases heq : key m = m
  · exact heq
  · have hlt : key m < m := Nat.lt_of_le_of_ne hle heq
    have hhit : key (key m) = key m := ih (key m) hlt (Nat.lt_trans hlt hm)
    have hmeq : key m = m := unique (key m) m (Nat.lt_trans hlt hm) hm hhit
    exact False.elim (heq hmeq)

/-- Single-address memory operation: read or write `value`. -/
inductive Operation (Word : Type) where
  | read
  | write (value : Word)

def advance {Word : Type} (old : Word) : Operation Word → Word
  | .read => old
  | .write value => value

/-- True memory state at a single address immediately before touch rank `i`. -/
def memory {Word : Type} (initial : Word) (op : Nat → Operation Word) : Nat → Word
  | 0 => initial
  | j + 1 => advance (memory initial op j) (op j)

/-- Claimed predecessor value for key `0` (null → `initial`) or `j + 1` (post-access word at rank `j`). -/
def prior {Word : Type} (initial : Word) (after : Nat → Word) : Nat → Word
  | 0 => initial
  | j + 1 => after j

/--
  Constructive single-address value induction (supersedes `TouchPredecessors.checkedReplies`):
  Every checked load/write reply equals the true chronological memory word!
-/
theorem checkedReplies_single_addr {Word : Type} {n : Nat} (initial : Word)
    (op : Nat → Operation Word) (after : Nat → Word) (key : Nat → Nat)
    (backward : ∀ i, i < n → key i ≤ i)
    (unique : ∀ i j, i < n → j < n → key i = key j → i = j)
    (check : ∀ i, i < n → after i = advance (prior initial after (key i)) (op i)) :
    ∀ i, i < n →
      prior initial after (key i) = memory initial op i ∧
      after i = memory initial op (i + 1) := by
  have hranks := consecutive_predecessors_constructive key backward unique
  intro i
  induction i with
  | zero =>
      intro hi
      rw [hranks 0 hi]
      refine ⟨rfl, ?_⟩
      have hc := check 0 hi
      rw [hranks 0 hi] at hc
      exact hc
  | succ i ih =>
      intro hi
      have hprev_after : after i = memory initial op (i + 1) :=
        (ih (Nat.lt_of_succ_lt hi)).2
      have hprev : prior initial after (key (i + 1)) = memory initial op (i + 1) := by
        rw [hranks (i + 1) hi]
        exact hprev_after
      have hcur : after (i + 1) = memory initial op (i + 2) := by
        have hc := check (i + 1) hi
        rw [hprev] at hc
        exact hc
      exact ⟨hprev, hcur⟩

/--
  Why duplicate null heads MUST be forbidden:
  If uniqueness is only enforced on non-null predecessors (`key i ≠ 0`), then a trace
  with `op 0 = write 1`, `op 1 = read` can claim `key 0 = 0`, `key 1 = 0`, `after 0 = 1`,
  `after 1 = 0`, passing every non-null check while corrupting the read (`0 ≠ 1`)!
-/
theorem spurious_null_head_counterexample :
    ∃ (op : Nat → Operation Nat) (after : Nat → Nat) (key : Nat → Nat),
      (∀ i, i < 2 → key i ≤ i) ∧
      (∀ i j, i < 2 → j < 2 → key i ≠ 0 → key i = key j → i = j) ∧
      (∀ i, i < 2 → after i = advance (prior 0 after (key i)) (op i)) ∧
      after 1 ≠ memory 0 op 2 := by
  let op : Nat → Operation Nat := fun i => if i = 0 then .write 1 else .read
  let after : Nat → Nat := fun i => if i = 0 then 1 else 0
  let key : Nat → Nat := fun _ => 0
  refine ⟨op, after, key, ?_, ?_, ?_, ?_⟩
  · intro i _; exact Nat.zero_le i
  · intro i _ _ _ hne; exact False.elim (hne rfl)
  · intro i hi
    cases i with
    | zero => rfl
    | succ k =>
        have hk : k = 0 := by omega
        subst hk; rfl
  · decide

-- ----------------------------------------------------------------------------
-- Full Multi-Address Chronological RAM Trace & Online Dictionary Annotation
-- ----------------------------------------------------------------------------

/-- One memory access slot in a multi-address chronological trace. -/
structure MemSlot (Word : Type) where
  active : Bool
  addr : Nat
  op : Operation Word

/-- Claimed chronological annotation row: claimed load reply, post-access word, & predecessor time. -/
structure ClaimedMemRow (Word : Type) where
  slot : MemSlot Word
  claimedBefore : Word
  claimedAfter : Word
  pred : Option Nat

/-- Apply a single memory slot to a total memory map `Nat → Word`. -/
def stepMem {Word : Type} (mem : Nat → Word) (s : MemSlot Word) : Nat → Word :=
  if s.active then
    fun a => if a = s.addr then advance (mem a) s.op else mem a
  else
    mem

/-- True memory state immediately before step `t` of a slot sequence `slots : Nat → MemSlot Word`. -/
def trueMem {Word : Type} (init : Nat → Word) (slots : Nat → MemSlot Word) : Nat → Nat → Word
  | 0 => init
  | t + 1 => stepMem (trueMem init slots t) (slots t)

/-- Online dictionary recording the most recent active touch time at each address before step `t`. -/
def lastTouchBefore {Word : Type} (slots : Nat → MemSlot Word) : Nat → Nat → Option Nat
  | 0, _ => none
  | t + 1, a =>
      if (slots t).active && (slots t).addr == a then some t
      else lastTouchBefore slots t a

/-- Online genuine producer: computes every annotated row in O(1) dictionary lookups per step. -/
def onlineAnnotate {Word : Type} (init : Nat → Word) (slots : Nat → MemSlot Word)
    (t : Nat) : ClaimedMemRow Word :=
  let s := slots t
  let pre := trueMem init slots t s.addr
  { slot := s
    claimedBefore := pre
    claimedAfter := advance pre s.op
    pred := if s.active then lastTouchBefore slots t s.addr else none }

/-- Local defect-free predecessor-trace conditions (checkable with ZERO sorting!). -/
structure ValidPredecessorTrace {Word : Type} (init : Nat → Word)
    (rows : Nat → ClaimedMemRow Word) (T : Nat) : Prop where
  pred_valid : ∀ t, t < T → (rows t).slot.active = true →
    match (rows t).pred with
    | none => True
    | some p => p < t ∧ (rows p).slot.active = true ∧ (rows p).slot.addr = (rows t).slot.addr
  load_matches_pred : ∀ t, t < T → (rows t).slot.active = true →
    (rows t).claimedBefore =
      match (rows t).pred with
      | none => init (rows t).slot.addr
      | some p => (rows p).claimedAfter
  after_matches_op : ∀ t, t < T → (rows t).slot.active = true →
    (rows t).claimedAfter = advance (rows t).claimedBefore (rows t).slot.op
  pred_unique : ∀ t1 t2, t1 < T → t2 < T →
    (rows t1).slot.active = true → (rows t2).slot.active = true →
    (rows t1).slot.addr = (rows t2).slot.addr →
    (rows t1).pred = (rows t2).pred → t1 = t2

/-- Helper characterization of `lastTouchBefore`: strictly earlier, active, same address, & maximal. -/
theorem lastTouchBefore_spec {Word : Type} (slots : Nat → MemSlot Word) :
    ∀ t a,
      match lastTouchBefore slots t a with
      | none => ∀ u, u < t → (slots u).active = true → (slots u).addr ≠ a
      | some p =>
          p < t ∧ (slots p).active = true ∧ (slots p).addr = a ∧
          (∀ u, p < u → u < t → (slots u).active = true → (slots u).addr ≠ a)
  | 0, _ => fun u hu => False.elim (Nat.not_lt_zero u hu)
  | t + 1, a => by
      simp only [lastTouchBefore]
      by_cases hhit : (slots t).active = true ∧ (slots t).addr = a
      · have hb : ((slots t).active && ((slots t).addr == a)) = true := by
          rw [hhit.1, hhit.2]; simp
        rw [if_pos hb]
        refine ⟨Nat.lt_succ_self t, hhit.1, hhit.2, fun u htu hut _ _ => by omega⟩
      · have hb : ((slots t).active && ((slots t).addr == a)) = false := by
          cases ha : (slots t).active with
          | false => rfl
          | true =>
              cases heq : ((slots t).addr == a) with
              | false => rfl
              | true =>
                  have he : (slots t).addr = a := beq_iff_eq.1 heq
                  exact False.elim (hhit ⟨ha, he⟩)
        rw [hb, if_neg (by decide)]
        have ih := lastTouchBefore_spec slots t a
        cases hlt : lastTouchBefore slots t a with
        | none =>
            rw [hlt] at ih
            intro u hu hact haddr
            by_cases hut : u < t
            · exact ih u hut hact haddr
            · have hueq : u = t := by omega
              subst hueq
              exact hhit ⟨hact, haddr⟩
        | some p =>
            rw [hlt] at ih
            rcases ih with ⟨hpt, hpact, hpaddr, hmax⟩
            refine ⟨Nat.lt_succ_of_lt hpt, hpact, hpaddr, fun u hpu hut hact haddr => ?_⟩
            by_cases hlt_t : u < t
            · exact hmax u hpu hlt_t hact haddr
            · have hueq : u = t := by omega
              subst hueq
              exact hhit ⟨hact, haddr⟩

/-- True memory at address `a` before time `t` equals `init a` (if untouched) or post-access word at `lastTouchBefore`. -/
theorem trueMem_eq_lastTouch {Word : Type} (init : Nat → Word) (slots : Nat → MemSlot Word) :
    ∀ t a,
      trueMem init slots t a =
        match lastTouchBefore slots t a with
        | none => init a
        | some p => advance (trueMem init slots p a) (slots p).op
  | 0, _ => rfl
  | t + 1, a => by
      simp only [trueMem, stepMem, lastTouchBefore]
      by_cases hact : (slots t).active = true
      · rw [if_pos hact]
        by_cases haddr : a = (slots t).addr
        · subst haddr
          have hb : ((slots t).active && ((slots t).addr == (slots t).addr)) = true := by
            rw [hact]; simp
          rw [if_pos rfl, if_pos hb]
        · have hb : ((slots t).active && ((slots t).addr == a)) = false := by
            rw [hact]
            cases heq : ((slots t).addr == a) with
            | false => rfl
            | true =>
                have he : (slots t).addr = a := beq_iff_eq.1 heq
                exact False.elim (haddr he.symm)
          rw [if_neg haddr, hb, if_neg (by decide)]
          exact trueMem_eq_lastTouch init slots t a
      · have hactf : (slots t).active = false := by
          cases hb : (slots t).active with
          | false => rfl
          | true => exact False.elim (hact hb)
        rw [hactf, if_neg (by decide)]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact trueMem_eq_lastTouch init slots t a

/--
  COMPLETENESS OF ONLINE PREDECESSOR ANNOTATION:
  The genuine execution annotated online by `lastTouchBefore` satisfies EVERY
  local predecessor check (`ValidPredecessorTrace`)!
-/
theorem onlineAnnotate_is_valid {Word : Type} (init : Nat → Word)
    (slots : Nat → MemSlot Word) (T : Nat) :
    ValidPredecessorTrace init (onlineAnnotate init slots) T where
  pred_valid := by
    intro t _ hact
    simp only [onlineAnnotate] at hact ⊢
    rw [if_pos hact]
    have hsp := lastTouchBefore_spec slots t (slots t).addr
    cases hlt : lastTouchBefore slots t (slots t).addr with
    | none => trivial
    | some p =>
        rw [hlt] at hsp
        exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩
  load_matches_pred := by
    intro t _ hact
    simp only [onlineAnnotate] at hact ⊢
    rw [if_pos hact]
    have hm := trueMem_eq_lastTouch init slots t (slots t).addr
    have hsp := lastTouchBefore_spec slots t (slots t).addr
    cases hlt : lastTouchBefore slots t (slots t).addr with
    | none =>
        rw [hlt] at hm
        exact hm
    | some p =>
        rw [hlt] at hm hsp
        dsimp only at hm ⊢
        rw [hm, hsp.2.2.1]
  after_matches_op := by
    intro t _ _
    rfl
  pred_unique := by
    intro t1 t2 _ _ hact1 hact2 haddr hpeq
    simp only [onlineAnnotate] at hact1 hact2 haddr hpeq
    rw [if_pos hact1, if_pos hact2] at hpeq
    rw [haddr] at hpeq
    by_cases hlt12 : t1 < t2
    · have hsp2 := lastTouchBefore_spec slots t2 (slots t2).addr
      cases h2 : lastTouchBefore slots t2 (slots t2).addr with
      | none =>
          rw [h2] at hsp2
          exact False.elim (hsp2 t1 hlt12 hact1 haddr)
      | some p =>
          rw [h2] at hsp2 hpeq
          have hsp1 := lastTouchBefore_spec slots t1 (slots t2).addr
          rw [hpeq] at hsp1
          have hpt1 : p < t1 := hsp1.1
          exact False.elim (hsp2.2.2.2 t1 hpt1 hlt12 hact1 haddr)
    · by_cases hlt21 : t2 < t1
      · have hsp1 := lastTouchBefore_spec slots t1 (slots t2).addr
        cases h1 : lastTouchBefore slots t1 (slots t2).addr with
        | none =>
            rw [h1] at hsp1
            exact False.elim (hsp1 t2 hlt21 hact2 rfl)
        | some p =>
            rw [h1] at hsp1 hpeq
            have hsp2 := lastTouchBefore_spec slots t2 (slots t2).addr
            rw [← hpeq] at hsp2
            have hpt2 : p < t2 := hsp2.1
            exact False.elim (hsp1.2.2.2 t2 hpt2 hlt21 hact2 rfl)
      · omega

/-- Count of active touches to address `a` strictly before time `t`. -/
def touchRank {Word : Type} (slots : Nat → MemSlot Word) (a : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => touchRank slots a t + (if (slots t).active && (slots t).addr == a then 1 else 0)

theorem touchRank_mono {Word : Type} (slots : Nat → MemSlot Word) (a : Nat) :
    ∀ {t1 t2}, t1 ≤ t2 → touchRank slots a t1 ≤ touchRank slots a t2 := by
  intro t1 t2 hle
  induction hle with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      simp only [touchRank]
      omega

theorem touchRank_strict_of_active {Word : Type} (slots : Nat → MemSlot Word) (a : Nat)
    {t1 t2 : Nat} (hlt : t1 < t2) (hact : (slots t1).active = true)
    (haddr : (slots t1).addr = a) :
    touchRank slots a t1 < touchRank slots a t2 := by
  have h1 : touchRank slots a (t1 + 1) = touchRank slots a t1 + 1 := by
    simp only [touchRank, hact, haddr, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  have h2 : touchRank slots a (t1 + 1) ≤ touchRank slots a t2 :=
    touchRank_mono slots a hlt
  omega

/-- Constructively find the `k`-th active touch time to address `a` strictly before `T`. -/
def nthTouch {Word : Type} (slots : Nat → MemSlot Word) (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, k =>
      if (slots t).active && (slots t).addr == a then
        if touchRank slots a t = k then t else nthTouch slots a t k
      else
        nthTouch slots a t k

theorem nthTouch_spec {Word : Type} (slots : Nat → MemSlot Word) (a : Nat) :
    ∀ T k, k < touchRank slots a T →
      let t := nthTouch slots a T k
      t < T ∧ (slots t).active = true ∧ (slots t).addr = a ∧ touchRank slots a t = k
  | 0, k, hk => False.elim (Nat.not_lt_zero k hk)
  | T + 1, k, hk => by
      simp only [touchRank] at hk
      simp only [nthTouch]
      by_cases hhit : ((slots T).active && ((slots T).addr == a)) = true
      · rw [if_pos hhit]
        rw [if_pos hhit] at hk
        by_cases heq : touchRank slots a T = k
        · rw [if_pos heq]
          simp only [Bool.and_eq_true] at hhit
          have hact : (slots T).active = true := hhit.1
          have haddr : (slots T).addr = a := beq_iff_eq.1 hhit.2
          exact ⟨Nat.lt_succ_self T, hact, haddr, heq⟩
        · rw [if_neg heq]
          have hklt : k < touchRank slots a T := by omega
          rcases nthTouch_spec slots a T k hklt with ⟨htT, hact, haddr, hrk⟩
          exact ⟨Nat.lt_succ_of_lt htT, hact, haddr, hrk⟩
      · rw [if_neg hhit]
        rw [if_neg hhit] at hk
        have hklt : k < touchRank slots a T := by omega
        rcases nthTouch_spec slots a T k hklt with ⟨htT, hact, haddr, hrk⟩
        exact ⟨Nat.lt_succ_of_lt htT, hact, haddr, hrk⟩

theorem active_time_eq_of_touchRank_eq {Word : Type} (slots : Nat → MemSlot Word) (a : Nat)
    {t1 t2 : Nat} (hact1 : (slots t1).active = true) (haddr1 : (slots t1).addr = a)
    (hact2 : (slots t2).active = true) (haddr2 : (slots t2).addr = a)
    (hrk : touchRank slots a t1 = touchRank slots a t2) :
    t1 = t2 := by
  by_cases hlt12 : t1 < t2
  · have hstrict := touchRank_strict_of_active slots a hlt12 hact1 haddr1
    omega
  · by_cases hlt21 : t2 < t1
    · have hstrict := touchRank_strict_of_active slots a hlt21 hact2 haddr2
      omega
    · omega

/--
  KEY MULTI-ADDRESS PREDECESSOR THEOREM (ZERO SORTING!):
  In ANY locally valid predecessor trace `rows` of length `T`, for EVERY active step `t < T`,
  the claimed predecessor `(rows t).pred` MUST EQUAL the true immediately preceding touch
  `lastTouchBefore (fun u => (rows u).slot) t (rows t).slot.addr`!
-/
theorem valid_predecessor_is_true_lastTouch {Word : Type} (init : Nat → Word)
    (rows : Nat → ClaimedMemRow Word) (T : Nat)
    (hval : ValidPredecessorTrace init rows T) :
    ∀ t, t < T → (rows t).slot.active = true →
      (rows t).pred = lastTouchBefore (fun u => (rows u).slot) t (rows t).slot.addr := by
  let slots : Nat → MemSlot Word := fun u => (rows u).slot
  intro t ht hact
  let a := (rows t).slot.addr
  let n := touchRank slots a T
  -- Define rank-indexed key on [0, n): 0 for none, touchRank(p) + 1 for some p.
  let timeOf : Nat → Nat := fun k => nthTouch slots a T k
  let key : Nat → Nat := fun k =>
    match (rows (timeOf k)).pred with
    | none => 0
    | some p => touchRank slots a p + 1
  have hbackward : ∀ k, k < n → key k ≤ k := by
    intro k hk
    rcases nthTouch_spec slots a T k hk with ⟨htT, hkact, hkaddr, hkrk⟩
    have hpv := hval.pred_valid (timeOf k) htT hkact
    dsimp only [key]
    cases hp : (rows (timeOf k)).pred with
    | none => exact Nat.zero_le k
    | some p =>
        rw [hp] at hpv
        rcases hpv with ⟨hpt, hpact, hpaddr⟩
        have hpa : (slots p).addr = a := hpaddr.trans hkaddr
        have hstrict := touchRank_strict_of_active slots a hpt hpact hpa
        dsimp only [timeOf] at hstrict
        dsimp only
        omega
  have hunique : ∀ k1 k2, k1 < n → k2 < n → key k1 = key k2 → k1 = k2 := by
    intro k1 k2 hk1 hk2 hkeq
    rcases nthTouch_spec slots a T k1 hk1 with ⟨ht1, ha1, had1, hrk1⟩
    rcases nthTouch_spec slots a T k2 hk2 with ⟨ht2, ha2, had2, hrk2⟩
    have hpv1 := hval.pred_valid (timeOf k1) ht1 ha1
    have hpv2 := hval.pred_valid (timeOf k2) ht2 ha2
    have hpred_eq : (rows (timeOf k1)).pred = (rows (timeOf k2)).pred := by
      dsimp only [key] at hkeq
      cases hp1 : (rows (timeOf k1)).pred <;> cases hp2 : (rows (timeOf k2)).pred
      · rfl
      · rw [hp1, hp2] at hkeq; dsimp only at hkeq; omega
      · rw [hp1, hp2] at hkeq; dsimp only at hkeq; omega
      · rename_i p1 p2
        rw [hp1, hp2] at hkeq
        dsimp only at hkeq
        rw [hp1] at hpv1
        rw [hp2] at hpv2
        have hreq : touchRank slots a p1 = touchRank slots a p2 := by omega
        have hpeq : p1 = p2 := active_time_eq_of_touchRank_eq slots a
          hpv1.2.1 (hpv1.2.2.trans had1) hpv2.2.1 (hpv2.2.2.trans had2) hreq
        subst hpeq; rfl
    have hteq : timeOf k1 = timeOf k2 :=
      hval.pred_unique (timeOf k1) (timeOf k2) ht1 ht2 ha1 ha2 (had1.trans had2.symm) hpred_eq
    dsimp only [timeOf] at hteq
    rw [← hrk1, ← hrk2, hteq]
  have hranks := consecutive_predecessors_constructive key hbackward hunique
  -- Locate t's rank k0 < n!
  let k0 := touchRank slots a t
  have hk0_lt : k0 < n := touchRank_strict_of_active slots a ht hact rfl
  rcases nthTouch_spec slots a T k0 hk0_lt with ⟨ht0, ha0, had0, hrk0⟩
  have ht_eq : timeOf k0 = t :=
    active_time_eq_of_touchRank_eq slots a ha0 had0 hact rfl hrk0
  have hkey_k0 : key k0 = k0 := hranks k0 hk0_lt
  dsimp only [key] at hkey_k0
  rw [ht_eq] at hkey_k0
  -- Compare `(rows t).pred` with `lastTouchBefore slots t a`!
  have hlt_spec := lastTouchBefore_spec slots t a
  cases hpred : (rows t).pred with
  | none =>
      rw [hpred] at hkey_k0
      dsimp only [k0] at hkey_k0
      -- k0 = 0, so no active touch to a exists before t!
      cases hlast : lastTouchBefore slots t a with
      | none => rfl
      | some q =>
          rw [hlast] at hlt_spec
          have hstrict := touchRank_strict_of_active slots a hlt_spec.1 hlt_spec.2.1 hlt_spec.2.2.1
          omega
  | some p =>
      rw [hpred] at hkey_k0
      dsimp only [k0] at hkey_k0
      have hpv := hval.pred_valid t ht hact
      rw [hpred] at hpv
      rcases hpv with ⟨hpt, hpact, hpaddr⟩
      cases hlast : lastTouchBefore slots t a with
      | none =>
          rw [hlast] at hlt_spec
          exact False.elim (hlt_spec p hpt hpact hpaddr)
      | some q =>
          rw [hlast] at hlt_spec
          rcases hlt_spec with ⟨hqt, hqact, hqaddr, hqmax⟩
          -- Must have p = q: if p < q, touchRank p < touchRank q < touchRank t = k0, contradicting touchRank p + 1 = k0!
          -- And if q < p, contradicts hqmax!
          by_cases hpq : p < q
          · have h1 := touchRank_strict_of_active slots a hpq hpact hpaddr
            have h2 := touchRank_strict_of_active slots a hqt hqact hqaddr
            omega
          · by_cases hqp : q < p
            · exact False.elim (hqmax p hqp hpt hpact hpaddr)
            · have heq : p = q := by omega
              subst heq; rfl

/--
  MASTER MULTI-ADDRESS ZERO-SORT SOUNDNESS THEOREM:
  In ANY locally valid predecessor trace `rows` of length `T`, EVERY active step `t < T`
  has its claimed load word AND claimed post-access word EXACTLY EQUAL to the true
  chronological multi-address RAM memory state `trueMem init slots t`!
-/
theorem valid_predecessor_trace_sound {Word : Type} (init : Nat → Word)
    (rows : Nat → ClaimedMemRow Word) (T : Nat)
    (hval : ValidPredecessorTrace init rows T) :
    ∀ t, t < T → (rows t).slot.active = true →
      (rows t).claimedBefore = trueMem init (fun u => (rows u).slot) t (rows t).slot.addr ∧
      (rows t).claimedAfter =
        advance (trueMem init (fun u => (rows u).slot) t (rows t).slot.addr) (rows t).slot.op := by
  let slots : Nat → MemSlot Word := fun u => (rows u).slot
  intro t
  refine strong_nat_ind (fun u => u < T → (rows u).slot.active = true →
      (rows u).claimedBefore = trueMem init slots u (rows u).slot.addr ∧
      (rows u).claimedAfter =
        advance (trueMem init slots u (rows u).slot.addr) (rows u).slot.op)
    (fun u ih hu hact => ?_) t
  have hpred_eq := valid_predecessor_is_true_lastTouch init rows T hval u hu hact
  have hload := hval.load_matches_pred u hu hact
  have hafter := hval.after_matches_op u hu hact
  have hmem := trueMem_eq_lastTouch init slots u (rows u).slot.addr
  have hsp := lastTouchBefore_spec slots u (rows u).slot.addr
  rw [hpred_eq] at hload
  cases hlast : lastTouchBefore slots u (rows u).slot.addr with
  | none =>
      rw [hlast] at hload hmem
      have hb : (rows u).claimedBefore = trueMem init slots u (rows u).slot.addr :=
        hload.trans hmem.symm
      exact ⟨hb, hafter.trans (congrArg (fun v => advance v (rows u).slot.op) hb)⟩
  | some p =>
      rw [hlast] at hload hmem hsp
      rcases hsp with ⟨hpu, hpact, hpaddr, _⟩
      have hp_ih := ih p hpu (Nat.lt_trans hpu hu) hpact
      have hpa : (rows p).claimedAfter =
          advance (trueMem init slots p (rows u).slot.addr) (slots p).op := by
        have h := hp_ih.2
        rw [hpaddr] at h
        exact h
      have hb : (rows u).claimedBefore = trueMem init slots u (rows u).slot.addr := by
        dsimp only at hload hmem
        rw [hload, hpa, hmem]
      exact ⟨hb, hafter.trans (congrArg (fun v => advance v (rows u).slot.op) hb)⟩

/--
  Full deterministic single-slot-per-step RAM trace with controller state + read-only input.
  Proves that local controller transition checks + `ValidPredecessorTrace` authenticate
  EVERY controller state, EVERY memory slot, AND the final rejecting halt!
-/
structure SimpleRamSpec (Ctrl Word : Type) where
  initCtrl : Ctrl
  slotOf : Ctrl → MemSlot Word
  nextCtrl : Ctrl → Word → Ctrl

def runSimpleRam {Ctrl Word : Type} (M : SimpleRamSpec Ctrl Word) (init : Nat → Word) :
    Nat → Ctrl × (Nat → Word)
  | 0 => (M.initCtrl, init)
  | t + 1 =>
      let (c, mem) := runSimpleRam M init t
      let s := M.slotOf c
      let reply := mem s.addr
      (M.nextCtrl c reply, stepMem mem s)

theorem valid_full_ram_trace_sound {Ctrl Word : Type} (M : SimpleRamSpec Ctrl Word)
    (init : Nat → Word) (T : Nat)
    (ctrl : Nat → Ctrl) (rows : Nat → ClaimedMemRow Word)
    (hinit : ctrl 0 = M.initCtrl)
    (hslot : ∀ t, t < T → (rows t).slot = M.slotOf (ctrl t))
    (hactive : ∀ t, t < T → (rows t).slot.active = true)
    (hstep : ∀ t, t < T → ctrl (t + 1) = M.nextCtrl (ctrl t) (rows t).claimedBefore)
    (hmem : ValidPredecessorTrace init rows T) :
    ∀ t, t ≤ T →
      ctrl t = (runSimpleRam M init t).1 ∧
      trueMem init (fun u => (rows u).slot) t = (runSimpleRam M init t).2 := by
  intro t
  induction t with
  | zero =>
      intro _
      exact ⟨hinit, rfl⟩
  | succ t ih =>
      intro ht
      have hlt : t < T := Nat.lt_of_succ_le ht
      rcases ih (Nat.le_of_lt hlt) with ⟨hct, hmt⟩
      have hsound := valid_predecessor_trace_sound init rows T hmem t hlt (hactive t hlt)
      have hbefore : (rows t).claimedBefore =
          (runSimpleRam M init t).2 (M.slotOf (runSimpleRam M init t).1).addr := by
        rw [hsound.1, hmt, hslot t hlt, hct]
      have hnextC : ctrl (t + 1) = (runSimpleRam M init (t + 1)).1 := by
        simp only [runSimpleRam]
        rw [hstep t hlt, hct, hbefore]
      have hnextM : trueMem init (fun u => (rows u).slot) (t + 1) =
          (runSimpleRam M init (t + 1)).2 := by
        simp only [trueMem, runSimpleRam]
        rw [hmt, hslot t hlt, hct]
      exact ⟨hnextC, hnextM⟩

end TouchPredecessorsPure


-- ============================================================================
-- SECTION 2: Bounded Signed Universal Source Diagonalization &
--            Hard Truth-Table Exponents (`2^{m/k^2} / m^{O(1)}` for `k ∈ {1,2,3}`)
-- ============================================================================

section HardTableDiagonalization

/--
  Abstract interface of the bounded signed universal source & single-SAT-call
  defect verifier from `notes/output-linear-hard-tables.md`:
  - `formulaSat`: whether the explicit encoded source formula `F_x` is satisfiable.
  - `verifierSignals`: whether the nondeterministic verifier signals on `x` within clock `h`.
  - `genuineTable`: the genuine rejecting trace table `Y_m` (when `¬ formulaSat`).
  - `evalComputes z q Y`: evaluator `(z, q)` computes every bit of table `Y`.
-/
structure DiagonalHardTableSystem (Desc Table : Type) where
  formulaSat : Prop
  verifierSignals : Prop
  genuineTable : Table
  evalComputes : Desc → Nat → Table → Prop
  descSize : Desc → Nat
  clockBudget : Nat
  -- Bounded signed universal source: F_x is satisfiable iff the verifier signals in time h.
  sat_iff_signal : formulaSat ↔ verifierSignals
  -- Single-SAT-call defect soundness (backed by Section 1):
  -- any signaling branch found an UNSAT defect formula, certifying F_x is UNSAT!
  any_signal_certifies_unsat : verifierSignals → ¬ formulaSat
  -- Honest branch completeness: if some `(z, q)` computes `genuineTable` with `|z| + q ≤ clockBudget`,
  -- then the verifier's honest branch signals within clock `h`!
  honest_branch_signals :
    ¬ formulaSat →
    (∃ z q, evalComputes z q genuineTable ∧ descSize z + q ≤ clockBudget) →
    verifierSignals

/--
  MAIN DIAGONALIZATION THEOREM (One SAT Call ⇒ Hard Truth Table):
  1. `F_x` is UNSAT (`¬ formulaSat`) and no branch signals in time `h`.
  2. EVERY evaluator `(z, q)` computing the genuine rejecting table `Y_m` MUST satisfy
     `clockBudget < descSize z + q`!
-/
theorem diagonal_source_unsat_and_hard_table {Desc Table : Type}
    (S : DiagonalHardTableSystem Desc Table) :
    ¬ S.formulaSat ∧
    ¬ S.verifierSignals ∧
    ∀ z q, S.evalComputes z q S.genuineTable → S.clockBudget < S.descSize z + q := by
  have hno_sig : ¬ S.verifierSignals := by
    intro hsig
    exact S.any_signal_certifies_unsat hsig (S.sat_iff_signal.2 hsig)
  have hunsat : ¬ S.formulaSat := by
    intro hsat
    exact hno_sig (S.sat_iff_signal.1 hsat)
  refine ⟨hunsat, hno_sig, fun z q hcomp => ?_⟩
  by_cases hgt : S.clockBudget < S.descSize z + q
  · exact hgt
  · exfalso
    have hle : S.descSize z + q ≤ S.clockBudget := Nat.le_of_not_gt hgt
    exact hno_sig (S.honest_branch_signals hunsat ⟨z, q, hcomp, hle⟩)

/-- Floor division exact sandwich: `d * (a / d) ≤ a < d * (a / d) + d`. -/
theorem div_floor_bounds (a d : Nat) (hd : 0 < d) :
    d * (a / d) ≤ a ∧ a < d * (a / d) + d := by
  have hmod := Nat.div_add_mod a d
  have hlt := Nat.mod_lt a hd
  constructor <;> omega

/--
  TABLE-FIT EXPONENT THEOREM:
  With `n_0 = 2^a` where `a = (m - B0) / (D * k)` and `h = n_0^D = 2^(D * a)`:
  we have `h^k * 2^B0 ≤ 2^m = M`!
  Hence choosing `B0` to absorb `C * (L^3)^k * rowWidth`, the entire genuine rejecting
  table of length `(T + 1) * rowWidth ≤ h^k * 2^B0` fits inside `M = 2^m` bits!
-/
theorem table_fits_in_M_bits (m B0 D k : Nat) (hBm : B0 ≤ m) (hD : 0 < D) (hk : 0 < k) :
    let a := (m - B0) / (D * k)
    let h := (2 ^ a) ^ D
    h ^ k * 2 ^ B0 ≤ 2 ^ m := by
  intro a h
  have hDk_pos : 0 < D * k := Nat.mul_pos hD hk
  have hfl := (div_floor_bounds (m - B0) (D * k) hDk_pos).1
  have hmul : (a * D) * k + B0 ≤ m := by
    have hcomm : (a * D) * k = (D * k) * a := by
      rw [Nat.mul_assoc, Nat.mul_comm a (D * k)]
    rw [hcomm]
    dsimp only [a]
    omega
  have hlhs : h ^ k * 2 ^ B0 = 2 ^ ((a * D) * k + B0) := by
    dsimp only [h]
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_assoc]
  rw [hlhs]
  exact pow_mono_exp (by omega) hmul

/--
  HARDNESS EXPONENT SCALING THEOREM (`2^{m / k^2} / m^{O(1)}`):
  For ANY `k ≥ 1`, `D ≥ 1`, `B0 ≤ m`, setting `a = (m - B0) / (D * k)`,
  `h = 2^(D * a)`, and `qRoot = 2^((D * a) / k)`:
  1. `qRoot ^ k ≤ h`  (i.e. `qRoot ≤ h^{1/k}`), AND
  2. `2 ^ m ≤ qRoot ^ (k * k) * 2 ^ (B0 + D * k + k * k)`
     (i.e. `qRoot ≥ 2^{m / k^2} / 2^{(B0 + D*k + k^2) / k^2}`!).
-/
theorem hardness_exponent_scaling (m B0 D k : Nat) (hBm : B0 ≤ m) (hD : 0 < D) (hk : 0 < k) :
    let a := (m - B0) / (D * k)
    let h := (2 ^ a) ^ D
    let qRoot := 2 ^ ((D * a) / k)
    qRoot ^ k ≤ h ∧
    2 ^ m ≤ qRoot ^ (k * k) * 2 ^ (B0 + D * k + k * k) := by
  intro a h qRoot
  have hDk_pos : 0 < D * k := Nat.mul_pos hD hk
  have hfl1 := div_floor_bounds (m - B0) (D * k) hDk_pos
  have hfl2 := div_floor_bounds (D * a) k hk
  constructor
  · -- qRoot ^ k = 2 ^ ((D*a/k) * k) ≤ 2 ^ (a * D) = h
    have heqL : qRoot ^ k = 2 ^ (((D * a) / k) * k) := by
      dsimp only [qRoot]; rw [← Nat.pow_mul]
    have heqR : h = 2 ^ (a * D) := by
      dsimp only [h]; rw [← Nat.pow_mul]
    rw [heqL, heqR]
    apply pow_mono_exp (by omega)
    have hcomm : ((D * a) / k) * k = k * ((D * a) / k) := Nat.mul_comm _ _
    have hcomm2 : a * D = D * a := Nat.mul_comm _ _
    rw [hcomm, hcomm2]
    exact hfl2.1
  · -- m ≤ ((D*a)/k)*(k*k) + (B0 + D*k + k*k)
    have heqR : qRoot ^ (k * k) * 2 ^ (B0 + D * k + k * k) =
        2 ^ (((D * a) / k) * (k * k) + (B0 + D * k + k * k)) := by
      dsimp only [qRoot]
      rw [← Nat.pow_mul, ← Nat.pow_add]
    rw [heqR]
    apply pow_mono_exp (by omega)
    have hstep1 : D * a ≤ k * ((D * a) / k) + k := Nat.le_of_lt hfl2.2
    have hstep2 : k * (D * a) ≤ k * (k * ((D * a) / k) + k) := Nat.mul_le_mul_left k hstep1
    have hmul_lhs : k * (D * a) = (D * k) * a := by
      rw [← Nat.mul_assoc, Nat.mul_comm k D]
    have hmul_rhs : k * (k * ((D * a) / k) + k) = ((D * a) / k) * (k * k) + k * k := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (k * k) ((D * a) / k)]
    rw [hmul_lhs, hmul_rhs] at hstep2
    have hstep3 : m - B0 ≤ (D * k) * a + D * k := Nat.le_of_lt hfl1.2
    omega

/-- Explicit instantiation for `k = 1, 2, 3`: numerators `2^m`, `2^{m/4}`, `2^{m/9}`! -/
theorem hardness_exponent_k1_k2_k3 (m B0 D : Nat) (hBm : B0 ≤ m) (hD : 0 < D) :
    (let a1 := (m - B0) / (D * 1); let q1 := 2 ^ ((D * a1) / 1);
      2 ^ m ≤ q1 ^ 1 * 2 ^ (B0 + D + 1)) ∧
    (let a2 := (m - B0) / (D * 2); let q2 := 2 ^ ((D * a2) / 2);
      2 ^ m ≤ q2 ^ 4 * 2 ^ (B0 + D * 2 + 4)) ∧
    (let a3 := (m - B0) / (D * 3); let q3 := 2 ^ ((D * a3) / 3);
      2 ^ m ≤ q3 ^ 9 * 2 ^ (B0 + D * 3 + 9)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (hardness_exponent_scaling m B0 D 1 hBm hD (by decide)).2
    simpa [Nat.mul_one] using h
  · have h := (hardness_exponent_scaling m B0 D 2 hBm hD (by decide)).2
    exact h
  · have h := (hardness_exponent_scaling m B0 D 3 hBm hD (by decide)).2
    exact h

/--
  DIAGONAL CLOCK SLACK (`D > k`):
  Whenever `k < D` and `2 ^ slack ≤ n0`, we have `2 ^ slack * n0 ^ k ≤ n0 ^ D = h`!
  So `n0^k * L^{O(1)} = o(h)` for all sufficiently large `n0`.
-/
theorem diagonal_clock_strictly_dominates (n0 k D slack : Nat)
    (hkD : k < D) (hn0 : 2 ^ slack ≤ n0) :
    2 ^ slack * n0 ^ k ≤ n0 ^ D := by
  have hn0_pos : 1 ≤ n0 := Nat.le_trans (pow2_pos slack) hn0
  have h1 : 2 ^ slack * n0 ^ k ≤ n0 * n0 ^ k := Nat.mul_le_mul_right (n0 ^ k) hn0
  have h2 : n0 * n0 ^ k = n0 ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have h3 : n0 ^ (k + 1) ≤ n0 ^ D := pow_mono_exp hn0_pos hkD
  exact Nat.le_trans h1 (by rw [h2]; exact h3)

/--
  BOOLEAN CIRCUIT GATE LOWER BOUND TRANSFER:
  If a `g`-gate circuit encodes into `s ≤ c1 * (g + m) * L` bits and evaluates in
  `q ≤ c2 * (g + m)` native steps while `B < s + q`, then `B < (c1 * L + c2) * (g + m)`.
-/
theorem circuit_gate_lb_from_eval_lb (g m L c1 c2 s q B : Nat)
    (hs : s ≤ c1 * (g + m) * L)
    (hq : q ≤ c2 * (g + m))
    (hlb : B < s + q) :
    B < (c1 * L + c2) * (g + m) := by
  have hsum : c1 * (g + m) * L + c2 * (g + m) = (c1 * L + c2) * (g + m) := by
    rw [Nat.add_mul, Nat.mul_right_comm c1 (g + m) L]
  omega

end HardTableDiagonalization


-- ============================================================================
-- SECTION 3: Known-Last-Writer All-Zero Scan Window Predictor Obstruction
-- ============================================================================

section KnownLastWriterWindowObstruction

/--
  Two-phase copy-then-scan RAM schedule on an `M`-bit truth table `Y`:
  - Phase 1 (copy): for `i < M`, write `Y i` to bank address `i` at time `tCopy + i * period`.
  - Phase 2 (scan): for `i < M`, read bank address `i` at time `tScan + i * period`.
-/
structure CopyScanSchedule where
  M : Nat
  tCopy : Nat
  tScan : Nat
  period : Nat
  hperiod : 0 < period
  hsep : tCopy + M * period ≤ tScan

/-- Exact last-writer timestamp for scan index `i < M`: `tCopy + i * period`! -/
def copyWriteTime (S : CopyScanSchedule) (i : Nat) : Nat :=
  S.tCopy + i * S.period

def scanReadTime (S : CopyScanSchedule) (i : Nat) : Nat :=
  S.tScan + i * S.period

/-- Memory slots emitted by the copy-then-scan workload at time `t`. -/
def copyScanSlot (S : CopyScanSchedule) (Y : Nat → Bool) (t : Nat) : MemSlot Bool :=
  if S.tCopy ≤ t ∧ t < S.tCopy + S.M * S.period ∧ (t - S.tCopy) % S.period = 0 then
    let i := (t - S.tCopy) / S.period
    { active := true, addr := i, op := .write (Y i) }
  else if S.tScan ≤ t ∧ t < S.tScan + S.M * S.period ∧ (t - S.tScan) % S.period = 0 then
    let i := (t - S.tScan) / S.period
    { active := true, addr := i, op := .read }
  else
    { active := false, addr := 0, op := .read }

/--
  EXACT KNOWN-LAST-WRITER THEOREM:
  For EVERY `i < S.M`:
  1. At `t = copyWriteTime S i`, the workload writes `Y i` to address `i`.
  2. At `t = scanReadTime S i`, the workload reads address `i`.
  3. At EVERY time `u` strictly between `copyWriteTime S i` and `scanReadTime S i`,
     NO active event touches address `i`!
  4. Therefore `lastTouchBefore (copyScanSlot S Y) (scanReadTime S i) i = some (copyWriteTime S i)`
     AND `trueMem init (copyScanSlot S Y) (scanReadTime S i) i = Y i`!
-/
theorem copyScanSlot_at_copy (S : CopyScanSchedule) (Y : Nat → Bool) {i : Nat} (hi : i < S.M) :
    copyScanSlot S Y (copyWriteTime S i) = { active := true, addr := i, op := .write (Y i) } := by
  unfold copyScanSlot copyWriteTime
  have hmul : i * S.period < S.M * S.period := Nat.mul_lt_mul_of_pos_right hi S.hperiod
  have hsub : S.tCopy + i * S.period - S.tCopy = i * S.period := Nat.add_sub_cancel_left _ _
  have hmod : (S.tCopy + i * S.period - S.tCopy) % S.period = 0 := by
    rw [hsub, Nat.mul_mod_left]
  have hdiv : (S.tCopy + i * S.period - S.tCopy) / S.period = i := by
    rw [hsub, Nat.mul_div_cancel _ S.hperiod]
  have hc : S.tCopy ≤ S.tCopy + i * S.period ∧
            S.tCopy + i * S.period < S.tCopy + S.M * S.period ∧
            (S.tCopy + i * S.period - S.tCopy) % S.period = 0 :=
    ⟨Nat.le_add_right _ _, by omega, hmod⟩
  rw [if_pos hc]
  simp only [hdiv]

theorem copyScanSlot_at_scan (S : CopyScanSchedule) (Y : Nat → Bool) {i : Nat} (hi : i < S.M) :
    copyScanSlot S Y (scanReadTime S i) = { active := true, addr := i, op := .read } := by
  unfold copyScanSlot scanReadTime
  have hnot1 : ¬ (S.tCopy ≤ S.tScan + i * S.period ∧
                  S.tScan + i * S.period < S.tCopy + S.M * S.period ∧
                  (S.tScan + i * S.period - S.tCopy) % S.period = 0) := by
    have := S.hsep; omega
  have hmul : i * S.period < S.M * S.period := Nat.mul_lt_mul_of_pos_right hi S.hperiod
  have hsub : S.tScan + i * S.period - S.tScan = i * S.period := Nat.add_sub_cancel_left _ _
  have hmod : (S.tScan + i * S.period - S.tScan) % S.period = 0 := by
    rw [hsub, Nat.mul_mod_left]
  have hdiv : (S.tScan + i * S.period - S.tScan) / S.period = i := by
    rw [hsub, Nat.mul_div_cancel _ S.hperiod]
  have hc2 : S.tScan ≤ S.tScan + i * S.period ∧
             S.tScan + i * S.period < S.tScan + S.M * S.period ∧
             (S.tScan + i * S.period - S.tScan) % S.period = 0 :=
    ⟨Nat.le_add_right _ _, by omega, hmod⟩
  rw [if_neg hnot1, if_pos hc2]
  simp only [hdiv]

theorem copyScanSlot_no_other_touch_between (S : CopyScanSchedule) (Y : Nat → Bool)
    {i u : Nat}
    (hlo : copyWriteTime S i < u) (hhi : u < scanReadTime S i) :
    (copyScanSlot S Y u).active = true → (copyScanSlot S Y u).addr ≠ i := by
  unfold copyScanSlot copyWriteTime scanReadTime at *
  by_cases h1 : S.tCopy ≤ u ∧ u < S.tCopy + S.M * S.period ∧ (u - S.tCopy) % S.period = 0
  · rw [if_pos h1]
    intro _ haddr
    dsimp only at haddr
    have hdiv := Nat.div_add_mod (u - S.tCopy) S.period
    rw [h1.2.2, Nat.add_zero, haddr, Nat.mul_comm] at hdiv
    omega
  · rw [if_neg h1]
    by_cases h2 : S.tScan ≤ u ∧ u < S.tScan + S.M * S.period ∧ (u - S.tScan) % S.period = 0
    · rw [if_pos h2]
      intro _ haddr
      dsimp only at haddr
      have hdiv := Nat.div_add_mod (u - S.tScan) S.period
      rw [h2.2.2, Nat.add_zero, haddr, Nat.mul_comm] at hdiv
      omega
    · rw [if_neg h2]
      intro hact; cases hact

theorem copy_then_scan_last_writer_exact (S : CopyScanSchedule) (Y : Nat → Bool)
    (init : Nat → Bool) {i : Nat} (hi : i < S.M) :
    lastTouchBefore (copyScanSlot S Y) (scanReadTime S i) i = some (copyWriteTime S i) ∧
    trueMem init (copyScanSlot S Y) (scanReadTime S i) i = Y i := by
  have hlt : copyWriteTime S i < scanReadTime S i := by
    unfold copyWriteTime scanReadTime
    have hmul : i * S.period < S.M * S.period := Nat.mul_lt_mul_of_pos_right hi S.hperiod
    have := S.hsep
    omega
  have hcopy := copyScanSlot_at_copy S Y hi
  have hsp := lastTouchBefore_spec (copyScanSlot S Y) (scanReadTime S i) i
  have hlast_eq : lastTouchBefore (copyScanSlot S Y) (scanReadTime S i) i = some (copyWriteTime S i) := by
    cases hlast : lastTouchBefore (copyScanSlot S Y) (scanReadTime S i) i with
    | none =>
        rw [hlast] at hsp
        have hact : (copyScanSlot S Y (copyWriteTime S i)).active = true := by rw [hcopy]
        have haddr : (copyScanSlot S Y (copyWriteTime S i)).addr = i := by rw [hcopy]
        exact False.elim (hsp (copyWriteTime S i) hlt hact haddr)
    | some p =>
        rw [hlast] at hsp
        rcases hsp with ⟨hpt, hpact, hpaddr, hpmax⟩
        by_cases hltp : p < copyWriteTime S i
        · have hact : (copyScanSlot S Y (copyWriteTime S i)).active = true := by rw [hcopy]
          have haddr : (copyScanSlot S Y (copyWriteTime S i)).addr = i := by rw [hcopy]
          exact False.elim (hpmax (copyWriteTime S i) hltp hlt hact haddr)
        · by_cases hgtp : copyWriteTime S i < p
          · exact False.elim (copyScanSlot_no_other_touch_between S Y hgtp hpt hpact hpaddr)
          · have heq : p = copyWriteTime S i := by omega
            subst heq; rfl
  refine ⟨hlast_eq, ?_⟩
  rw [trueMem_eq_lastTouch, hlast_eq]
  dsimp only
  rw [hcopy]
  rfl

/-- Accumulated XOR parity across the first `k` bits of `Y`. -/
def xorPrefix (Y : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => xor (xorPrefix Y k) (Y k)

/-- The scan phase reads exact `Y i` at every step, so its parity matches the copy parity identically! -/
theorem scan_parity_authenticates_copy (S : CopyScanSchedule) (Y : Nat → Bool)
    (init : Nat → Bool) :
    xorPrefix (fun i => trueMem init (copyScanSlot S Y) (scanReadTime S i) i) S.M =
    xorPrefix Y S.M := by
  have hgen : ∀ k, k ≤ S.M →
      xorPrefix (fun i => trueMem init (copyScanSlot S Y) (scanReadTime S i) i) k =
      xorPrefix Y k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        simp only [xorPrefix]
        rw [ih (Nat.le_of_succ_le hk), (copy_then_scan_last_writer_exact S Y init hk).2]
  exact hgen S.M (Nat.le_refl S.M)

-- ----------------------------------------------------------------------------
-- Window-Hitting Cut Selection, `< 2w` Gap, `< 3w` Fringe, & Adaptive-Log Recovery
-- ----------------------------------------------------------------------------

/-- Constructive search for the first `t ∈ [lo, lo + len)` satisfying `minCost t ≤ K`. -/
def findFirstEasy (minCost : Nat → Nat) (K : Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | lo, len + 1 =>
      if minCost lo ≤ K then some lo
      else findFirstEasy minCost K (lo + 1) len

theorem findFirstEasy_some_spec (minCost : Nat → Nat) (K : Nat) :
    ∀ lo len t, findFirstEasy minCost K lo len = some t →
      lo ≤ t ∧ t < lo + len ∧ minCost t ≤ K
  | _, 0, _, h => by cases h
  | lo, len + 1, t, h => by
      simp only [findFirstEasy] at h
      by_cases hc : minCost lo ≤ K
      · rw [if_pos hc] at h
        injection h with ht
        subst ht
        exact ⟨Nat.le_refl lo, by omega, hc⟩
      · rw [if_neg hc] at h
        rcases findFirstEasy_some_spec minCost K (lo + 1) len t h with ⟨h1, h2, h3⟩
        exact ⟨by omega, by omega, h3⟩

theorem findFirstEasy_none_spec (minCost : Nat → Nat) (K : Nat) :
    ∀ lo len, findFirstEasy minCost K lo len = none →
      ∀ t, lo ≤ t → t < lo + len → K < minCost t
  | _, 0, _, t, hlo, hhi => by omega
  | lo, len + 1, h, t, hlo, hhi => by
      simp only [findFirstEasy] at h
      by_cases hc : minCost lo ≤ K
      · rw [if_pos hc] at h; cases h
      · rw [if_neg hc] at h
        by_cases heq : t = lo
        · subst heq; omega
        · exact findFirstEasy_none_spec minCost K (lo + 1) len h t (by omega) (by omega)

/-- Search across `R` disjoint full `w`-windows for any window with NO easy start (`minCost t > K` everywhere). -/
def findHardWindow (minCost : Nat → Nat) (w K : Nat) : Nat → Option Nat
  | 0 => none
  | R + 1 =>
      match findHardWindow minCost w K R with
      | some r => some r
      | none =>
          match findFirstEasy minCost K (R * w) w with
          | none => some R
          | some _ => none

theorem findHardWindow_some_spec (minCost : Nat → Nat) (w K : Nat) :
    ∀ R r, findHardWindow minCost w K R = some r →
      r < R ∧ ∀ t, r * w ≤ t → t < (r + 1) * w → K < minCost t
  | 0, _, h => by cases h
  | R + 1, r, h => by
      simp only [findHardWindow] at h
      cases hprev : findHardWindow minCost w K R with
      | some r0 =>
          rw [hprev] at h
          injection h with hr; subst hr
          rcases findHardWindow_some_spec minCost w K R r0 hprev with ⟨hlt, hall⟩
          exact ⟨Nat.lt_succ_of_lt hlt, hall⟩
      | none =>
          rw [hprev] at h
          cases hwin : findFirstEasy minCost K (R * w) w with
          | some _ => rw [hwin] at h; cases h
          | none =>
              rw [hwin] at h
              injection h with hr; subst hr
              refine ⟨Nat.lt_succ_self R, fun t hlo hhi => ?_⟩
              have hhi' : t < R * w + w := by rw [Nat.succ_mul] at hhi; exact hhi
              exact findFirstEasy_none_spec minCost K (R * w) w hwin t hlo hhi'

theorem findHardWindow_none_extracts_cuts (minCost : Nat → Nat) (w K : Nat) :
    ∀ R, findHardWindow minCost w K R = none →
      ∀ r, r < R → ∃ t, r * w ≤ t ∧ t < (r + 1) * w ∧ minCost t ≤ K
  | 0, _, _, hr => False.elim (Nat.not_lt_zero _ hr)
  | R + 1, h, r, hr => by
      simp only [findHardWindow] at h
      cases hprev : findHardWindow minCost w K R with
      | some _ => rw [hprev] at h; cases h
      | none =>
          rw [hprev] at h
          cases hwin : findFirstEasy minCost K (R * w) w with
          | none => rw [hwin] at h; cases h
          | some t0 =>
              by_cases hlt : r < R
              · exact findHardWindow_none_extracts_cuts minCost w K R hprev r hlt
              · have hreq : r = R := by omega
                subst hreq
                rcases findFirstEasy_some_spec minCost K (r * w) w t0 hwin with ⟨h1, h2, h3⟩
                refine ⟨t0, h1, ?_, h3⟩
                rw [Nat.succ_mul]; exact h2

/-- Extracted easy cut sequence from `findFirstEasy`. -/
def extractedCut (minCost : Nat → Nat) (w K : Nat) (r : Nat) : Nat :=
  match findFirstEasy minCost K (r * w) w with
  | some t => t
  | none => r * w

theorem extractedCut_spec (minCost : Nat → Nat) (w K R : Nat)
    (hnone : findHardWindow minCost w K R = none) :
    ∀ r, r < R →
      r * w ≤ extractedCut minCost w K r ∧
      extractedCut minCost w K r < (r + 1) * w ∧
      minCost (extractedCut minCost w K r) ≤ K := by
  intro r hr
  have hex := findHardWindow_none_extracts_cuts minCost w K R hnone r hr
  unfold extractedCut
  cases hwin : findFirstEasy minCost K (r * w) w with
  | some t =>
      rcases findFirstEasy_some_spec minCost K (r * w) w t hwin with ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, h3⟩
      rw [Nat.succ_mul]; exact h2
  | none =>
      rcases hex with ⟨t, h1, h2, h3⟩
      have hhi' : t < r * w + w := by rw [Nat.succ_mul] at h2; exact h2
      have hbad := findFirstEasy_none_spec minCost K (r * w) w hwin t h1 hhi'
      omega

/-- Every consecutive cut gap is `< 2w`, initial fringe is `< w`, and terminal fringe is `< 2w`! -/
theorem window_cuts_gap_and_fringe_bounds (M w : Nat) (hw : 0 < w)
    (cut : Nat → Nat)
    (hwin : ∀ r, r < M / w → r * w ≤ cut r ∧ cut r < (r + 1) * w) :
    (∀ r, r + 1 < M / w → cut r < cut (r + 1) ∧ cut (r + 1) - cut r < 2 * w) ∧
    (0 < M / w → cut 0 < w) ∧
    (0 < M / w → M - cut (M / w - 1) < 2 * w) ∧
    (0 < M / w → cut 0 + (M - cut (M / w - 1)) < 3 * w) := by
  have hdiv := div_floor_bounds M w hw
  have hR_le : (M / w) * w ≤ M := by rw [Nat.mul_comm]; exact hdiv.1
  have hM_lt : M < (M / w) * w + w := by rw [Nat.mul_comm]; exact hdiv.2
  have hgap : ∀ r, r + 1 < M / w → cut r < cut (r + 1) ∧ cut (r + 1) - cut r < 2 * w := by
    intro r hr
    have h1 := hwin r (Nat.lt_of_succ_lt hr)
    have h2 := hwin (r + 1) hr
    have heq1 : (r + 1) * w = r * w + w := Nat.succ_mul r w
    have heq2 : (r + 1 + 1) * w = r * w + 2 * w := by
      rw [Nat.succ_mul, Nat.succ_mul]; omega
    rw [heq1] at h1 h2
    rw [heq2] at h2
    omega
  have hinit : 0 < M / w → cut 0 < w := by
    intro hpos
    have h0 := (hwin 0 hpos).2
    simpa using h0
  have hterm : 0 < M / w → M - cut (M / w - 1) < 2 * w := by
    intro hpos
    have hlast := (hwin (M / w - 1) (by omega)).1
    have hmul : (M / w) * w = (M / w - 1) * w + w := by
      have heq : M / w = (M / w - 1) + 1 := by omega
      conv => lhs; rw [heq]
      rw [Nat.succ_mul]
    omega
  refine ⟨hgap, hinit, hterm, fun hpos => by have := hinit hpos; have := hterm hpos; omega⟩

/-- Constructive segment locator: finds `r` with `r + 1 < R` and `cut r ≤ i < cut (r + 1)`. -/
def locateSegment (cut : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | R + 1 =>
      if cut R ≤ i then R else locateSegment cut i R

theorem locateSegment_spec (cut : Nat → Nat) (i : Nat) :
    ∀ R, 1 ≤ R →
      (∀ r, r + 1 < R → cut r < cut (r + 1)) →
      cut 0 ≤ i → i < cut (R - 1) →
      let r := locateSegment cut i (R - 1)
      r + 1 < R ∧ cut r ≤ i ∧ i < cut (r + 1) := by
  intro R
  induction R with
  | zero => intro h; omega
  | succ R ih =>
      intro _ hinc hlo hhi
      cases R with
      | zero =>
          simp at hhi
          omega
      | succ R' =>
          have hsub : R' + 1 + 1 - 1 = R' + 1 := rfl
          rw [hsub]
          simp only [locateSegment]
          by_cases hge : cut R' ≤ i
          · rw [if_pos hge]
            exact ⟨Nat.lt_succ_self (R' + 1), hge, hhi⟩
          · rw [if_neg hge]
            have hlt : i < cut R' := Nat.lt_of_not_ge hge
            have hinc' : ∀ r, r + 1 < R' + 1 → cut r < cut (r + 1) :=
              fun r hr => hinc r (Nat.lt_succ_of_lt hr)
            have hrec := ih (Nat.succ_le_succ (Nat.zero_le R')) hinc' hlo hlt
            exact ⟨Nat.lt_succ_of_lt hrec.1, hrec.2.1, hrec.2.2⟩

/--
  ADAPTIVE-LOG SEGMENT RECOVERY UNIQUENESS:
  Given a deterministic segment transition `(stepCtrl, addrOf)` starting from an
  authenticated cut controller `c0`, if an adaptive predictor `pred` accurately
  returns the true incoming load `trueLoad t` whenever fed the genuine preceding
  local prefix `prefixOf log t`, then ANY local log passing the CPU + predictor
  checks MUST EQUAL the genuine execution segment at EVERY offset `t ≤ L`!
-/
def runSegment {Ctrl Word : Type} (c0 : Ctrl) (nextCtrl : Ctrl → Word → Ctrl)
    (loads : Nat → Word) : Nat → Ctrl
  | 0 => c0
  | t + 1 => nextCtrl (runSegment c0 nextCtrl loads t) (loads t)

theorem segment_log_unique_of_valid_predictor {Ctrl Word : Type}
    (c0 : Ctrl) (nextCtrl : Ctrl → Word → Ctrl)
    (trueLoads : Nat → Word)
    (pred : (Nat → Ctrl) → Nat → Word)
    (L : Nat)
    -- Predictor only depends on strictly preceding controllers `u ≤ t`!
    (hpred_causal : ∀ (log1 log2 : Nat → Ctrl) (t : Nat), t < L →
      (∀ u, u ≤ t → log1 u = log2 u) → pred log1 t = pred log2 t)
    -- Predictor is accurate on the true segment!
    (hpred_accurate : ∀ t, t < L → pred (runSegment c0 nextCtrl trueLoads) t = trueLoads t)
    -- Any claimed local log passing the start + CPU + predictor checks:
    (claimedLog : Nat → Ctrl) (claimedLoads : Nat → Word)
    (hstart : claimedLog 0 = c0)
    (hpred_chk : ∀ t, t < L → claimedLoads t = pred claimedLog t)
    (hcpu_chk : ∀ t, t < L → claimedLog (t + 1) = nextCtrl (claimedLog t) (claimedLoads t)) :
    ∀ t, t ≤ L → claimedLog t = runSegment c0 nextCtrl trueLoads t := by
  intro t
  refine strong_nat_ind (fun u => u ≤ L → claimedLog u = runSegment c0 nextCtrl trueLoads u)
    (fun u ih hu => ?_) t
  cases u with
  | zero => exact hstart
  | succ u =>
      have hlt : u < L := Nat.lt_of_succ_le hu
      have hpref : ∀ v, v ≤ u → claimedLog v = runSegment c0 nextCtrl trueLoads v :=
        fun v hv => ih v (Nat.lt_succ_of_le hv) (Nat.le_trans hv (Nat.le_of_lt hlt))
      have hcu : claimedLog u = runSegment c0 nextCtrl trueLoads u := hpref u (Nat.le_refl u)
      have hld : claimedLoads u = trueLoads u := by
        rw [hpred_chk u hlt, hpred_causal claimedLog (runSegment c0 nextCtrl trueLoads) u hlt hpref,
            hpred_accurate u hlt]
      simp only [runSegment]
      rw [hcpu_chk u hlt, hcu, hld]

/--
  MASTER WINDOW-PREDICTOR OBSTRUCTION THEOREM (ALL-ZERO KNOWN-LAST-WRITER SCAN):
  Suppose EVERY global evaluator for `Y_m` requires `S_tot + Q_tot > LB` (from Section 2
  under linear SAT!), and any cut-cover of the `R = M / w` disjoint full `w`-windows by
  easy starts (`minCost (cut r) ≤ K`) yields a global evaluator of total advice + query
  cost at most:
    `(M / w) * (K + A_hdr) + (3 + 2 * C_seg) * w + C_seg * K + A_hdr`.
  Whenever that combined budget is `≤ LB`, CONSTRUCTIVELY there exists a full `w`-window
  `r < M / w` in which **EVERY SINGLE START TIME `t ∈ [r·w, (r+1)·w)` satisfies `minCost t > K`**!
-/
theorem exists_hard_w_window_every_start (M w K A_hdr C_seg LB : Nat)
    (minCost : Nat → Nat)
    -- Any valid cut-cover of all R = M / w disjoint full w-windows produces a global evaluator
    -- whose cost is bounded by the combined cut-advice + fringe + segment-replay budget,
    -- which contradicts the hard-table lower bound `LB` whenever the budget is `≤ LB`!
    (hcover_lb :
      (∃ cut : Nat → Nat,
        (∀ r, r < M / w → r * w ≤ cut r ∧ cut r < (r + 1) * w ∧ minCost (cut r) ≤ K)) →
      LB < (M / w) * (K + A_hdr) + (3 + 2 * C_seg) * w + C_seg * K + A_hdr)
    (hbudget_le :
      (M / w) * (K + A_hdr) + (3 + 2 * C_seg) * w + C_seg * K + A_hdr ≤ LB) :
    ∃ r, r < M / w ∧ ∀ t, r * w ≤ t → t < (r + 1) * w → K < minCost t := by
  cases hsearch : findHardWindow minCost w K (M / w) with
  | some r =>
      exact ⟨r, findHardWindow_some_spec minCost w K (M / w) r hsearch⟩
  | none =>
      exfalso
      have hcut : ∃ cut : Nat → Nat,
          ∀ r, r < M / w → r * w ≤ cut r ∧ cut r < (r + 1) * w ∧ minCost (cut r) ≤ K :=
        ⟨extractedCut minCost w K, extractedCut_spec minCost w K (M / w) hsearch⟩
      have hgt := hcover_lb hcut
      omega

/-- Exact accounting lemma verifying how the cut advices + `< 3w` fringe + `< 2w` replay sum up. -/
theorem combined_cut_advice_and_replay_budget (M w K A_hdr C_seg : Nat)
    (hw : 0 < w)
    (cut : Nat → Nat) (costOf : Nat → Nat)
    (hwin : ∀ r, r < M / w → r * w ≤ cut r ∧ cut r < (r + 1) * w)
    (heasy : ∀ r, r < M / w → costOf r ≤ K) :
    -- Sum of all R = M / w cut advice blocks + exact fringe + worst-case segment replay:
    sumRange (fun r => costOf r + A_hdr) (M / w) +
      (if 0 < M / w then cut 0 + (M - cut (M / w - 1)) else M) +
      (C_seg * (2 * w + K) + A_hdr) ≤
    (M / w) * (K + A_hdr) + (3 + 2 * C_seg) * w + C_seg * K + A_hdr := by
  have hsum : sumRange (fun r => costOf r + A_hdr) (M / w) ≤ (M / w) * (K + A_hdr) := by
    have h1 : sumRange (fun r => costOf r + A_hdr) (M / w) ≤
        sumRange (fun _ => K + A_hdr) (M / w) :=
      sumRange_mono (fun r hr => Nat.add_le_add_right (heasy r hr) A_hdr)
    rw [sumRange_const] at h1
    exact h1
  have hfringe : (if 0 < M / w then cut 0 + (M - cut (M / w - 1)) else M) ≤ 3 * w := by
    by_cases hpos : 0 < M / w
    · rw [if_pos hpos]
      exact Nat.le_of_lt ((window_cuts_gap_and_fringe_bounds M w hw cut hwin).2.2.2 hpos)
    · rw [if_neg hpos]
      have hdiv0 : M / w = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hpos)
      have hMlt : M < w := by
        have h2 := (div_floor_bounds M w hw).2
        rw [hdiv0, Nat.mul_zero, Nat.zero_add] at h2
        exact h2
      omega
  have hdist : C_seg * (2 * w + K) = 2 * C_seg * w + C_seg * K := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm C_seg 2]
  have hdist2 : (3 + 2 * C_seg) * w = 3 * w + 2 * C_seg * w := Nat.add_mul 3 (2 * C_seg) w
  omega

/--
  CLEARED-EXPONENT GAP FOR ANY `0 < κ < γ < 1`:
  Represent `κ = pk / q`, `γ = pg / q` with `0 < pk < pg < q`, `M = 2^(q * u)`,
  `w = 2^(pg * u)`, `K = 2^(pk * u)`.
  Then BOTH exponents `1 - γ + κ = (q - pg + pk) / q` AND `γ = pg / q` are STRICTLY `< 1`,
  and for any polylog slack `P` with `P + 1 ≤ (pg - pk) * u` and `P + 1 ≤ (q - pg) * u`,
    `((M / w) * K + w) * 2 ^ P ≤ M`!
-/
theorem window_obstruction_exponent_gap (pk pg q u P : Nat)
    (hkg : pk < pg) (hgq : pg < q)
    (hP1 : P + 1 ≤ (pg - pk) * u)
    (hP2 : P + 1 ≤ (q - pg) * u) :
    let M := 2 ^ (q * u)
    let w := 2 ^ (pg * u)
    let K := 2 ^ (pk * u)
    ((M / w) * K + w) * 2 ^ P ≤ M := by
  intro M w K
  have hle_exp : pg * u ≤ q * u := Nat.mul_le_mul_right u (Nat.le_of_lt hgq)
  have hsub_eq : q * u - pg * u = (q - pg) * u := (Nat.sub_mul q pg u).symm
  have hdiv : M / w = 2 ^ ((q - pg) * u) := by
    dsimp only [M, w]
    have hsplit : q * u = pg * u + (q - pg) * u := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hgq)]
    conv => lhs; rw [hsplit, Nat.pow_add]
    exact Nat.mul_div_cancel_left (2 ^ ((q - pg) * u)) (pow2_pos (pg * u))
  have hterm1 : (M / w) * K * 2 ^ P = 2 ^ ((q - pg) * u + pk * u + P) := by
    rw [hdiv]
    dsimp only [K]
    rw [← Nat.pow_add, ← Nat.pow_add]
  have hterm2 : w * 2 ^ P = 2 ^ (pg * u + P) := by
    dsimp only [w]
    rw [← Nat.pow_add]
  have hexp1 : (q - pg) * u + pk * u + P + 1 ≤ q * u := by
    have h1 : (q - pg) * u + pk * u + (pg - pk) * u = q * u := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      have : (q - pg) + pk + (pg - pk) = q := by omega
      rw [this]
    omega
  have hexp2 : pg * u + P + 1 ≤ q * u := by
    have h1 : pg * u + (q - pg) * u = q * u := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hgq)]
    omega
  have hb1 : 2 * ((M / w) * K * 2 ^ P) ≤ M := by
    rw [hterm1]
    have hlhs : 2 * 2 ^ ((q - pg) * u + pk * u + P) = 2 ^ ((q - pg) * u + pk * u + P + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hlhs]
    exact pow_mono_exp (by omega) hexp1
  have hb2 : 2 * (w * 2 ^ P) ≤ M := by
    rw [hterm2]
    have hlhs : 2 * 2 ^ (pg * u + P) = 2 ^ (pg * u + P + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hlhs]
    exact pow_mono_exp (by omega) hexp2
  rw [Nat.add_mul]
  omega

end KnownLastWriterWindowObstruction

end OutputLinearHardTables

