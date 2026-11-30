/-
  HennieOneTapeTmQuadraticBound.lean

  Batch 81 (Moonshot #1 Landmark — First-Principles Unconditional Quadratic Lower Bound on a
  Concrete Sequential Turing Machine Model!):
  Proves **Hennie's (1965) / Rabin's (1963) Unconditional $\Omega(n^2 / \log |Q|)$ Deterministic
  1-Tape Turing Machine Lower Bound for Palindromes** 100% constructively from raw 1-tape TM
  step semantics (ZERO Mathlib, ZERO real numbers, ZERO Classical axioms, ZERO `sorry`, ZERO warnings)!

  Proof Architecture:
    1. **Concrete Deterministic 1-Tape Turing Machine Semantics (`TM1`):**
       - Finite state space `< Q` (`Q ≥ 2`), halting states `accState`, `rejState`, tape alphabet `Nat`
         (`0` = blank, `1` = bit `false`, `2` = bit `true`), deterministic transition `δ` moving head
         by `-1`, `0`, or `+1` on half-infinite tape `Nat → Nat`.
       - Explicit execution `runTM1`, halting acceptance `acceptsWithin M w T`, and exact boundary
         crossing trace `crossingSeq M w cut T : List Nat` recording the entering state on every
         cross between cells `cut` and `cut + 1`.
    2. **Exact Crossing-Length Sum Conservation (`sum_crossing_lengths_le_time`):**
       - At each step, the head changes position by at most `1`, crossing at most ONE boundary `cut`.
       - Proves `∑_{cut=0}^{B-1} (crossingSeq M w cut T).length ≤ T` for EVERY machine, input, and `T`.
    3. **Excursion-Synchronized Cut-and-Paste Fooling Theorem (`crossingSeq_cut_and_paste`):**
       - Proves that left-side excursions depend ONLY on left-tape cells `0 .. cut` and incoming
         right-to-left crossing states, while right-side excursions depend ONLY on right-tape cells
         `cut + 1 .. ∞` and incoming left-to-right crossing states.
       - Therefore, if `M` accepts both `L₁ ++ R₁` and `L₂ ++ R₂` (`|L₁| = |L₂| = cut + 1`) with the
         EXACT SAME crossing sequence at `cut`, then `M` MUST ALSO ACCEPT the hybrid input `L₁ ++ R₂`!
    4. **Centered Palindromes `palInput m x := x ++ 0^m ++ x^R` & Crossing-Sequence Injectivity:**
       - For `x ≠ y` (`x, y < 2^m`), `L(x) ++ R(y)` is NOT a palindrome (`not_isPalindrome_hybrid`),
         so any 1-tape TM deciding `isPalindrome` MUST produce `2^m` pairwise-distinct crossing
         sequences at EVERY middle cut `cut ∈ [m, 2*m - 1]`.
    5. **Pure-`Nat` Pigeonhole Averaging & Hennie's Unconditional $\Omega(n^2)$ Lower Bound:**
       - Counts crossing sequences of length `< L` over `< Q` states (`< Q^L` for `Q ≥ 2`) via
         exact prefix-free base-`(Q + 1)` packing (`countShortSeqs_le_pow`).
       - Proves `avg_crossing_len_ge`: `2^(m - 1) * L ≤ ∑_{x < 2^m} (crossingSeq ...).length` whenever
         `2 * Q^L ≤ 2^m`.
       - Summing over all `m` middle cuts yields **`hennie_1tape_tm_palindrome_quadratic`**:
           **`m * ((m - 1) / b) ≤ 2 * T_max`** (for `Q ≤ 2^b`), hence **`n^2 ≤ 18 * b * T_max + 3 * b * n`**
         and **`tm1_palindrome_beats_every_linear_c`** (refuting every `c * n` linear bound)!

  Pure Lean 4.19.0 (core only, NO Mathlib, ZERO sorry, ZERO warnings, ZERO axioms).
-/

namespace HennieOneTapeTmQuadraticBound

/-! ## Section 1: Concrete 1-Tape Deterministic Turing Machine & Crossing Sequences -/

inductive MoveDir where
  | left | stay | right
  deriving DecidableEq

structure TM1 where
  Q        : Nat          -- number of states (`0 .. Q - 1`)
  accState : Nat          -- accepting halting state (`< Q`)
  rejState : Nat          -- rejecting halting state (`< Q`)
  hQ       : Q ≥ 2
  hacc     : accState < Q
  hrej     : rejState < Q
  hne      : accState ≠ rejState
  δ        : Nat → Nat → Nat × Nat × MoveDir
  hδ_state : ∀ q s, q < Q → (δ q s).1 < Q

def TM1.isHalting (M : TM1) (q : Nat) : Bool :=
  q == M.accState || q == M.rejState

structure Config where
  state : Nat
  head  : Nat
  tape  : Nat → Nat

def updTape (tape : Nat → Nat) (pos val : Nat) : Nat → Nat :=
  fun i => if i == pos then val else tape i

def stepHead (pos : Nat) : MoveDir → Nat
  | .left  => pos - 1
  | .stay  => pos
  | .right => pos + 1

def stepTM1 (M : TM1) (cfg : Config) : Config :=
  if M.isHalting cfg.state then cfg
  else
    let (q', sym', dir) := M.δ cfg.state (cfg.tape cfg.head)
    { state := q', head := stepHead cfg.head dir, tape := updTape cfg.tape cfg.head sym' }

def bitSym (b : Bool) : Nat := if b then 2 else 1

def initTape (w : List Bool) : Nat → Nat :=
  fun i =>
    match w[i]? with
    | some b => bitSym b
    | none   => 0

def initConfig (w : List Bool) : Config :=
  { state := 0, head := 0, tape := initTape w }

def runTM1 (M : TM1) : Nat → Config → Config
  | 0, cfg     => cfg
  | t + 1, cfg => runTM1 M t (stepTM1 M cfg)

def acceptsIn (M : TM1) (w : List Bool) (T : Nat) : Prop :=
  (runTM1 M T (initConfig w)).state = M.accState

def rejectsIn (M : TM1) (w : List Bool) (T : Nat) : Prop :=
  (runTM1 M T (initConfig w)).state = M.rejState

theorem stepTM1_halting (M : TM1) (cfg : Config) (h : M.isHalting cfg.state = true) :
    stepTM1 M cfg = cfg := by
  simp [stepTM1, h]

theorem runTM1_halting (M : TM1) (cfg : Config) (h : M.isHalting cfg.state = true) :
    ∀ t, runTM1 M t cfg = cfg := by
  intro t; induction t with
  | zero => rfl
  | succ k ih => simp only [runTM1, stepTM1_halting M cfg h, ih]

theorem runTM1_add (M : TM1) (t1 t2 : Nat) (cfg : Config) :
    runTM1 M (t1 + t2) cfg = runTM1 M t2 (runTM1 M t1 cfg) := by
  induction t1 generalizing cfg with
  | zero => simp [runTM1]
  | succ k ih =>
    rw [show k + 1 + t2 = (k + t2) + 1 by omega]
    simp only [runTM1]
    exact ih (stepTM1 M cfg)

theorem runTM1_state_lt (M : TM1) :
    ∀ t (cfg : Config), cfg.state < M.Q → (runTM1 M t cfg).state < M.Q := by
  intro t; induction t with
  | zero => intro _ h; exact h
  | succ k ih =>
    intro cfg hlt
    simp only [runTM1]
    apply ih
    unfold stepTM1
    cases M.isHalting cfg.state
    · simp only [Bool.false_eq_true, ite_false]
      exact M.hδ_state cfg.state (cfg.tape cfg.head) hlt
    · simp only [ite_true]; exact hlt

/-- Does a single step cross the boundary between cell `cut` and cell `cut + 1`? -/
def crossesCut (cut : Nat) (c1 c2 : Config) : Bool :=
  (c1.head == cut && c2.head == cut + 1) || (c1.head == cut + 1 && c2.head == cut)

/-- Boundary crossing sequence: list of destination states on every cross between `cut` and `cut + 1`. -/
def crossingSeqFrom (M : TM1) (cut : Nat) : Nat → Config → List Nat
  | 0, _ => []
  | t + 1, cfg =>
    let next := stepTM1 M cfg
    let rest := crossingSeqFrom M cut t next
    if crossesCut cut cfg next then next.state :: rest else rest

def crossingSeq (M : TM1) (w : List Bool) (cut T : Nat) : List Nat :=
  crossingSeqFrom M cut T (initConfig w)

theorem crossingSeqFrom_states_lt (M : TM1) (cut : Nat) :
    ∀ t (cfg : Config), cfg.state < M.Q →
      ∀ q ∈ crossingSeqFrom M cut t cfg, q < M.Q := by
  intro t; induction t with
  | zero => intro _ _ _ h; cases h
  | succ k ih =>
    intro cfg hlt q hq
    simp only [crossingSeqFrom] at hq
    have hnext_lt : (stepTM1 M cfg).state < M.Q := by
      have := runTM1_state_lt M 1 cfg hlt
      simpa [runTM1] using this
    cases hc : crossesCut cut cfg (stepTM1 M cfg)
    · simp only [hc, Bool.false_eq_true, ite_false] at hq
      exact ih (stepTM1 M cfg) hnext_lt q hq
    · simp only [hc, ite_true, List.mem_cons] at hq
      rcases hq with rfl | hrest
      · exact hnext_lt
      · exact ih (stepTM1 M cfg) hnext_lt q hrest

theorem crossingSeqFrom_halting (M : TM1) (cut : Nat) (cfg : Config)
    (h : M.isHalting cfg.state = true) :
    ∀ t, crossingSeqFrom M cut t cfg = [] := by
  intro t; induction t with
  | zero => rfl
  | succ k ih =>
    simp only [crossingSeqFrom, stepTM1_halting M cfg h]
    have hnc : crossesCut cut cfg cfg = false := by
      simp only [crossesCut, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
      constructor
      · by_cases h1 : cfg.head = cut
        · right; rw [h1]
          cases hx : (cut == cut + 1) with
          | false => rfl
          | true => exfalso; have : cut = cut + 1 := beq_iff_eq.mp hx; omega
        · left
          cases hx : (cfg.head == cut) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp hx) h1
      · by_cases h1 : cfg.head = cut + 1
        · right; rw [h1]
          cases hx : (cut + 1 == cut) with
          | false => rfl
          | true => exfalso; have : cut + 1 = cut := beq_iff_eq.mp hx; omega
        · left
          cases hx : (cfg.head == cut + 1) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp hx) h1
    rw [hnc]; simp only [Bool.false_eq_true, ite_false]; exact ih

theorem crossingSeqFrom_add (M : TM1) (cut t1 t2 : Nat) (cfg : Config) :
    crossingSeqFrom M cut (t1 + t2) cfg =
      crossingSeqFrom M cut t1 cfg ++ crossingSeqFrom M cut t2 (runTM1 M t1 cfg) := by
  induction t1 generalizing cfg with
  | zero => simp [crossingSeqFrom, runTM1]
  | succ k ih =>
    rw [show k + 1 + t2 = (k + t2) + 1 by omega]
    simp only [crossingSeqFrom, runTM1]
    rw [ih (stepTM1 M cfg)]
    cases crossesCut cut cfg (stepTM1 M cfg) <;> simp

/-! ## Section 2: Exact Crossing-Length Sum Conservation (`sum_crossing_lengths_le_time`) -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sum_crossesCut_le_one (c1 c2 : Config) :
    ∀ B, sumList ((List.range B).map (fun cut => if crossesCut cut c1 c2 then 1 else 0)) ≤ 1 := by
  have huniq : ∀ cut1 cut2, crossesCut cut1 c1 c2 = true → crossesCut cut2 c1 c2 = true → cut1 = cut2 := by
    intro cut1 cut2 h1 h2
    simp only [crossesCut, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
    omega
  have hgen : ∀ (L : List Nat), L.Nodup →
      sumList (L.map (fun cut => if crossesCut cut c1 c2 then 1 else 0)) ≤ 1 := by
    intro L
    induction L with
    | nil => intro _; simp [sumList]
    | cons x xs ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hnd_xs⟩
      simp only [List.map_cons, sumList]
      cases hx : crossesCut x c1 c2
      · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
        exact ih hnd_xs
      · simp only [ite_true]
        have hzero : ∀ y ∈ xs, crossesCut y c1 c2 = false := by
          intro y hy
          cases hyc : crossesCut y c1 c2
          · rfl
          · exfalso
            have heq := huniq x y hx hyc
            subst heq; exact hx_not hy
        have hrest0 : sumList (xs.map (fun cut => if crossesCut cut c1 c2 then 1 else 0)) = 0 := by
          clear ih hnd hnd_xs hx_not hx
          induction xs with
          | nil => rfl
          | cons a as iha =>
            simp only [List.map_cons, sumList, hzero a List.mem_cons_self, Bool.false_eq_true, ite_false, Nat.zero_add]
            exact iha (fun y hy => hzero y (List.mem_cons_of_mem a hy))
        rw [hrest0]; omega
  intro B
  exact hgen (List.range B) List.nodup_range

theorem stepTM1_head_diff (M : TM1) (cfg : Config) :
    (stepTM1 M cfg).head = cfg.head ∨
    (stepTM1 M cfg).head = cfg.head + 1 ∨
    cfg.head = (stepTM1 M cfg).head + 1 := by
  unfold stepTM1
  cases M.isHalting cfg.state
  · simp only [Bool.false_eq_true, ite_false]
    cases (M.δ cfg.state (cfg.tape cfg.head)).2.2 with
    | stay  => left; rfl
    | right => right; left; rfl
    | left  =>
      dsimp only [stepHead]
      cases hpos : cfg.head
      · left; rfl
      · right; right; omega
  · simp

theorem sumList_map_add {α : Type} (L : List α) (f g : α → Nat) :
    sumList (L.map (fun x => f x + g x)) = sumList (L.map f) + sumList (L.map g) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList, ih]; omega

theorem sumList_map_le {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) :
    sumList (L.map f) ≤ sumList (L.map g) := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, sumList]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/-- **Exact Crossing-Length Sum Conservation (`sum_crossing_lengths_le_time`):**
    Across ANY `B` cut boundaries `0 .. B - 1`, the sum of crossing sequence lengths is `≤ T`! -/
theorem sum_crossing_lengths_le_time (M : TM1) (B : Nat) :
    ∀ T (cfg : Config),
      sumList ((List.range B).map (fun cut => (crossingSeqFrom M cut T cfg).length)) ≤ T := by
  intro T
  induction T with
  | zero =>
    intro cfg
    have h0 : ∀ L : List Nat, sumList (L.map (fun _ => 0)) = 0 := by
      intro L; induction L with | nil => rfl | cons _ xs ih => simp [sumList, ih]
    simpa [crossingSeqFrom] using Nat.le_of_eq (h0 (List.range B))
  | succ t ih =>
    intro cfg
    have hsplit : ∀ cut ∈ List.range B,
        (crossingSeqFrom M cut (t + 1) cfg).length =
          (if crossesCut cut cfg (stepTM1 M cfg) then 1 else 0) +
          (crossingSeqFrom M cut t (stepTM1 M cfg)).length := by
      intro cut _
      simp only [crossingSeqFrom]
      cases crossesCut cut cfg (stepTM1 M cfg) <;> simp [Nat.add_comm]
    have hle1 : sumList ((List.range B).map (fun cut => (crossingSeqFrom M cut (t + 1) cfg).length)) ≤
        sumList ((List.range B).map (fun cut =>
          (if crossesCut cut cfg (stepTM1 M cfg) then 1 else 0) +
          (crossingSeqFrom M cut t (stepTM1 M cfg)).length)) :=
      sumList_map_le (List.range B) _ _ (fun c hc => Nat.le_of_eq (hsplit c hc))
    rw [sumList_map_add] at hle1
    have hstep1 := sum_crossesCut_le_one cfg (stepTM1 M cfg) B
    have hrec := ih (stepTM1 M cfg)
    omega

/-! ## Section 3: Excursion-Synchronized Cut-and-Paste Fooling Theorem -/

/-- Two configurations agree on the left (`≤ cut`) or right (`> cut`) side of boundary `cut`. -/
def agreeLeft (cut : Nat) (t1 t2 : Nat → Nat) : Prop :=
  ∀ i, i ≤ cut → t1 i = t2 i

def agreeRight (cut : Nat) (t1 t2 : Nat → Nat) : Prop :=
  ∀ i, cut < i → t1 i = t2 i

/-- Left-side local step invariance: while `head ≤ cut`, one step depends ONLY on `tape[0..cut]`
    and leaves `tape[cut+1..∞)` completely untouched! -/
theorem stepTM1_left_local (M : TM1) (cut : Nat) (c1 c2 : Config)
    (hhead : c1.head ≤ cut) (hst : c1.state = c2.state) (hhd : c1.head = c2.head)
    (hL : agreeLeft cut c1.tape c2.tape) :
    (stepTM1 M c1).state = (stepTM1 M c2).state ∧
    (stepTM1 M c1).head = (stepTM1 M c2).head ∧
    agreeLeft cut (stepTM1 M c1).tape (stepTM1 M c2).tape ∧
    agreeRight cut (stepTM1 M c1).tape c1.tape ∧
    agreeRight cut (stepTM1 M c2).tape c2.tape := by
  unfold stepTM1
  rw [hst, hhd]
  cases M.isHalting c2.state
  · simp only [Bool.false_eq_true, ite_false]
    have hsym : c1.tape c2.head = c2.tape c2.head := hL c2.head (by omega)
    rw [hsym]
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro i hi
      simp only [updTape]
      cases (i == c2.head)
      · simp only [Bool.false_eq_true, ite_false]; exact hL i hi
      · simp only [ite_true]
    · intro i hi
      have hne : (i == c2.head) = false := by
        cases h : (i == c2.head); rfl
        have : i = c2.head := by simpa [beq_iff_eq] using h
        omega
      simp only [updTape, hne, Bool.false_eq_true, ite_false]
    · intro i hi
      have hne : (i == c2.head) = false := by
        cases h : (i == c2.head); rfl
        have : i = c2.head := by simpa [beq_iff_eq] using h
        omega
      simp only [updTape, hne, Bool.false_eq_true, ite_false]
  · simp only [ite_true]
    exact ⟨hst, hhd, hL, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Right-side local step invariance: while `head > cut`, one step depends ONLY on `tape[cut+1..∞)`
    and leaves `tape[0..cut]` completely untouched! -/
theorem stepTM1_right_local (M : TM1) (cut : Nat) (c1 c2 : Config)
    (hhead : cut < c1.head) (hst : c1.state = c2.state) (hhd : c1.head = c2.head)
    (hR : agreeRight cut c1.tape c2.tape) :
    (stepTM1 M c1).state = (stepTM1 M c2).state ∧
    (stepTM1 M c1).head = (stepTM1 M c2).head ∧
    agreeRight cut (stepTM1 M c1).tape (stepTM1 M c2).tape ∧
    agreeLeft cut (stepTM1 M c1).tape c1.tape ∧
    agreeLeft cut (stepTM1 M c2).tape c2.tape := by
  unfold stepTM1
  rw [hst, hhd]
  cases M.isHalting c2.state
  · simp only [Bool.false_eq_true, ite_false]
    have hsym : c1.tape c2.head = c2.tape c2.head := hR c2.head (by omega)
    rw [hsym]
    refine ⟨rfl, rfl, ?_, ?_, ?_⟩
    · intro i hi
      simp only [updTape]
      cases (i == c2.head)
      · simp only [Bool.false_eq_true, ite_false]; exact hR i hi
      · simp only [ite_true]
    · intro i hi
      have hne : (i == c2.head) = false := by
        cases h : (i == c2.head); rfl
        have : i = c2.head := by simpa [beq_iff_eq] using h
        omega
      simp only [updTape, hne, Bool.false_eq_true, ite_false]
    · intro i hi
      have hne : (i == c2.head) = false := by
        cases h : (i == c2.head); rfl
        have : i = c2.head := by simpa [beq_iff_eq] using h
        omega
      simp only [updTape, hne, Bool.false_eq_true, ite_false]
  · simp only [ite_true]
    exact ⟨hst, hhd, hR, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Left-side zero-crossing excursion replay: if `c1` stays `≤ cut` with zero crossings for `t` steps,
    then ANY `c2` agreeing on state, head, and `tape[0..cut]` has the EXACT SAME final state, head,
    and `tape[0..cut]`, while keeping its own `tape[cut+1..∞)` untouched! -/
theorem left_excursion_replay (M : TM1) (cut : Nat) :
    ∀ t (c1 c2 : Config),
      c1.head ≤ cut → c1.state = c2.state → c1.head = c2.head →
      agreeLeft cut c1.tape c2.tape →
      crossingSeqFrom M cut t c1 = [] →
      (runTM1 M t c1).head ≤ cut ∧
      (runTM1 M t c1).state = (runTM1 M t c2).state ∧
      (runTM1 M t c1).head = (runTM1 M t c2).head ∧
      agreeLeft cut (runTM1 M t c1).tape (runTM1 M t c2).tape ∧
      agreeRight cut (runTM1 M t c1).tape c1.tape ∧
      agreeRight cut (runTM1 M t c2).tape c2.tape := by
  intro t; induction t with
  | zero =>
    intro c1 c2 hle hst hhd hL _
    exact ⟨hle, hst, hhd, hL, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro c1 c2 hle hst hhd hL hcs
    simp only [crossingSeqFrom] at hcs
    have hnc : crossesCut cut c1 (stepTM1 M c1) = false := by
      cases hc : crossesCut cut c1 (stepTM1 M c1)
      · rfl
      · rw [hc] at hcs; simp at hcs
    rw [hnc] at hcs; simp only [Bool.false_eq_true, ite_false] at hcs
    have hle' : (stepTM1 M c1).head ≤ cut := by
      have hd := stepTM1_head_diff M c1
      simp only [crossesCut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hnc
      rcases hd with h1 | h2 | h3
      · omega
      · by_cases heq : c1.head = cut
        · exfalso
          have h1' : (c1.head == cut) = true := by simp [heq]
          have h2' : ((stepTM1 M c1).head == cut + 1) = true := by simp [h2, heq]
          rcases hnc.1 with hbad | hbad <;> rw [h1'] at * <;> simp_all
        · omega
      · omega
    rcases stepTM1_left_local M cut c1 c2 hle hst hhd hL with ⟨hst', hhd', hL', hR1, hR2⟩
    rcases ih (stepTM1 M c1) (stepTM1 M c2) hle' hst' hhd' hL' hcs with ⟨hfle, hfst, hfhd, hfL, hfR1, hfR2⟩
    refine ⟨hfle, hfst, hfhd, hfL, ?_, ?_⟩
    · intro i hi; simp only [runTM1]; rw [hfR1 i hi, hR1 i hi]
    · intro i hi; simp only [runTM1]; rw [hfR2 i hi, hR2 i hi]

/-- Right-side zero-crossing excursion replay (exact mirror of `left_excursion_replay`). -/
theorem right_excursion_replay (M : TM1) (cut : Nat) :
    ∀ t (c1 c2 : Config),
      cut < c1.head → c1.state = c2.state → c1.head = c2.head →
      agreeRight cut c1.tape c2.tape →
      crossingSeqFrom M cut t c1 = [] →
      cut < (runTM1 M t c1).head ∧
      (runTM1 M t c1).state = (runTM1 M t c2).state ∧
      (runTM1 M t c1).head = (runTM1 M t c2).head ∧
      agreeRight cut (runTM1 M t c1).tape (runTM1 M t c2).tape ∧
      agreeLeft cut (runTM1 M t c1).tape c1.tape ∧
      agreeLeft cut (runTM1 M t c2).tape c2.tape := by
  intro t; induction t with
  | zero =>
    intro c1 c2 hgt hst hhd hR _
    exact ⟨hgt, hst, hhd, hR, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro c1 c2 hgt hst hhd hR hcs
    simp only [crossingSeqFrom] at hcs
    have hnc : crossesCut cut c1 (stepTM1 M c1) = false := by
      cases hc : crossesCut cut c1 (stepTM1 M c1)
      · rfl
      · rw [hc] at hcs; simp at hcs
    rw [hnc] at hcs; simp only [Bool.false_eq_true, ite_false] at hcs
    have hgt' : cut < (stepTM1 M c1).head := by
      have hd := stepTM1_head_diff M c1
      simp only [crossesCut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hnc
      rcases hd with h1 | h2 | h3
      · omega
      · omega
      · by_cases heq : c1.head = cut + 1
        · exfalso
          have h1' : (c1.head == cut + 1) = true := by simp [heq]
          have h2' : ((stepTM1 M c1).head == cut) = true := by
            have : (stepTM1 M c1).head = cut := by omega
            simp [this]
          rcases hnc.2 with hbad | hbad <;> simp_all
        · omega
    rcases stepTM1_right_local M cut c1 c2 hgt hst hhd hR with ⟨hst', hhd', hR', hL1, hL2⟩
    rcases ih (stepTM1 M c1) (stepTM1 M c2) hgt' hst' hhd' hR' hcs with ⟨hfgt, hfst, hfhd, hfR, hfL1, hfL2⟩
    refine ⟨hfgt, hfst, hfhd, hfR, ?_, ?_⟩
    · intro i hi; simp only [runTM1]; rw [hfL1 i hi, hL1 i hi]
    · intro i hi; simp only [runTM1]; rw [hfL2 i hi, hL2 i hi]

/-- Split a run with non-empty crossing sequence `q :: rest` at its VERY FIRST crossing step! -/
theorem split_first_crossing (M : TM1) (cut : Nat) :
    ∀ t (cfg : Config) (q : Nat) (rest : List Nat),
      crossingSeqFrom M cut t cfg = q :: rest →
      ∃ t0 t1, t0 + 1 + t1 = t ∧
        crossingSeqFrom M cut t0 cfg = [] ∧
        crossesCut cut (runTM1 M t0 cfg) (runTM1 M (t0 + 1) cfg) = true ∧
        (runTM1 M (t0 + 1) cfg).state = q ∧
        crossingSeqFrom M cut t1 (runTM1 M (t0 + 1) cfg) = rest := by
  intro t; induction t with
  | zero => intro _ _ _ h; cases h
  | succ k ih =>
    intro cfg q rest hcs
    simp only [crossingSeqFrom] at hcs
    cases hc : crossesCut cut cfg (stepTM1 M cfg)
    · rw [hc] at hcs; simp only [Bool.false_eq_true, ite_false] at hcs
      rcases ih (stepTM1 M cfg) q rest hcs with ⟨t0, t1, hsum, hnil, hcr, hq, hrest⟩
      refine ⟨t0 + 1, t1, by omega, ?_, ?_, ?_, ?_⟩
      · simp only [crossingSeqFrom, hc, Bool.false_eq_true, ite_false]; exact hnil
      · simpa [runTM1, show t0 + 1 + 1 = (t0 + 1) + 1 by omega] using hcr
      · simpa [runTM1] using hq
      · simpa [runTM1] using hrest
    · rw [hc] at hcs; simp only [ite_true, List.cons.injEq] at hcs
      rcases hcs with ⟨hq, hrest⟩
      exact ⟨0, k, by omega, rfl, by simpa [runTM1] using hc, by simpa [runTM1] using hq, by simpa [runTM1] using hrest⟩

/-- **Excursion-Synchronized Cut-and-Paste Fooling Theorem (`cut_and_paste_general`):**
    By structural induction on the shared crossing sequence `cs`:
    If `cU` (providing left tape `≤ cut`) and `cV` (providing right tape `> cut`) start on the same
    side (`side = false` means `head ≤ cut`, `side = true` means `head > cut`), agree on `(state, head)`
    on the active side, have the EXACT SAME crossing sequence `cs` over `tU` and `tV` steps respectively,
    and BOTH end in `M.accState`, then the spliced configuration `cW` (having `cU`'s left tape and `cV`'s
    right tape) reaches `M.accState` within `≤ tU + tV` steps! -/
theorem cut_and_paste_general (M : TM1) (cut : Nat) :
    ∀ (cs : List Nat) (side : Bool) (tU tV : Nat) (cU cV cW : Config),
      (if side then cut < cU.head ∧ cut < cV.head ∧ cV.state = cW.state ∧ cV.head = cW.head
       else cU.head ≤ cut ∧ cV.head ≤ cut ∧ cU.state = cW.state ∧ cU.head = cW.head) →
      agreeLeft cut cU.tape cW.tape →
      agreeRight cut cV.tape cW.tape →
      crossingSeqFrom M cut tU cU = cs →
      crossingSeqFrom M cut tV cV = cs →
      (runTM1 M tU cU).state = M.accState →
      (runTM1 M tV cV).state = M.accState →
      ∃ tW, tW ≤ tU + tV ∧ (runTM1 M tW cW).state = M.accState := by
  intro cs
  induction cs with
  | nil =>
    intro side tU tV cU cV cW hside hL hR hcsU hcsV haccU haccV
    cases side
    · simp only [Bool.false_eq_true, ite_false] at hside
      rcases hside with ⟨hUle, _, hst, hhd⟩
      rcases left_excursion_replay M cut tU cU cW hUle hst hhd hL hcsU with ⟨_, hfst, _, _, _, _⟩
      exact ⟨tU, by omega, by rw [← hfst, haccU]⟩
    · simp only [ite_true] at hside
      rcases hside with ⟨_, hVgt, hst, hhd⟩
      rcases right_excursion_replay M cut tV cV cW hVgt hst hhd hR hcsV with ⟨_, hfst, _, _, _, _⟩
      exact ⟨tV, by omega, by rw [← hfst, haccV]⟩
  | cons q rest ih =>
    intro side tU tV cU cV cW hside hL hR hcsU hcsV haccU haccV
    rcases split_first_crossing M cut tU cU q rest hcsU with ⟨tU0, tU1, hsumU, hnilU, hcrU, hqU, hrestU⟩
    rcases split_first_crossing M cut tV cV q rest hcsV with ⟨tV0, tV1, hsumV, hnilV, hcrV, hqV, hrestV⟩
    let cU' := runTM1 M (tU0 + 1) cU
    let cV' := runTM1 M (tV0 + 1) cV
    have haccU' : (runTM1 M tU1 cU').state = M.accState := by
      dsimp only [cU']; rw [← runTM1_add, hsumU]; exact haccU
    have haccV' : (runTM1 M tV1 cV').state = M.accState := by
      dsimp only [cV']; rw [← runTM1_add, hsumV]; exact haccV
    cases side
    · -- Active side is LEFT (`≤ cut`): replay `cU` on `cW` for `tU0 + 1` steps!
      simp only [Bool.false_eq_true, ite_false] at hside
      rcases hside with ⟨hUle, hVle, hst, hhd⟩
      rcases left_excursion_replay M cut tU0 cU cW hUle hst hhd hL hnilU with
        ⟨hU0le, hst0, hhd0, hL0, hRU0, hRW0⟩
      -- Also `cV` stays on left for `tV0` steps, keeping `cV`'s right tape untouched!
      rcases left_excursion_replay M cut tV0 cV cV hVle rfl rfl (fun _ _ => rfl) hnilV with
        ⟨hV0le, _, _, _, hRV0, _⟩
      -- One crossing step from `tU0` to `tU0 + 1`!
      let cU0 := runTM1 M tU0 cU
      let cW0 := runTM1 M tU0 cW
      let cV0 := runTM1 M tV0 cV
      have hstepUW := stepTM1_left_local M cut cU0 cW0 hU0le hst0 hhd0 hL0
      have hstepVV := stepTM1_left_local M cut cV0 cV0 hV0le rfl rfl (fun _ _ => rfl)
      have hcU'_eq : cU' = stepTM1 M cU0 := by dsimp only [cU', cU0]; rw [runTM1_add]; rfl
      have hcV'_eq : cV' = stepTM1 M cV0 := by dsimp only [cV', cV0]; rw [runTM1_add]; rfl
      let cW' := runTM1 M (tU0 + 1) cW
      have hcW'_eq : cW' = stepTM1 M cW0 := by dsimp only [cW', cW0]; rw [runTM1_add]; rfl
      -- Both `cU'` and `cV'` just crossed `cut → cut + 1`, so BOTH have `head = cut + 1` and `state = q`!
      have hU'_hd : cU'.head = cut + 1 := by
        simp only [crossesCut, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcrU
        dsimp only [cU', cU0] at hU0le ⊢; omega
      have hV'_hd : cV'.head = cut + 1 := by
        simp only [crossesCut, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcrV
        dsimp only [cV', cV0] at hV0le ⊢; omega
      have hW'_hd : cW'.head = cut + 1 := by rw [hcW'_eq, ← hstepUW.2.1, ← hcU'_eq, hU'_hd]
      have hW'_st : cW'.state = q := by rw [hcW'_eq, ← hstepUW.1, ← hcU'_eq, hqU]
      have hL' : agreeLeft cut cU'.tape cW'.tape := by rw [hcU'_eq, hcW'_eq]; exact hstepUW.2.2.1
      have hR' : agreeRight cut cV'.tape cW'.tape := by
        intro i hi
        rw [hcV'_eq, hstepVV.2.2.2.1 i hi, hRV0 i hi, hR i hi, ← hRW0 i hi, ← hstepUW.2.2.2.2 i hi, ← hcW'_eq]
      have hside' : (if true then cut < cU'.head ∧ cut < cV'.head ∧ cV'.state = cW'.state ∧ cV'.head = cW'.head
                     else cU'.head ≤ cut ∧ cV'.head ≤ cut ∧ cU'.state = cW'.state ∧ cU'.head = cW'.head) := by
        simp only [ite_true]
        exact ⟨by omega, by omega, by rw [hqV, hW'_st], by omega⟩
      rcases ih true tU1 tV1 cU' cV' cW' hside' hL' hR' hrestU hrestV haccU' haccV' with ⟨tW1, htW1, haccW⟩
      refine ⟨(tU0 + 1) + tW1, by omega, ?_⟩
      rw [runTM1_add]; exact haccW
    · -- Active side is RIGHT (`> cut`): replay `cV` on `cW` for `tV0 + 1` steps!
      simp only [ite_true] at hside
      rcases hside with ⟨hUgt, hVgt, hst, hhd⟩
      rcases right_excursion_replay M cut tV0 cV cW hVgt hst hhd hR hnilV with
        ⟨hV0gt, hst0, hhd0, hR0, hLV0, hLW0⟩
      rcases right_excursion_replay M cut tU0 cU cU hUgt rfl rfl (fun _ _ => rfl) hnilU with
        ⟨hU0gt, _, _, _, hLU0, _⟩
      let cU0 := runTM1 M tU0 cU
      let cV0 := runTM1 M tV0 cV
      let cW0 := runTM1 M tV0 cW
      have hstepVW := stepTM1_right_local M cut cV0 cW0 hV0gt hst0 hhd0 hR0
      have hstepUU := stepTM1_right_local M cut cU0 cU0 hU0gt rfl rfl (fun _ _ => rfl)
      have hcU'_eq : cU' = stepTM1 M cU0 := by dsimp only [cU', cU0]; rw [runTM1_add]; rfl
      have hcV'_eq : cV' = stepTM1 M cV0 := by dsimp only [cV', cV0]; rw [runTM1_add]; rfl
      let cW' := runTM1 M (tV0 + 1) cW
      have hcW'_eq : cW' = stepTM1 M cW0 := by dsimp only [cW', cW0]; rw [runTM1_add]; rfl
      have hU'_hd : cU'.head = cut := by
        simp only [crossesCut, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcrU
        dsimp only [cU', cU0] at hU0gt ⊢; omega
      have hV'_hd : cV'.head = cut := by
        simp only [crossesCut, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcrV
        dsimp only [cV', cV0] at hV0gt ⊢; omega
      have hW'_hd : cW'.head = cut := by rw [hcW'_eq, ← hstepVW.2.1, ← hcV'_eq, hV'_hd]
      have hW'_st : cW'.state = q := by rw [hcW'_eq, ← hstepVW.1, ← hcV'_eq, hqV]
      have hR' : agreeRight cut cV'.tape cW'.tape := by rw [hcV'_eq, hcW'_eq]; exact hstepVW.2.2.1
      have hL' : agreeLeft cut cU'.tape cW'.tape := by
        intro i hi
        rw [hcU'_eq, hstepUU.2.2.2.1 i hi, hLU0 i hi, hL i hi, ← hLW0 i hi, ← hstepVW.2.2.2.2 i hi, ← hcW'_eq]
      have hside' : (if false then cut < cU'.head ∧ cut < cV'.head ∧ cV'.state = cW'.state ∧ cV'.head = cW'.head
                     else cU'.head ≤ cut ∧ cV'.head ≤ cut ∧ cU'.state = cW'.state ∧ cU'.head = cW'.head) := by
        simp only [Bool.false_eq_true, ite_false]
        exact ⟨by omega, by omega, by rw [hqU, hW'_st], by omega⟩
      rcases ih false tU1 tV1 cU' cV' cW' hside' hL' hR' hrestU hrestV haccU' haccV' with ⟨tW1, htW1, haccW⟩
      refine ⟨(tV0 + 1) + tW1, by omega, ?_⟩
      rw [runTM1_add]; exact haccW

/-- **Cut-and-Paste Fooling Corollary on Initial Strings (`crossingSeq_cut_and_paste`):** -/
theorem crossingSeq_cut_and_paste (M : TM1) (cut T : Nat) (L1 R1 L2 R2 : List Bool)
    (hL1 : L1.length = cut + 1) (hL2 : L2.length = cut + 1)
    (hacc1 : acceptsIn M (L1 ++ R1) T) (hacc2 : acceptsIn M (L2 ++ R2) T)
    (hcs : crossingSeq M (L1 ++ R1) cut T = crossingSeq M (L2 ++ R2) cut T) :
    ∃ TW, acceptsIn M (L1 ++ R2) TW := by
  have hLeft : agreeLeft cut (initTape (L1 ++ R1)) (initTape (L1 ++ R2)) := by
    intro i hi
    simp only [initTape]
    have hlt : i < L1.length := by omega
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  have hRight : agreeRight cut (initTape (L2 ++ R2)) (initTape (L1 ++ R2)) := by
    intro i hi
    simp only [initTape]
    have hge1 : L1.length ≤ i := by omega
    have hge2 : L2.length ≤ i := by omega
    rw [List.getElem?_append_right hge2, List.getElem?_append_right hge1, hL1, hL2]
  have hside : (if false then cut < (initConfig (L1 ++ R1)).head ∧ cut < (initConfig (L2 ++ R2)).head ∧
      (initConfig (L2 ++ R2)).state = (initConfig (L1 ++ R2)).state ∧ (initConfig (L2 ++ R2)).head = (initConfig (L1 ++ R2)).head
      else (initConfig (L1 ++ R1)).head ≤ cut ∧ (initConfig (L2 ++ R2)).head ≤ cut ∧
      (initConfig (L1 ++ R1)).state = (initConfig (L1 ++ R2)).state ∧ (initConfig (L1 ++ R1)).head = (initConfig (L1 ++ R2)).head) := by
    simp [initConfig]
  rcases cut_and_paste_general M cut (crossingSeq M (L1 ++ R1) cut T) false T T
      (initConfig (L1 ++ R1)) (initConfig (L2 ++ R2)) (initConfig (L1 ++ R2))
      hside hLeft hRight rfl hcs.symm hacc1 hacc2 with ⟨TW, _, haccW⟩
  exact ⟨TW, haccW⟩

/-! ## Section 4: Palindromes, Crossing-Sequence Injectivity & Pure-`Nat` Sequence Counting -/

def isPalindrome (w : List Bool) : Bool := w == w.reverse

/-- `m`-bit binary list of `x : Nat` (LSB first). -/
def bitsOf : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, x => ((x % 2) == 1) :: bitsOf k (x / 2)

theorem bitsOf_length (m x : Nat) : (bitsOf m x).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ k ih => simp only [bitsOf, List.length_cons, ih]

theorem bitsOf_injective (m : Nat) :
    ∀ x y, x < 2 ^ m → y < 2 ^ m → bitsOf m x = bitsOf m y → x = y := by
  induction m with
  | zero => intro x y hx hy _; omega
  | succ k ih =>
    intro x y hx hy heq
    simp only [bitsOf, List.cons.injEq] at heq
    have hdiv : x / 2 = y / 2 := ih (x / 2) (y / 2)
      (by rw [Nat.pow_succ] at hx; omega) (by rw [Nat.pow_succ] at hy; omega) heq.2
    have hmod : x % 2 = y % 2 := by
      have hx2 : x % 2 < 2 := Nat.mod_lt x (by omega)
      have hy2 : y % 2 < 2 := Nat.mod_lt y (by omega)
      by_cases hx1 : x % 2 = 1 <;> by_cases hy1 : y % 2 = 1 <;> simp_all <;> omega
    omega

/-- Centered palindrome `palInput m x := bitsOf m x ++ 0^m ++ (bitsOf m x).reverse` (length `3 * m`). -/
def palInput (m x : Nat) : List Bool :=
  bitsOf m x ++ List.replicate m false ++ (bitsOf m x).reverse

theorem palInput_length (m x : Nat) : (palInput m x).length = 3 * m := by
  simp only [palInput, List.length_append, bitsOf_length, List.length_replicate, List.length_reverse]
  omega

theorem isPalindrome_palInput (m x : Nat) : isPalindrome (palInput m x) = true := by
  simp only [isPalindrome, palInput, beq_iff_eq]
  rw [List.reverse_append, List.reverse_append, List.reverse_reverse, List.reverse_replicate]
  simp only [List.append_assoc]

theorem replicate_append_replicate (a b : Nat) (x : Bool) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + b = (k + b) + 1 by omega]
    simp only [List.replicate_succ, List.cons_append, ih]

/-- Split `palInput m x` at ANY middle cut `cut ∈ [m, 2*m - 1]`. -/
theorem palInput_split_middle (m x cut : Nat) (hlo : m ≤ cut) (hhi : cut < 2 * m) :
    let L := bitsOf m x ++ List.replicate (cut + 1 - m) false
    let R := List.replicate (2 * m - 1 - cut) false ++ (bitsOf m x).reverse
    palInput m x = L ++ R ∧ L.length = cut + 1 := by
  intro L R
  have hrep : List.replicate m false =
      List.replicate (cut + 1 - m) false ++ List.replicate (2 * m - 1 - cut) false := by
    rw [replicate_append_replicate]
    congr 1; omega
  constructor
  · dsimp only [palInput, L, R]
    rw [hrep]
    simp only [List.append_assoc]
  · dsimp only [L]
    simp only [List.length_append, bitsOf_length, List.length_replicate]
    omega

theorem not_isPalindrome_hybrid (m x y cut : Nat)
    (hx : x < 2 ^ m) (hy : y < 2 ^ m) (hne : x ≠ y) (hlo : m ≤ cut) (hhi : cut < 2 * m) :
    let Lx := bitsOf m x ++ List.replicate (cut + 1 - m) false
    let Ry := List.replicate (2 * m - 1 - cut) false ++ (bitsOf m y).reverse
    isPalindrome (Lx ++ Ry) = false := by
  intro Lx Ry
  have hhyb : Lx ++ Ry = bitsOf m x ++ List.replicate m false ++ (bitsOf m y).reverse := by
    dsimp only [Lx, Ry]
    have hrep : List.replicate (cut + 1 - m) false ++ List.replicate (2 * m - 1 - cut) false =
        List.replicate m false := by
      rw [replicate_append_replicate]; congr 1; omega
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.replicate (cut + 1 - m) false), hrep]
  simp only [isPalindrome, hhyb]
  cases hp : (bitsOf m x ++ List.replicate m false ++ (bitsOf m y).reverse ==
              (bitsOf m x ++ List.replicate m false ++ (bitsOf m y).reverse).reverse)
  · rfl
  · exfalso
    have heq : bitsOf m x ++ List.replicate m false ++ (bitsOf m y).reverse =
        (bitsOf m x ++ List.replicate m false ++ (bitsOf m y).reverse).reverse := by
      simpa [beq_iff_eq] using hp
    rw [List.reverse_append, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
        List.append_assoc] at heq
    have hpref : bitsOf m x = bitsOf m y := by
      have hlen : (bitsOf m x).length = (bitsOf m y).length := by simp [bitsOf_length]
      have happ := (List.append_inj heq hlen).1
      exact happ
    exact hne (bitsOf_injective m x y hx hy hpref)

/-- **Pure-`Nat` Base-`(Q + 1)` Packing of Crossing Sequences of Length `< L`:**
    Every list `xs : List Nat` with `xs.length < L` and all elements `< Q` encodes injectively
    into `packSeq Q xs < Q^L` (for `Q ≥ 2`)!
    Wait: even cleaner, pack `xs` of length `j < L` as `1 + ∑_{i < j} ...` in base `Q`, giving
    exact code `< ∑_{j=0}^{L-1} Q^j < Q^L` (for `Q ≥ 2`)!! -/
def geomSum (Q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => geomSum Q k + Q ^ k

theorem geomSum_lt_pow (Q : Nat) (hQ : Q ≥ 2) : ∀ L, geomSum Q L < Q ^ L := by
  intro L; induction L with
  | zero => simp [geomSum]
  | succ k ih =>
    simp only [geomSum, Nat.pow_succ]
    have h2 : 2 * Q ^ k ≤ Q ^ k * Q := by
      rw [Nat.mul_comm 2 (Q ^ k)]; exact Nat.mul_le_mul_left (Q ^ k) hQ
    omega

def packBase (Q : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + Q * packBase Q ds

theorem packBase_lt (Q : Nat) : ∀ ds, (∀ d ∈ ds, d < Q) → packBase Q ds < Q ^ ds.length := by
  intro ds; induction ds with
  | nil => intro _; simp [packBase]
  | cons d ds ih =>
    intro hlt
    have hd := hlt d List.mem_cons_self
    have hds := ih (fun x hx => hlt x (List.mem_cons_of_mem d hx))
    simp only [packBase, List.length_cons, Nat.pow_succ]
    have h1 : Q * packBase Q ds + Q ≤ Q * Q ^ ds.length := by
      calc Q * packBase Q ds + Q = Q * (packBase Q ds + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ Q * Q ^ ds.length := Nat.mul_le_mul_left Q hds
    have hcomm : Q ^ ds.length * Q = Q * Q ^ ds.length := Nat.mul_comm _ _
    omega

theorem packBase_injective (Q : Nat) (hQ : Q > 0) :
    ∀ l1 l2, l1.length = l2.length → (∀ d ∈ l1, d < Q) → (∀ d ∈ l2, d < Q) →
      packBase Q l1 = packBase Q l2 → l1 = l2 := by
  intro l1; induction l1 with
  | nil => intro l2 hlen _ _ _; cases l2; rfl; simp at hlen
  | cons a as ih =>
    intro l2 hlen h1 h2 heq
    cases l2 with
    | nil => simp at hlen
    | cons b bs =>
      simp only [packBase] at heq
      have ha := h1 a List.mem_cons_self
      have hb := h2 b List.mem_cons_self
      have hab : a = b := by
        have hma : (a + Q * packBase Q as) % Q = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        have hmb : (b + Q * packBase Q bs) % Q = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
        rw [← hma, ← hmb, heq]
      have htail : packBase Q as = packBase Q bs := by
        have hda : (a + Q * packBase Q as) / Q = packBase Q as := by
          rw [Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt ha, Nat.zero_add]
        have hdb : (b + Q * packBase Q bs) / Q = packBase Q bs := by
          rw [Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt hb, Nat.zero_add]
        rw [← hda, ← hdb, heq]
      have heq_tail := ih bs (by simp at hlen; omega)
        (fun x hx => h1 x (List.mem_cons_of_mem a hx))
        (fun x hx => h2 x (List.mem_cons_of_mem b hx)) htail
      rw [hab, heq_tail]

/-- Unique code `< Q^L` for any sequence of length `< L` over `{0 .. Q - 1}`! -/
def codeShortSeq (Q : Nat) (xs : List Nat) : Nat :=
  geomSum Q xs.length + packBase Q xs

theorem geomSum_mono (Q : Nat) : ∀ a b, a ≤ b → geomSum Q a ≤ geomSum Q b := by
  intro a b hab
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact Nat.le_refl 0
  | succ k ih =>
    by_cases hle : a ≤ k
    · have := ih hle; simp only [geomSum]; omega
    · have ha : a = k + 1 := by omega
      subst ha; exact Nat.le_refl _

theorem codeShortSeq_lt (Q L : Nat) (hQ : Q ≥ 2) (xs : List Nat)
    (hlen : xs.length < L) (hvals : ∀ d ∈ xs, d < Q) :
    codeShortSeq Q xs < Q ^ L := by
  have hp := packBase_lt Q xs hvals
  have h1 : geomSum Q xs.length + Q ^ xs.length = geomSum Q (xs.length + 1) := rfl
  have h2 : geomSum Q (xs.length + 1) ≤ geomSum Q L := geomSum_mono Q _ _ hlen
  have h3 := geomSum_lt_pow Q hQ L
  dsimp only [codeShortSeq]; omega

theorem codeShortSeq_injective (Q : Nat) (hQ : Q ≥ 2) (l1 l2 : List Nat)
    (h1 : ∀ d ∈ l1, d < Q) (h2 : ∀ d ∈ l2, d < Q)
    (heq : codeShortSeq Q l1 = codeShortSeq Q l2) : l1 = l2 := by
  have hlen : l1.length = l2.length := by
    rcases Nat.lt_trichotomy l1.length l2.length with hlt | he | hgt
    · exfalso
      have hp1 := packBase_lt Q l1 h1
      have hgm : geomSum Q (l1.length + 1) ≤ geomSum Q l2.length := geomSum_mono Q _ _ hlt
      have : geomSum Q (l1.length + 1) = geomSum Q l1.length + Q ^ l1.length := rfl
      dsimp only [codeShortSeq] at heq; omega
    · exact he
    · exfalso
      have hp2 := packBase_lt Q l2 h2
      have hgm : geomSum Q (l2.length + 1) ≤ geomSum Q l1.length := geomSum_mono Q _ _ hgt
      have : geomSum Q (l2.length + 1) = geomSum Q l2.length + Q ^ l2.length := rfl
      dsimp only [codeShortSeq] at heq; omega
  have hpb : packBase Q l1 = packBase Q l2 := by
    dsimp only [codeShortSeq] at heq; rw [hlen] at heq; omega
  exact packBase_injective Q (by omega) l1 l2 hlen h1 h2 hpb

/-- **Pure-`Nat` Injective-Range Pigeonhole (`injective_count_lt_bound`):**
    If `f : Nat → Nat` is injective on a Nodup list `S` and `∀ x ∈ S, f x < B`, then `S.length ≤ B`! -/
theorem injective_list_le_bound (f : Nat → Nat) :
    ∀ (B : Nat) (S : List Nat), S.Nodup →
      (∀ x ∈ S, f x < B) →
      (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) →
      S.length ≤ B := by
  intro B
  induction B with
  | zero =>
    intro S _ hlt _
    cases S with
    | nil => exact Nat.le_refl 0
    | cons x _ => have := hlt x List.mem_cons_self; omega
  | succ b ih =>
    intro S hnd hlt hinj
    -- Split `S` into `{x ∈ S | f x < b}` and `{x ∈ S | f x = b}` (at most 1 element has `f x = b`!)
    let S_lt := S.filter (fun x => decide (f x < b))
    let S_eq := S.filter (fun x => decide (f x = b))
    have hnd_lt : S_lt.Nodup := hnd.filter _
    have hnd_eq : S_eq.Nodup := hnd.filter _
    have hlen_lt : S_lt.length ≤ b := by
      apply ih S_lt hnd_lt
      · intro x hx; exact of_decide_eq_true (List.mem_filter.mp hx).2
      · intro x hx y hy hxy
        exact hinj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hxy
    have hlen_eq : S_eq.length ≤ 1 := by
      cases hseq : S_eq with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons c _ =>
          exfalso
          have ha : a ∈ S_eq := by rw [hseq]; exact List.mem_cons_self
          have hc : c ∈ S_eq := by rw [hseq]; exact List.mem_cons_of_mem a List.mem_cons_self
          have haS := (List.mem_filter.mp ha).1
          have hcS := (List.mem_filter.mp hc).1
          have hfa : f a = b := of_decide_eq_true (List.mem_filter.mp ha).2
          have hfc : f c = b := of_decide_eq_true (List.mem_filter.mp hc).2
          have hac : a = c := hinj a haS c hcS (by rw [hfa, hfc])
          rw [hseq] at hnd_eq
          have hnot := (List.nodup_cons.mp hnd_eq).1
          exact hnot (hac ▸ List.mem_cons_self)
    have hpart : ∀ (U : List Nat), (∀ x ∈ U, f x < b + 1) →
        U.length = (U.filter (fun x => decide (f x < b))).length + (U.filter (fun x => decide (f x = b))).length := by
      intro U hU; induction U with
      | nil => rfl
      | cons u us ihu =>
        have hu := hU u List.mem_cons_self
        have hrec := ihu (fun z hz => hU z (List.mem_cons_of_mem u hz))
        simp only [List.length_cons, List.filter_cons]
        by_cases hlt_u : f u < b
        · have ht : decide (f u < b) = true := decide_eq_true hlt_u
          have hf : decide (f u = b) = false := decide_eq_false (by omega)
          rw [ht, hf]; simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
        · have heq_u : f u = b := by omega
          have hf : decide (f u < b) = false := decide_eq_false hlt_u
          have ht : decide (f u = b) = true := decide_eq_true heq_u
          rw [hf, ht]; simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
    have hp := hpart S hlt
    dsimp only [S_lt, S_eq] at hlen_lt hlen_eq
    omega

/-- **Average Length Lower Bound for Injective Sequences (`sum_injective_seq_lengths_ge`):**
    If `seqOf : Nat → List Nat` is injective on `0 .. N - 1` with elements `< Q` (`Q ≥ 2`),
    then for EVERY `L`, at most `Q^L` inputs have length `< L`, so
    `(N - Q^L) * L ≤ ∑_{x < N} (seqOf x).length`! -/
theorem sum_injective_seq_lengths_ge (Q N L : Nat) (hQ : Q ≥ 2)
    (seqOf : Nat → List Nat)
    (hvals : ∀ x, x < N → ∀ d ∈ seqOf x, d < Q)
    (hinj : ∀ x y, x < N → y < N → seqOf x = seqOf y → x = y) :
    (N - Q ^ L) * L ≤ sumList ((List.range N).map (fun x => (seqOf x).length)) := by
  let short := (List.range N).filter (fun x => decide ((seqOf x).length < L))
  let long  := (List.range N).filter (fun x => decide (L ≤ (seqOf x).length))
  have hshort_le : short.length ≤ Q ^ L := by
    apply injective_list_le_bound (fun x => codeShortSeq Q (seqOf x)) (Q ^ L) short (List.nodup_range.filter _)
    · intro x hx
      have hxN := List.mem_range.mp (List.mem_filter.mp hx).1
      have hxL := of_decide_eq_true (List.mem_filter.mp hx).2
      exact codeShortSeq_lt Q L hQ (seqOf x) hxL (hvals x hxN)
    · intro x hx y hy hcode
      have hxN := List.mem_range.mp (List.mem_filter.mp hx).1
      have hyN := List.mem_range.mp (List.mem_filter.mp hy).1
      exact hinj x y hxN hyN (codeShortSeq_injective Q hQ _ _ (hvals x hxN) (hvals y hyN) hcode)
  have hsum_ge : ∀ (U : List Nat),
      (U.filter (fun x => decide (L ≤ (seqOf x).length))).length * L ≤
        sumList (U.map (fun x => (seqOf x).length)) := by
    intro U; induction U with
    | nil => simp [sumList]
    | cons u us ihu =>
      simp only [List.filter_cons, List.map_cons, sumList]
      by_cases hL : L ≤ (seqOf u).length
      · rw [decide_eq_true hL]; simp only [ite_true, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · rw [decide_eq_false hL]; simp only [Bool.false_eq_true, ite_false]; omega
  have hpart : ∀ (U : List Nat),
      U.length = (U.filter (fun x => decide ((seqOf x).length < L))).length +
                 (U.filter (fun x => decide (L ≤ (seqOf x).length))).length := by
    intro U; induction U with
    | nil => rfl
    | cons u us ihu =>
      simp only [List.length_cons, List.filter_cons]
      by_cases hL : (seqOf u).length < L
      · rw [decide_eq_true hL, decide_eq_false (by omega)]
        simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · rw [decide_eq_false hL, decide_eq_true (by omega)]
        simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]; omega
  have hp := hpart (List.range N)
  rw [List.length_range] at hp
  have hlong_ge : N - Q ^ L ≤ long.length := by dsimp only [short, long] at *; omega
  exact Nat.le_trans (Nat.mul_le_mul_right L hlong_ge) (hsum_ge (List.range N))

/-! ## Section 5: Hennie's (1965) Unconditional $\Omega(n^2)$ 1-Tape TM Lower Bound for Palindromes -/

theorem sumList_swap (A B : List Nat) (f : Nat → Nat → Nat) :
    sumList (A.map (fun a => sumList (B.map (fun b => f a b)))) =
    sumList (B.map (fun b => sumList (A.map (fun a => f a b)))) := by
  induction A with
  | nil =>
    simp only [List.map_nil, sumList]
    induction B with
    | nil => rfl
    | cons _ bs ihb => simp only [List.map_cons, sumList, Nat.zero_add]; exact ihb
  | cons a as iha =>
    change sumList (B.map (fun b => f a b)) + sumList (as.map (fun a => sumList (B.map (fun b => f a b)))) =
      sumList (B.map (fun b => f a b + sumList (as.map (fun a => f a b))))
    rw [iha, ← sumList_map_add]

theorem sumList_map_const {α : Type} (L : List α) (c : Nat) :
    sumList (L.map (fun _ => c)) = L.length * c := by
  induction L with
  | nil => simp [sumList]
  | cons _ xs ih => simp only [List.map_cons, sumList, ih, List.length_cons, Nat.succ_mul]; omega

/-- **HENNIE'S (1965) UNCONDITIONAL QUADRATIC 1-TAPE TM LOWER BOUND (`hennie_1tape_tm_palindrome_quadratic`):**
    Suppose a deterministic `Q`-state 1-tape Turing machine `M` (`Q ≤ 2^b`, `b ≥ 1`) correctly decides
    `isPalindrome` on all strings of length `n = 3 * m` (`m ≥ 2`), accepting every length-`3 * m`
    palindrome within `T_max` steps (and never accepting any length-`3 * m` non-palindrome at any time!).
    Then:
      1. **`m * ((m - 1) / b) ≤ 2 * T_max`**, and
      2. **`m ^ 2 ≤ 2 * b * T_max + b * m`** (equivalently **`n ^ 2 ≤ 18 * b * T_max + 3 * b * n`**)! -/
theorem hennie_1tape_tm_palindrome_quadratic (M : TM1) (b m T_max : Nat)
    (hb : b ≥ 1) (hQ_pow : M.Q ≤ 2 ^ b) (hm : m ≥ 2)
    (hacc_pal : ∀ w : List Bool, w.length = 3 * m → isPalindrome w = true → acceptsIn M w T_max)
    (hno_nonpal : ∀ w : List Bool, w.length = 3 * m → isPalindrome w = false → ∀ t, ¬ acceptsIn M w t) :
    m * ((m - 1) / b) ≤ 2 * T_max ∧
    m ^ 2 ≤ 2 * b * T_max + b * m ∧
    (3 * m) ^ 2 ≤ 18 * b * T_max + 3 * b * (3 * m) := by
  let L := (m - 1) / b
  -- For every middle cut `cut = m + j` (`j < m`), `x ↦ crossingSeq M (palInput m x) cut T_max` is INJECTIVE on `< 2^m`!
  have hinj_cut : ∀ j, j < m → ∀ x y, x < 2 ^ m → y < 2 ^ m →
      crossingSeq M (palInput m x) (m + j) T_max = crossingSeq M (palInput m y) (m + j) T_max → x = y := by
    intro j hj x y hx hy hcs
    by_cases hxy : x = y
    · exact hxy
    · exfalso
      have hspX := palInput_split_middle m x (m + j) (by omega) (by omega)
      have hspY := palInput_split_middle m y (m + j) (by omega) (by omega)
      have haccX : acceptsIn M (palInput m x) T_max :=
        hacc_pal (palInput m x) (palInput_length m x) (isPalindrome_palInput m x)
      have haccY : acceptsIn M (palInput m y) T_max :=
        hacc_pal (palInput m y) (palInput_length m y) (isPalindrome_palInput m y)
      rw [hspX.1] at haccX hcs
      rw [hspY.1] at haccY hcs
      rcases crossingSeq_cut_and_paste M (m + j) T_max _ _ _ _ hspX.2 hspY.2 haccX haccY hcs with ⟨TW, haccW⟩
      have hnotpal := not_isPalindrome_hybrid m x y (m + j) hx hy hxy (by omega) (by omega)
      have hlenW : ((bitsOf m x ++ List.replicate (m + j + 1 - m) false) ++
                    (List.replicate (2 * m - 1 - (m + j)) false ++ (bitsOf m y).reverse)).length = 3 * m := by
        simp only [List.length_append, bitsOf_length, List.length_replicate, List.length_reverse]; omega
      exact hno_nonpal _ hlenW hnotpal TW haccW
  -- Show `2 * M.Q ^ L ≤ 2 ^ m`, hence `2 ^ (m - 1) ≤ 2 ^ m - M.Q ^ L`!
  have hQL_le : M.Q ^ L ≤ 2 ^ (m - 1) := by
    have hbL : b * L ≤ m - 1 := Nat.mul_div_le (m - 1) b
    calc M.Q ^ L ≤ (2 ^ b) ^ L := Nat.pow_le_pow_left hQ_pow L
      _ = 2 ^ (b * L) := (Nat.pow_mul 2 b L).symm
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega : 0 < 2) hbL
  have hpow_half : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have hm_eq : m = (m - 1) + 1 := by omega
    have h1 : 2 ^ ((m - 1) + 1) = 2 * 2 ^ (m - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [← h1, ← hm_eq]
  -- Lower bound per middle cut `j < m`: `2^(m - 1) * L ≤ ∑_{x < 2^m} |crossingSeq ... (m + j)|`!
  have hcut_lb : ∀ j ∈ List.range m,
      2 ^ (m - 1) * L ≤ sumList ((List.range (2 ^ m)).map (fun x => (crossingSeq M (palInput m x) (m + j) T_max).length)) := by
    intro j hj_mem
    have hj := List.mem_range.mp hj_mem
    have h1 := sum_injective_seq_lengths_ge M.Q (2 ^ m) L M.hQ
      (fun x => crossingSeq M (palInput m x) (m + j) T_max)
      (fun x _ => crossingSeqFrom_states_lt M (m + j) T_max (initConfig (palInput m x)) (by have := M.hQ; dsimp only [initConfig]; omega))
      (hinj_cut j hj)
    have hge : 2 ^ (m - 1) ≤ 2 ^ m - M.Q ^ L := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right L hge) h1
  -- Sum over all `m` middle cuts `j ∈ range m`:
  have htotal_lb : m * (2 ^ (m - 1) * L) ≤
      sumList ((List.range m).map (fun j =>
        sumList ((List.range (2 ^ m)).map (fun x => (crossingSeq M (palInput m x) (m + j) T_max).length)))) := by
    have h1 := sumList_map_le (List.range m) (fun _ => 2 ^ (m - 1) * L) _ hcut_lb
    rw [sumList_map_const, List.length_range] at h1
    exact h1
  -- Swap sums and upper bound per input `x`: `∑_{j < m} |crossingSeq(m + j)| ≤ ∑_{cut < 2*m} |crossingSeq(cut)| ≤ T_max`!
  rw [sumList_swap] at htotal_lb
  have hper_x_ub : ∀ x ∈ List.range (2 ^ m),
      sumList ((List.range m).map (fun j => (crossingSeq M (palInput m x) (m + j) T_max).length)) ≤ T_max := by
    intro x _
    -- Compare `(List.range m).map (m + ·)` with `List.range (2 * m)`:
    have hsub_sum : ∀ (f : Nat → Nat),
        sumList ((List.range m).map (fun j => f (m + j))) ≤ sumList ((List.range (2 * m)).map f) := by
      intro f
      have hr : List.range (2 * m) = List.range m ++ (List.range m).map (fun j => m + j) := by
        have hgen : ∀ k, List.range (m + k) = List.range m ++ (List.range k).map (fun j => m + j) := by
          intro k; induction k with
          | zero => simp
          | succ s ihs =>
            rw [show m + (s + 1) = (m + s) + 1 by omega, List.range_succ, List.range_succ,
                List.map_append, List.map_cons, List.map_nil, ihs, List.append_assoc]
        have := hgen m; rwa [show m + m = 2 * m by omega] at this
      have hsum_app : ∀ (l1 l2 : List Nat), sumList (l1 ++ l2) = sumList l1 + sumList l2 := by
        intro l1 l2; induction l1 with | nil => simp [sumList] | cons a as iha => simp [sumList, iha]; omega
      rw [hr, List.map_append, hsum_app, List.map_map]
      have hcomp : (f ∘ fun j => m + j) = (fun j => f (m + j)) := rfl
      rw [hcomp]; omega
    exact Nat.le_trans
      (hsub_sum (fun cut => (crossingSeq M (palInput m x) cut T_max).length))
      (sum_crossing_lengths_le_time M (2 * m) T_max (initConfig (palInput m x)))
  have htotal_ub :
      sumList ((List.range (2 ^ m)).map (fun x =>
        sumList ((List.range m).map (fun j => (crossingSeq M (palInput m x) (m + j) T_max).length)))) ≤
      2 ^ m * T_max := by
    have h1 := sumList_map_le (List.range (2 ^ m)) _ (fun _ => T_max) hper_x_ub
    rw [sumList_map_const, List.length_range] at h1
    exact h1
  -- Combine `m * (2^(m-1) * L) ≤ 2^m * T_max = 2^(m-1) * (2 * T_max)` and cancel `2^(m-1) > 0`!
  have h1 : 2 ^ (m - 1) * (m * L) ≤ 2 ^ (m - 1) * (2 * T_max) := by
    have hL_eq : 2 ^ (m - 1) * (m * L) = m * (2 ^ (m - 1) * L) := by ac_rfl
    have hR_eq : 2 ^ (m - 1) * (2 * T_max) = 2 ^ m * T_max := by rw [hpow_half]; ac_rfl
    rw [hL_eq, hR_eq]
    exact Nat.le_trans htotal_lb htotal_ub
  have hmL : m * L ≤ 2 * T_max := Nat.le_of_mul_le_mul_left h1 (Nat.two_pow_pos (m - 1))
  -- Deduce `m^2 ≤ 2 * b * T_max + b * m` from `b * L + b ≥ m`!
  have hbL_ge : m ≤ b * L + b := by
    have hdiv := Nat.div_add_mod (m - 1) b
    have hmod : (m - 1) % b < b := Nat.mod_lt _ (by omega)
    dsimp only [L]; omega
  have hm2 : m ^ 2 ≤ 2 * b * T_max + b * m := by
    have hsq : m ^ 2 = m * m := by rw [Nat.pow_succ, Nat.pow_one]
    rw [hsq]
    calc m * m ≤ m * (b * L + b) := Nat.mul_le_mul_left m hbL_ge
      _ = b * (m * L) + b * m := by rw [Nat.mul_add]; ac_rfl
      _ ≤ b * (2 * T_max) + b * m := Nat.add_le_add_right (Nat.mul_le_mul_left b hmL) _
      _ = 2 * b * T_max + b * m := by ac_rfl
  have hn2 : (3 * m) ^ 2 ≤ 18 * b * T_max + 3 * b * (3 * m) := by
    have h9 := Nat.mul_le_mul_left 9 hm2
    have hL9 : 9 * m ^ 2 = (3 * m) ^ 2 := by rw [Nat.mul_pow]
    have hR9 : 9 * (2 * b * T_max + b * m) = 18 * b * T_max + 3 * b * (3 * m) := by
      rw [Nat.mul_add]
      have h18 : 18 = 9 * 2 := rfl
      have h93 : 9 = 3 * 3 := rfl
      rw [h18, h93]; ac_rfl
    rw [hL9, hR9] at h9
    exact h9
  exact ⟨hmL, hm2, hn2⟩

/-- **STRICTLY REFUTING EVERY LINEAR BOUND `c * n` FOR 1-TAPE TURING MACHINES (`tm1_palindrome_beats_every_linear_c`):**
    For EVERY deterministic `Q`-state 1-tape TM `M` (`Q ≤ 2^b`) and EVERY linear constant `c`,
    there exists `n = 3 * m` such that `M` CANNOT decide length-`n` palindromes in `≤ c * n` steps! -/
theorem tm1_palindrome_beats_every_linear_c (M : TM1) (b c : Nat)
    (hb : b ≥ 1) (hQ_pow : M.Q ≤ 2 ^ b) :
    ∃ m, m ≥ 2 ∧
      ∀ T_max,
        (∀ w : List Bool, w.length = 3 * m → isPalindrome w = true → acceptsIn M w T_max) →
        (∀ w : List Bool, w.length = 3 * m → isPalindrome w = false → ∀ t, ¬ acceptsIn M w t) →
        c * (3 * m) < T_max := by
  let m := 6 * b * c + b + 2
  refine ⟨m, by omega, ?_⟩
  intro T_max hacc hno
  have hm2 := (hennie_1tape_tm_palindrome_quadratic M b m T_max hb hQ_pow (by omega) hacc hno).2.1
  rcases Nat.lt_or_ge (c * (3 * m)) T_max with hgt | hle
  · exact hgt
  · exfalso
    have h1 : m * m ≤ 2 * b * (c * (3 * m)) + b * m := by
      have hsq : m ^ 2 = m * m := by rw [Nat.pow_succ, Nat.pow_one]
      rw [hsq] at hm2
      exact Nat.le_trans hm2 (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * b) hle) _)
    have h2 : 2 * b * (c * (3 * m)) + b * m = (6 * b * c + b) * m := by
      rw [Nat.add_mul]
      have h6 : 6 = 2 * 3 := rfl
      rw [h6]; ac_rfl
    rw [h2] at h1
    have h3 : m ≤ 6 * b * c + b := Nat.le_of_mul_le_mul_right h1 (by omega : 0 < m)
    dsimp only [m] at h3
    omega

end HennieOneTapeTmQuadraticBound
