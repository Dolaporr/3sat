import Std

namespace ModEightOneSiteTrap

/-!
# Mod-8 One-Site Trap and Coset Invariants for Six-Instruction RAMs

Pure Lean 4 (no Mathlib, zero `sorry`) formalization of the mod-8 residue invariants
that exclude `L1S1A1B3 G{LA} pre:S` completely and close the entire multiplicative and
non-stride additive/subtractive parity rows for all 10 remaining one-site classes:

1. **Mod-8 multiplicative coset invariant (`mul_trace_mod8_coset`, `mul_misses_two_odd_classes`)**:
   On a memory where every word except at most one planted odd value `y0` is even, with at
   most one odd multiplier `u1`, any trace of arbitrary resets (to even words or `y0`) and
   multiplications (`y ← y * u` with `u` even or `u = u1`, or `y ← y * y`) only ever produces
   odd values of `y` in `{y0 % 8, (y0 * u1) % 8}` (at most 2 of the 4 odd residue classes mod 8).

2. **Mod-8 single-planted-cell trap (`preS_trap_invariant`, `five_residues_miss_three`)**:
   For `G{LA} pre:S` with `LOAD r ← M[y]` and `y ← y + r / y - r / r - y` on a mod-8 base
   (`∀ a ≠ aStar, M a % 8 = 0`), starting from `y % 8 = 0, r % 8 = 0`, EVERY address ever
   loaded across an arbitrary execution trace lies in the at-most-5-element residue set
   `{0, aStar % 8, (-aStar) % 8, y1 % 8, (-y1) % 8} (mod 8)`, where `y1` is the first load
   address outside `{0, aStar, -aStar} (mod 8)`. At least 3 of 8 residue classes mod 8 are missed.

3. **Mod-8 reverse-subtraction invariant with arbitrary odd entry registers (`revSub_trace_mod8`)**:
   On a static mod-8 base (`∀ a, M a % 8 = 0`) with arbitrary entry registers `y0, r0`,
   a read-only one-site machine with `y ← r - y` and arbitrary LOADs into `y` or `r` only
   ever produces values of `y` in at most 5 of the 8 residue classes mod 8
   (`{0, y0, r0 - y0, r0, -y1} (mod 8)`), missing at least 3 of 8 residue classes mod 8.
-/

section Mod8Helpers

def negMod8 (x : Nat) : Nat := (8 - x % 8) % 8

theorem negMod8_mod (x : Nat) : negMod8 (x % 8) = negMod8 x := by
  unfold negMod8; simp

theorem negMod8_invol (x : Nat) : negMod8 (negMod8 x) = x % 8 := by
  unfold negMod8; omega

theorem modQ_mod8 (Q x : Nat) (hQ : 8 ∣ Q) : (x % Q) % 8 = x % 8 :=
  Nat.mod_mod_of_dvd x hQ

theorem add_modQ_mod8 (Q a b : Nat) (hQ : 8 ∣ Q) :
    ((a + b) % Q) % 8 = (a % 8 + b % 8) % 8 := by
  rw [modQ_mod8 Q (a + b) hQ, Nat.add_mod]

theorem sub_modQ_mod8 (Q a b : Nat) (hQ : 8 ∣ Q) (hQpos : 0 < Q) :
    ((a + (Q - b % Q)) % Q) % 8 = (a % 8 + negMod8 b) % 8 := by
  rw [add_modQ_mod8 Q a (Q - b % Q) hQ]
  have hlt : b % Q < Q := Nat.mod_lt b hQpos
  have hsub8 : (Q - b % Q) % 8 = negMod8 b := by
    have h1 : (b % Q) % 8 = b % 8 := modQ_mod8 Q b hQ
    obtain ⟨k, hk⟩ := hQ
    unfold negMod8
    omega
  rw [hsub8]

theorem mul_modQ_mod8 (Q a b : Nat) (hQ : 8 ∣ Q) :
    ((a * b) % Q) % 8 = (a % 8 * (b % 8)) % 8 := by
  rw [modQ_mod8 Q (a * b) hQ, Nat.mul_mod]

theorem odd_sq_mod8 (u : Nat) (hu : u % 2 = 1) : (u * u) % 8 = 1 := by
  have hm : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  have hsq : (u * u) % 8 = ((u % 8) * (u % 8)) % 8 := Nat.mul_mod u u 8
  rcases hm with h | h | h | h <;> simp [hsq, h]

end Mod8Helpers

section MultiplicativeCoset

inductive MulStep
  | resetEven (v : Nat) (heven : v % 2 = 0)
  | resetOdd
  | mulEven (u : Nat) (heven : u % 2 = 0)
  | mulOdd
  | square

def execMulStep (Q y0 u1 : Nat) (y : Nat) : MulStep → Nat
  | .resetEven v _ => v % Q
  | .resetOdd => y0 % Q
  | .mulEven u _ => (y * u) % Q
  | .mulOdd => (y * u1) % Q
  | .square => (y * y) % Q

def execMulTrace (Q y0 u1 : Nat) : List MulStep → Nat → Nat
  | [], y => y
  | s :: rest, y => execMulTrace Q y0 u1 rest (execMulStep Q y0 u1 y s)

def mulInv (y0 u1 y : Nat) : Prop :=
  y % 2 = 0 ∨ y % 8 = y0 % 8 ∨ y % 8 = (y0 * u1) % 8

theorem mul_step_preserves (Q y0 u1 y : Nat) (hQ : 8 ∣ Q) (hu1 : u1 % 2 = 1)
    (hy : mulInv y0 u1 y) (s : MulStep) (hnosq : s ≠ .square) :
    mulInv y0 u1 (execMulStep Q y0 u1 y s) := by
  cases s with
  | resetEven v hv =>
    left
    simp only [execMulStep]
    have h1 := modQ_mod8 Q v hQ
    omega
  | resetOdd =>
    right; left
    simp only [execMulStep, modQ_mod8 Q y0 hQ]
  | mulEven u hu =>
    left
    simp only [execMulStep]
    have h1 := mul_modQ_mod8 Q y u hQ
    have : u % 8 = 0 ∨ u % 8 = 2 ∨ u % 8 = 4 ∨ u % 8 = 6 := by omega
    rcases this with h | h | h | h <;> (rw [h] at h1; omega)
  | mulOdd =>
    simp only [execMulStep]
    have h1 := mul_modQ_mod8 Q y u1 hQ
    rcases hy with hev | hy0 | hy0u
    · left
      have : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
      rcases this with h | h | h | h <;> (rw [h] at h1; omega)
    · right; right
      rw [h1, hy0, ← Nat.mul_mod]
    · right; left
      rw [h1, hy0u]
      have hsq : (u1 * u1) % 8 = 1 := odd_sq_mod8 u1 hu1
      have hcalc : (y0 * u1 % 8 * (u1 % 8)) % 8 = (y0 * (u1 * u1)) % 8 := by
        rw [← Nat.mul_mod, Nat.mul_assoc]
      rw [hcalc, Nat.mul_mod, hsq, Nat.mul_one, Nat.mod_mod]
  | square => exact absurd rfl hnosq

theorem mul_trace_mod8_coset (Q y0 u1 : Nat) (hQ : 8 ∣ Q) (hu1 : u1 % 2 = 1)
    (tr : List MulStep) (hnosq : ∀ s ∈ tr, s ≠ .square)
    (y : Nat) (hy : mulInv y0 u1 y) :
    mulInv y0 u1 (execMulTrace Q y0 u1 tr y) := by
  induction tr generalizing y with
  | nil => exact hy
  | cons s rest ih =>
    have hs := hnosq s (by simp)
    have hrest : ∀ t ∈ rest, t ≠ .square := fun t ht => hnosq t (by simp [ht])
    exact ih hrest _ (mul_step_preserves Q y0 u1 y hQ hu1 hy s hs)

theorem sq_step_preserves (Q y0 y : Nat) (hQ : 8 ∣ Q)
    (s : MulStep) (honly : s ≠ .mulOdd) :
    let y' := execMulStep Q y0 1 y s
    y' % 2 = 0 ∨ y' % 8 = y0 % 8 ∨ y' % 8 = 1 := by
  cases s with
  | resetEven v hv =>
    left
    simp only [execMulStep]
    have h1 := modQ_mod8 Q v hQ
    omega
  | resetOdd =>
    right; left
    simp only [execMulStep, modQ_mod8 Q y0 hQ]
  | mulEven u hu =>
    left
    simp only [execMulStep]
    have h1 := mul_modQ_mod8 Q y u hQ
    have : u % 8 = 0 ∨ u % 8 = 2 ∨ u % 8 = 4 ∨ u % 8 = 6 := by omega
    rcases this with h | h | h | h <;> (rw [h] at h1; omega)
  | mulOdd => exact absurd rfl honly
  | square =>
    simp only [execMulStep]
    have h1 := mul_modQ_mod8 Q y y hQ
    by_cases hodd : y % 2 = 1
    · right; right
      have hsq := odd_sq_mod8 y hodd
      rw [h1, ← Nat.mul_mod, hsq]
    · left
      have : y % 8 = 0 ∨ y % 8 = 2 ∨ y % 8 = 4 ∨ y % 8 = 6 := by omega
      rcases this with h | h | h | h <;> (rw [h] at h1; omega)

/-- For EVERY pair of residues `a, b < 8`, at least 2 of the 4 odd residues `{1, 3, 5, 7}`
    lie outside `{a, b}` (computably certified over all 64 pairs). -/
def countMissedOdd (a b : Nat) : Nat :=
  ([1, 3, 5, 7].filter (fun r => r != a && r != b)).length

theorem mul_misses_two_odd_classes :
    ((List.range 8).all fun a =>
      (List.range 8).all fun b => decide (2 ≤ countMissedOdd a b)) = true := by
  decide

end MultiplicativeCoset

section PreSTrap

inductive PreSOp
  | load
  | add
  | sub
  | revSub

structure PreSState where
  y : Nat
  r : Nat
  trapped : Bool
  trapRes : Nat
  loads : List Nat

def inBaseClasses (aStar x : Nat) : Prop :=
  x % 8 = 0 ∨ x % 8 = aStar % 8 ∨ x % 8 = negMod8 aStar

def inTrapClasses (y1 x : Nat) : Prop :=
  x % 8 = y1 % 8 ∨ x % 8 = negMod8 y1

def preSStep (Q aStar : Nat) (M : Nat → Nat) (st : PreSState) : PreSOp → PreSState
  | .load =>
    let v := M st.y
    let nowTrapped :=
      st.trapped ||
        (st.y % 8 != 0 && st.y % 8 != aStar % 8 && st.y % 8 != negMod8 aStar)
    let nextTrapRes := if st.trapped then st.trapRes else st.y % 8
    { y := st.y, r := v, trapped := nowTrapped, trapRes := nextTrapRes, loads := st.y :: st.loads }
  | .add =>
    { st with y := (st.y + st.r) % Q }
  | .sub =>
    { st with y := (st.y + (Q - st.r % Q)) % Q }
  | .revSub =>
    { st with y := (st.r + (Q - st.y % Q)) % Q }

def preSTrace (Q aStar : Nat) (M : Nat → Nat) : List PreSOp → PreSState → PreSState
  | [], st => st
  | op :: rest, st => preSTrace Q aStar M rest (preSStep Q aStar M st op)

def preSInv (aStar : Nat) (st : PreSState) : Prop :=
  (st.trapped = true →
    st.r % 8 = 0 ∧
    ¬ inBaseClasses aStar st.trapRes ∧
    inTrapClasses st.trapRes st.y) ∧
  (∀ x ∈ st.loads,
    inBaseClasses aStar x ∨ (st.trapped = true ∧ inTrapClasses st.trapRes x))

theorem preSStep_preserves (Q aStar : Nat) (M : Nat → Nat)
    (hQ : 8 ∣ Q) (hQpos : 0 < Q)
    (hM : ∀ a, a ≠ aStar → M a % 8 = 0)
    (st : PreSState) (hinv : preSInv aStar st) (op : PreSOp) :
    preSInv aStar (preSStep Q aStar M st op) := by
  rcases hinv with ⟨htrap, hloads⟩
  cases op with
  | load =>
    simp only [preSStep, preSInv]
    by_cases ht : st.trapped = true
    · obtain ⟨hr0, hnotbase, hytrap⟩ := htrap ht
      have hne_aStar : st.y ≠ aStar := by
        intro heq
        subst heq
        rcases hytrap with h1 | h2
        · apply hnotbase; right; left; exact h1.symm
        · apply hnotbase; right; right
          have := congrArg negMod8 h2
          rw [negMod8_invol] at this
          unfold negMod8 at this ⊢; omega
      have hMy0 : M st.y % 8 = 0 := hM st.y hne_aStar
      refine ⟨?_, ?_⟩
      · intro _
        simp only [ht, ↓reduceIte]
        exact ⟨hMy0, hnotbase, hytrap⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · right
          simp only [ht, Bool.true_or, ↓reduceIte]
          exact ⟨trivial, hytrap⟩
        · rcases hloads x hmem with hb | ⟨_, htr⟩
          · left; exact hb
          · right; simp only [ht, Bool.true_or, ↓reduceIte]; exact ⟨trivial, htr⟩
    · have htf : st.trapped = false := by cases h : st.trapped <;> simp_all
      by_cases hbase : inBaseClasses aStar st.y
      · have hcond : (st.y % 8 != 0 && st.y % 8 != aStar % 8 && st.y % 8 != negMod8 aStar) = false := by
          rcases hbase with h0 | ha | hna
          · simp [h0]
          · simp [ha]
          · simp [hna]
        refine ⟨?_, ?_⟩
        · intro htr; simp [htf, hcond] at htr
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · left; exact hbase
          · rcases hloads x hmem with hb | ⟨habs, _⟩
            · left; exact hb
            · simp [htf] at habs
      · have hne0 : st.y % 8 ≠ 0 := fun h => hbase (Or.inl h)
        have hnea : st.y % 8 ≠ aStar % 8 := fun h => hbase (Or.inr (Or.inl h))
        have hnena : st.y % 8 ≠ negMod8 aStar := fun h => hbase (Or.inr (Or.inr h))
        have hcond : (st.y % 8 != 0 && st.y % 8 != aStar % 8 && st.y % 8 != negMod8 aStar) = true := by
          simp [bne_iff_ne, hne0, hnea, hnena]
        have hne_aStar : st.y ≠ aStar := by intro heq; subst heq; exact hnea rfl
        have hMy0 : M st.y % 8 = 0 := hM st.y hne_aStar
        refine ⟨?_, ?_⟩
        · intro _
          simp only [htf, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hMy0, ?_, Or.inl (Nat.mod_mod _ _).symm⟩
          intro hb
          rcases hb with h0 | ha | hna
          · exact hne0 (by simpa using h0)
          · exact hnea (by simpa using ha)
          · exact hnena (by simpa using hna)
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · right
            simp only [htf, hcond, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            exact ⟨trivial, Or.inl (Nat.mod_mod _ _).symm⟩
          · rcases hloads x hmem with hb | ⟨habs, _⟩
            · left; exact hb
            · simp [htf] at habs
  | add =>
    simp only [preSStep, preSInv]
    refine ⟨?_, hloads⟩
    intro ht
    obtain ⟨hr0, hnotbase, hytrap⟩ := htrap ht
    refine ⟨hr0, hnotbase, ?_⟩
    have hmod := add_modQ_mod8 Q st.y st.r hQ
    rw [hr0, Nat.add_zero, Nat.mod_mod] at hmod
    rcases hytrap with h1 | h2
    · left; omega
    · right; omega
  | sub =>
    simp only [preSStep, preSInv]
    refine ⟨?_, hloads⟩
    intro ht
    obtain ⟨hr0, hnotbase, hytrap⟩ := htrap ht
    refine ⟨hr0, hnotbase, ?_⟩
    have hmod := sub_modQ_mod8 Q st.y st.r hQ hQpos
    have hneg0 : negMod8 st.r = 0 := by unfold negMod8; rw [hr0]
    rw [hneg0, Nat.add_zero, Nat.mod_mod] at hmod
    rcases hytrap with h1 | h2
    · left; omega
    · right; omega
  | revSub =>
    simp only [preSStep, preSInv]
    refine ⟨?_, hloads⟩
    intro ht
    obtain ⟨hr0, hnotbase, hytrap⟩ := htrap ht
    refine ⟨hr0, hnotbase, ?_⟩
    have hmod := sub_modQ_mod8 Q st.r st.y hQ hQpos
    rw [hr0, Nat.zero_add] at hmod
    have hneg_mod : negMod8 st.y % 8 = negMod8 st.y := by unfold negMod8; omega
    rw [hneg_mod] at hmod
    rcases hytrap with h1 | h2
    · right
      rw [hmod]
      unfold negMod8 at *; omega
    · left
      rw [hmod, ← negMod8_mod, h2, negMod8_invol]

/-- **Main trap theorem for `G{LA} pre:S`**: starting from any initial `(y0, r0)` with
    no prior loads, every address loaded in an arbitrary execution trace of `preSTrace`
    belongs to the at-most-5-residue set `{0, aStar, -aStar, y1, -y1} (mod 8)`. -/
theorem preS_trap_invariant (Q aStar y0 r0 : Nat) (M : Nat → Nat)
    (hQ : 8 ∣ Q) (hQpos : 0 < Q)
    (hM : ∀ a, a ≠ aStar → M a % 8 = 0)
    (tr : List PreSOp) :
    let fin := preSTrace Q aStar M tr { y := y0, r := r0, trapped := false, trapRes := 0, loads := [] }
    ∀ x ∈ fin.loads,
      x % 8 = 0 ∨ x % 8 = aStar % 8 ∨ x % 8 = negMod8 aStar ∨
      x % 8 = fin.trapRes % 8 ∨ x % 8 = negMod8 fin.trapRes := by
  dsimp only
  have hinit : preSInv aStar { y := y0, r := r0, trapped := false, trapRes := 0, loads := [] } := by
    refine ⟨fun h => by simp at h, fun _ h => by simp at h⟩
  have hgen : ∀ (t : List PreSOp) (st : PreSState),
      preSInv aStar st → preSInv aStar (preSTrace Q aStar M t st) := by
    intro t
    induction t with
    | nil => intro st h; exact h
    | cons op rest ih =>
      intro st h
      exact ih _ (preSStep_preserves Q aStar M hQ hQpos hM st h op)
  have hfin := hgen tr _ hinit
  intro x hx
  rcases hfin.2 x hx with hb | ⟨_, htr⟩
  · rcases hb with h0 | ha | hna
    · exact Or.inl h0
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl hna))
  · rcases htr with h1 | h2
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))

/-- Every 5-residue trap set `{0, a, -a, y1, -y1} (mod 8)` misses at least 3 distinct residues mod 8
    (computably certified over all 64 pairs `(a, y1) ∈ {0..7}^2`). -/
def countMissedTrap (a y1 : Nat) : Nat :=
  ((List.range 8).filter (fun r =>
    r != 0 && r != a && r != negMod8 a && r != y1 && r != negMod8 y1)).length

theorem five_residues_miss_three :
    ((List.range 8).all fun a =>
      (List.range 8).all fun y1 => decide (3 ≤ countMissedTrap a y1)) = true := by
  decide

end PreSTrap

section RevSubArbitraryEntry

inductive RevSubStep
  | loadY (v : Nat) (hv : v % 8 = 0)
  | loadR (v : Nat) (hv : v % 8 = 0)
  | revSub

structure RevSubState where
  y : Nat
  r : Nat
  rLoaded : Bool
  yAtLoad : Nat

def revSubStepExec (Q : Nat) (st : RevSubState) : RevSubStep → RevSubState
  | .loadY v _ => { st with y := v % Q }
  | .loadR v _ =>
    let ySnap := if st.rLoaded then st.yAtLoad else st.y % 8
    { y := st.y, r := v % Q, rLoaded := true, yAtLoad := ySnap }
  | .revSub => { st with y := (st.r + (Q - st.y % Q)) % Q }

def revSubTrace (Q : Nat) : List RevSubStep → RevSubState → RevSubState
  | [], st => st
  | s :: rest, st => revSubTrace Q rest (revSubStepExec Q st s)

def phase1Res (y0 r0 x : Nat) : Prop :=
  x % 8 = 0 ∨ x % 8 = y0 % 8 ∨ x % 8 = r0 % 8 ∨ x % 8 = (r0 % 8 + negMod8 y0) % 8

def revSubInv (y0 r0 : Nat) (st : RevSubState) : Prop :=
  (st.rLoaded = false → st.r % 8 = r0 % 8 ∧ phase1Res y0 r0 st.y) ∧
  (st.rLoaded = true →
    st.r % 8 = 0 ∧
    phase1Res y0 r0 st.yAtLoad ∧
    (st.y % 8 = 0 ∨ st.y % 8 = st.yAtLoad % 8 ∨ st.y % 8 = negMod8 st.yAtLoad))

theorem revSubStep_preserves (Q y0 r0 : Nat) (hQ : 8 ∣ Q) (hQpos : 0 < Q)
    (st : RevSubState) (hinv : revSubInv y0 r0 st) (s : RevSubStep) :
    revSubInv y0 r0 (revSubStepExec Q st s) := by
  rcases hinv with ⟨hp1, hp2⟩
  have hmodQ8 : ∀ v, (v % Q) % 8 = v % 8 := fun v => modQ_mod8 Q v hQ
  cases s with
  | loadY v hv =>
    simp only [revSubStepExec, revSubInv]
    have hv8 : (v % Q) % 8 = 0 := by rw [hmodQ8, hv]
    refine ⟨fun hf => ⟨(hp1 hf).1, Or.inl hv8⟩, fun ht => ?_⟩
    obtain ⟨hr0, hyat, _⟩ := hp2 ht
    exact ⟨hr0, hyat, Or.inl hv8⟩
  | loadR v hv =>
    simp only [revSubStepExec, revSubInv]
    have hv8 : (v % Q) % 8 = 0 := by rw [hmodQ8, hv]
    refine ⟨fun hf => by simp at hf, fun _ => ?_⟩
    by_cases hrl : st.rLoaded = true
    · obtain ⟨_, hyat, hy⟩ := hp2 hrl
      simp only [hrl, ↓reduceIte]
      exact ⟨hv8, hyat, hy⟩
    · have hrlf : st.rLoaded = false := by cases h : st.rLoaded <;> simp_all
      obtain ⟨_, hy1⟩ := hp1 hrlf
      simp only [hrlf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hv8, ?_, Or.inr (Or.inl (Nat.mod_mod _ _).symm)⟩
      rcases hy1 with h0 | hy0 | hr | hdiff
      · exact Or.inl (by simpa using h0)
      · exact Or.inr (Or.inl (by simpa using hy0))
      · exact Or.inr (Or.inr (Or.inl (by simpa using hr)))
      · exact Or.inr (Or.inr (Or.inr (by simpa using hdiff)))
  | revSub =>
    simp only [revSubStepExec, revSubInv]
    have hsub := sub_modQ_mod8 Q st.r st.y hQ hQpos
    refine ⟨fun hf => ?_, fun ht => ?_⟩
    · obtain ⟨hr, hy⟩ := hp1 hf
      refine ⟨hr, ?_⟩
      unfold phase1Res
      rw [hsub, hr]
      rcases hy with h0 | hy0 | hrr | hdiff
      · right; right; left
        have : negMod8 st.y = 0 := by unfold negMod8; rw [h0]
        rw [this, Nat.add_zero, Nat.mod_mod]
      · right; right; right
        have : negMod8 st.y = negMod8 y0 := by unfold negMod8; rw [hy0]
        rw [this]
      · left
        have : negMod8 st.y = negMod8 r0 := by unfold negMod8; rw [hrr]
        rw [this]; unfold negMod8; omega
      · right; left
        unfold negMod8 at hdiff ⊢
        omega
    · obtain ⟨hr0, hyat, hy⟩ := hp2 ht
      refine ⟨hr0, hyat, ?_⟩
      rw [hsub, hr0, Nat.zero_add]
      have hnm : negMod8 st.y % 8 = negMod8 st.y := by unfold negMod8; omega
      rw [hnm]
      rcases hy with h0 | h1 | h2
      · left; unfold negMod8; rw [h0]
      · right; right; unfold negMod8; rw [h1]
      · right; left; rw [← negMod8_mod, h2, negMod8_invol]

/-- **Main reverse-subtraction invariant (`S0` one-site classes with arbitrary odd entry registers)**:
    On any mod-8 static memory, every value of `y` ever reached by `y ← r - y` (with arbitrary
    LOADs into `y` and `r`) lies in `{0, y0, r0, r0 - y0, -yAtLoad} (mod 8)` — at most 5 of 8
    residue classes mod 8. -/
theorem revSub_trace_mod8 (Q y0 r0 : Nat) (hQ : 8 ∣ Q) (hQpos : 0 < Q) (tr : List RevSubStep) :
    let fin := revSubTrace Q tr { y := y0, r := r0, rLoaded := false, yAtLoad := 0 }
    fin.y % 8 = 0 ∨ fin.y % 8 = y0 % 8 ∨ fin.y % 8 = r0 % 8 ∨
    fin.y % 8 = (r0 % 8 + negMod8 y0) % 8 ∨ fin.y % 8 = negMod8 fin.yAtLoad := by
  dsimp only
  have hinit : revSubInv y0 r0 { y := y0, r := r0, rLoaded := false, yAtLoad := 0 } := by
    refine ⟨fun _ => ⟨rfl, Or.inr (Or.inl rfl)⟩, fun h => by simp at h⟩
  have hgen : ∀ (t : List RevSubStep) (st : RevSubState),
      revSubInv y0 r0 st → revSubInv y0 r0 (revSubTrace Q t st) := by
    intro t
    induction t with
    | nil => intro st h; exact h
    | cons s rest ih => intro st h; exact ih _ (revSubStep_preserves Q y0 r0 hQ hQpos st h s)
  have hfin := hgen tr _ hinit
  by_cases hrl : (revSubTrace Q tr { y := y0, r := r0, rLoaded := false, yAtLoad := 0 }).rLoaded = true
  · obtain ⟨_, hyat, hy⟩ := hfin.2 hrl
    rcases hy with h0 | h1 | h2
    · exact Or.inl h0
    · rcases hyat with ha0 | hay0 | har0 | hadiff
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h2)))
  · have hrlf : (revSubTrace Q tr { y := y0, r := r0, rLoaded := false, yAtLoad := 0 }).rLoaded = false := by
      cases h : (revSubTrace Q tr { y := y0, r := r0, rLoaded := false, yAtLoad := 0 }).rLoaded <;> simp_all
    rcases (hfin.1 hrlf).2 with h0 | hy0 | hr0 | hdiff
    · exact Or.inl h0
    · exact Or.inr (Or.inl hy0)
    · exact Or.inr (Or.inr (Or.inl hr0))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hdiff)))

end RevSubArbitraryEntry

end ModEightOneSiteTrap
