import Std

/-! Two guarded monotone chains for exact bitwise AND with one even row. -/
namespace OneDefectAndBanks

def edge (a b : Bool) : Bool := !a || b

/-- The clause has literal truths `!a,b,false`; an even row has parity zero. -/
theorem even_row_iff_switch (a b : Bool) :
    (!((!a ^^ b) ^^ false)) = (a ^^ b) := by cases a <;> cases b <;> decide

def legalChain (start : Bool) : List Bool → Prop
  | [] => True
  | next :: tail => edge start next = true ∧ legalChain next tail

def switches (start : Bool) : List Bool → List Bool
  | [] => []
  | next :: tail => (start ^^ next) :: switches next tail

def lastFrom (start : Bool) : List Bool → Bool
  | [] => start
  | next :: tail => lastFrom next tail

def replay (start : Bool) : List Bool → List Bool
  | [] => []
  | m :: tail => (start ^^ m) :: replay (start ^^ m) tail

/-- Every state sequence is recovered from its initial bit and its switch bits. -/
theorem replay_switches (start : Bool) (states : List Bool) :
    replay start (switches start states) = states := by
  induction states generalizing start with
  | nil => rfl
  | cons v rest ih =>
    have cancel : (start ^^ (start ^^ v)) = v := by cases start <;> cases v <;> decide
    simp [switches, replay, cancel, ih]

theorem switches_replay (start : Bool) (marks : List Bool) :
    switches start (replay start marks) = marks := by
  induction marks generalizing start with
  | nil => rfl
  | cons m rest ih =>
    have cancel : (start ^^ (start ^^ m)) = m := by cases start <;> cases m <;> decide
    simp [switches, replay, cancel, ih]

/-- This is the telescoping count on all satisfying assignments of a chain. -/
theorem count_switches (start : Bool) (states : List Bool) (h : legalChain start states) :
    (switches start states).count true + start.toNat = (lastFrom start states).toNat := by
  induction states generalizing start with
  | nil => simp [switches, lastFrom]
  | cons v rest ih =>
    obtain ⟨hedge, tail⟩ := h
    have htotal := ih v tail
    cases start <;> cases v <;> simp_all [edge, switches, lastFrom, List.count_cons] <;> omega

/-- Conversely, every admissible switch mask gives an actual monotone chain. -/
theorem legal_replay (start : Bool) (marks : List Bool) :
    legalChain start (replay start marks) ↔ marks.count true + start.toNat ≤ 1 := by
  induction marks generalizing start with
  | nil => cases start <;> simp [legalChain, replay]
  | cons m rest ih =>
    cases start <;> cases m <;>
      simp [replay, legalChain, edge, ih, List.count_cons] <;> omega

def start0 (z : Bool) := z
def end0 (a z : Bool) := z ^^ !a
def start1 (b z : Bool) := z ^^ b
def end1 (a b z : Bool) := (z ^^ b) ^^ a

/-- The marked bank starts at zero and ends at one precisely on AND triples. -/
theorem bank_guards (a b z : Bool) :
    (edge (start0 z) (end0 a z) = true ∧
     edge (start1 b z) (end1 a b z) = true) ↔ z = (a && b) := by
  cases a <;> cases b <;> cases z <;> decide

/-- Every legal pair of chains with the stated endpoints satisfies AND
    and has exactly one even clause in the two banks together. -/
theorem all_models (a b z : Bool) (left right : List Bool)
    (leftOK : legalChain (start0 z) left) (rightOK : legalChain (start1 b z) right)
    (leftEnd : lastFrom (start0 z) left = end0 a z)
    (rightEnd : lastFrom (start1 b z) right = end1 a b z) :
    z = (a && b) ∧
      (switches (start0 z) left).count true + (switches (start1 b z) right).count true = 1 := by
  have hl := count_switches _ _ leftOK
  have hr := count_switches _ _ rightOK
  rw [leftEnd] at hl
  rw [rightEnd] at hr
  cases a <;> cases b <;> cases z <;>
    simp_all [start0, end0, start1, end1] <;> omega

def oneHot (before after : Nat) : List Bool :=
  List.replicate before false ++ true :: List.replicate after false

theorem count_oneHot (before after : Nat) : (oneHot before after).count true = 1 := by
  simp [oneHot, List.count_cons, List.count_replicate]

/-- The chosen switch can be anywhere in the active bank. The other bank
    takes zero switches, and the resulting endpoints have the required values. -/
theorem realize (a b : Bool) (before after : Nat) :
    let z := a && b
    let one := oneHot before after
    let zero := List.replicate (before + 1 + after) false
    let ml := if a then zero else one
    let mr := if a then one else zero
    let left := replay (start0 z) ml
    let right := replay (start1 b z) mr
    legalChain (start0 z) left ∧ legalChain (start1 b z) right ∧
      lastFrom (start0 z) left = end0 a z ∧
      lastFrom (start1 b z) right = end1 a b z ∧
      switches (start0 z) left = ml ∧ switches (start1 b z) right = mr := by
  dsimp only
  have forward (start : Bool) (marks : List Bool) (h : marks.count true + start.toNat ≤ 1) :
      (lastFrom start (replay start marks)).toNat = marks.count true + start.toNat := by
    have good := count_switches start _ ((legal_replay _ _).mpr h)
    rw [switches_replay] at good
    exact good.symm
  have inj (x y : Bool) : x.toNat = y.toNat → x = y := by cases x <;> cases y <;> decide
  cases a <;> cases b <;>
    simp [start0, end0, start1, end1, switches_replay, legal_replay, count_oneHot,
      List.count_replicate] <;>
    (repeat' apply And.intro) <;>
    apply inj <;> rw [forward] <;> simp [count_oneHot, List.count_replicate]

/-- One coordinate of the affine readout from the switch mask. -/
def readout : List Bool → List Bool → Bool
  | mark :: marks, v :: values => (mark && v) ^^ readout marks values
  | _, _ => false

theorem readout_zero (values : List Bool) :
    readout (List.replicate values.length false) values = false := by
  induction values with
  | nil => rfl
  | cons v rest ih => simp [List.replicate_succ, readout, ih]

/-- All coordinates of the tuple at the chosen switch are recovered, by
    applying this Boolean statement to the corresponding column of the table. -/
theorem readout_oneHot (before after : List Bool) (chosen : Bool) :
    readout (oneHot before.length after.length) (before ++ chosen :: after) = chosen := by
  induction before with
  | nil => simp [oneHot, readout, readout_zero]
  | cons v rest ih =>
    change readout (false :: oneHot rest.length after.length) (v :: (rest ++ chosen :: after)) = chosen
    simp [readout, ih]

end OneDefectAndBanks
