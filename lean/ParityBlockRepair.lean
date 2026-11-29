import Std

namespace ParityBlockRepair

/-- Two ternary equations with the same first two variables give this edge label. -/
theorem collision (a b x y : Bool) :
    (((a ^^ b) ^^ x) ^^ ((a ^^ b) ^^ y)) = (x ^^ y) := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

def pathLabels (start : Bool) : List Bool → List Bool
  | [] => []
  | next :: rest => (start ^^ next) :: pathLabels next rest

theorem path_offset (start : Bool) (values : List Bool) :
    (pathLabels start values).foldl Bool.xor start = values.getLastD start := by
  induction values generalizing start with
  | nil => rfl
  | cons next rest ih =>
    have cancel : (start ^^ (start ^^ next)) = next := by
      cases start <;> cases next <;> decide
    simp only [pathLabels, List.foldl_cons, cancel, ih]
    cases rest <;> rfl

theorem count_both (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [List.count_cons] <;> omega

/-- Even arbitrary votes on every corrupted block cannot change the relative bit. -/
theorem repair (votes : List Bool) (target : Bool) (h : Nat)
    (size : votes.length = 2*h+1) (errors : votes.count (!target) ≤ h) :
    decide (votes.count false < votes.count true) = target := by
  have both := count_both votes
  cases target
  · simp at errors
    apply decide_eq_false
    omega
  · simp at errors
    apply decide_eq_true
    omega

end ParityBlockRepair
