import Std

namespace RangeFeedbackFirstError

/-- A state may include the complete indexed data and the controller's private memory.
    A record with no proposed value takes its exact value in both executions. -/
structure Decoder (S E V : Type) where
  actual : S → E → V
  proposed : S → E → Option V
  advance : S → E → V → S

def mismatch [DecidableEq V] (expected supplied : V) (tail : Option Nat) : Option Nat :=
  if supplied = expected then tail.map Nat.succ else some 0

def reference [DecidableEq V] (d : Decoder S E V) : S → List E → Option Nat
  | _, [] => none
  | s, e :: es =>
    let v := d.actual s e
    let supplied := (d.proposed s e).getD v
    mismatch v supplied (reference d (d.advance s e v) es)

def compiled (d : Decoder S E V) : S → List E → List (V × V)
  | _, [] => []
  | s, e :: es =>
    let v := d.actual s e
    let supplied := (d.proposed s e).getD v
    (v, supplied) :: compiled d (d.advance s e supplied) es

def firstWrong [DecidableEq V] : List (V × V) → Option Nat
  | [] => none
  | (v, a) :: es => mismatch v a (firstWrong es)

/-- The suffix can depend arbitrarily on erroneous supplied answers.
    The exact position of the first discrepancy still agrees. -/
theorem firstWrong_compiled [DecidableEq V] (d : Decoder S E V) (s : S) (es : List E) :
    firstWrong (compiled d s es) = reference d s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    by_cases h : (d.proposed s e).getD (d.actual s e) = d.actual s e
    · simp [firstWrong, compiled, reference, mismatch, h, ih]
    · simp [firstWrong, compiled, reference, mismatch, h]

end RangeFeedbackFirstError
