import Std

namespace PublicPredictionMistakes

/-- Histories are in reverse order so the latest bit takes one list cell. -/
abbrev Predictor := List Bool → Bool

def corrections (p : Predictor) (past : List Bool) : List Bool → List Bool
  | [] => []
  | bit :: tail => (bit != p past) :: corrections p (bit :: past) tail

def restore (p : Predictor) (past : List Bool) : List Bool → List Bool
  | [] => []
  | wrong :: tail =>
    let bit := if wrong then !(p past) else p past
    bit :: restore p (bit :: past) tail

theorem restore_corrections (p : Predictor) (past xs : List Bool) :
    restore p past (corrections p past xs) = xs := by
  induction xs generalizing past with
  | nil => rfl
  | cons b xs ih =>
    have step : (if (b != p past) = true then !(p past) else p past) = b := by
      cases b <;> cases h : p past <;> simp [h]
    simp only [corrections, restore]
    rw [step, ih]

/-- Number of candidate length-n transcripts under an adaptive rule, explored
    by following both legal continuations when the error budget permits it. -/
def paths (p : Predictor) (past : List Bool) : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, 0 => paths p (p past :: past) n 0
  | n+1, h+1 =>
    paths p (p past :: past) n (h+1) + paths p ((!(p past)) :: past) n h

/-- Pascal recurrence for the number of length-n masks of weight at most h. -/
def ball : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, 0 => ball n 0
  | n+1, h+1 => ball n (h+1) + ball n h

theorem paths_eq_ball (p : Predictor) (past : List Bool) (n h : Nat) :
    paths p past n h = ball n h := by
  induction n generalizing past h with
  | zero => rfl
  | succ n ih => cases h <;> simp [paths, ball, ih]

/-- In a public slot schedule, one pulse in slot a distinguishes a from every
    other member of the alphabet, for any size of the alphabet. -/
theorem pulses_distinguish {q : Nat} (a b : Fin q) :
    (∀ slot : Fin q, decide (a = slot) = decide (b = slot)) ↔ a = b := by
  constructor
  · intro h
    have hit := h a
    simpa [eq_comm] using hit
  · rintro rfl
    simp

def majority (u v core : Bool) : Bool :=
  (u && v) || (u && core) || (v && core)

/-- At a disagreement the real core decides the verdict. Every possible state
    has a nonidentity two-bit change that makes both rails force its opposite. -/
theorem core_and_edit : ∀ u v core : Bool,
    (u ≠ v → majority u v core = core) ∧
    ∃ a b : Bool, (a || b) = true ∧
      (u ^^ a) = !(majority u v core) ∧
      (v ^^ b) = !(majority u v core) ∧
      majority (u ^^ a) (v ^^ b) core = !(majority u v core) := by decide

end PublicPredictionMistakes
