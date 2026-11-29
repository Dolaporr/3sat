import Std

namespace SignedRectangleTermination

/-- The sign of the pivot and the two unsigned other names, relative to its birth. -/
def birthRow : Fin 5 → Bool × (Fin 6 × Fin 6)
  | 0 => (true, (0, 1))
  | 1 => (true, (2, 3))
  | _ => (false, (4, 5))

/-- Two same-sign birth rows with distinct other-name pairs must be the two ports. -/
theorem onlyPorts :
    ∀ i j : Fin 5, (birthRow i).1 = (birthRow j).1 →
      (birthRow i).2 ≠ (birthRow j).2 →
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by decide

/-- A remaining budget of at least two live rows gives the sharp time bound. -/
theorem consumed (initial steps live : Nat)
    (budget : live + 2 * steps = initial) (lastPorts : 2 ≤ live) :
    2 * steps + 2 ≤ initial := by omega

/-- Merging s columns down to one attains the bound. -/
theorem sharp (s : Nat) (hs : 1 ≤ s) : 2 * (s - 1) + 2 = 2 * s := by omega

end SignedRectangleTermination
