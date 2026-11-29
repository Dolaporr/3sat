import Std

namespace DoubleParentPairFrontier

/-- A pair encountered r≥2 times covers at most r+2 unsigned names. -/
theorem activeNameBudget (r : Nat) (hr : 2 ≤ r) : r + 2 ≤ 4 * (r - 1) := by omega

/-- Decreasing an old duplicated pair once pays for a fresh duplicated pair. -/
theorem payFreshPair (r : Nat) (hr : 2 ≤ r) :
    (r - 1 - 1) + 1 ≤ r - 1 := by omega

/-- Identical parent rows also decrease the pair of the nonanchor with its common tail. -/
theorem payDuplicateTail (r : Nat) (hr : 2 ≤ r) :
    (r - 2 - 1) + 1 ≤ r - 1 := by omega

/-- Frontier bags have interval support if a missing name can enter only at its own birth. -/
theorem bagInterval (present : Nat → Prop) (birth : Nat)
    (born : ∀ i, present i → birth ≤ i)
    (step : ∀ i, present (i+1) → present i ∨ i+1 = birth)
    (i j k : Nat) (left : present i) (right : present k)
    (hij : i ≤ j) (hjk : j ≤ k) : present j := by
  have hb := born i left
  induction k with
  | zero =>
    have : j = 0 := by omega
    rwa [this]
  | succ k ih =>
    by_cases h : j = k+1
    · rwa [h]
    rcases step k right with prev | fresh
    · exact ih prev (by omega)
    · omega

/-- The two different exact kernels still project to the same relation on the outer literals. -/
theorem forkKernels (p a b c e : Bool) :
    (∃ y : Bool, (p || y || a) && (p || y || b) && (p || y || e) &&
      (p || !y || c) = true) ↔
    ((p || c || a) && (p || c || b) && (p || c || e) = true) := by
  cases p <;> cases a <;> cases b <;> cases c <;> cases e <;> decide

end DoubleParentPairFrontier
