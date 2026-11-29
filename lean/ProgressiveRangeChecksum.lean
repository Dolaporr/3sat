import Std

namespace ProgressiveRangeChecksum

/-- A positive new weight is discernible after subtracting the known earlier contribution. -/
theorem thresholdBit (old w : Nat) (positive : 0 < w) (inside : Bool) :
    old < old + (if inside then w else 0) ↔ inside = true := by
  cases inside <;> simp [positive]

/-- Prefix answers distinguish the coordinate including either extreme of the domain. -/
theorem prefixSeparates (n x y : Nat) (hx : x ≤ n) (hy : y ≤ n)
    (same : ∀ t, t ≤ n → (x ≤ t ↔ y ≤ t)) : x = y := by
  exact Nat.le_antisymm ((same y hy).mpr (Nat.le_refl y))
    ((same x hx).mp (Nat.le_refl x))

/-- The initial segment, a deterministic recurrence, and prescribed exceptions determine the word. -/
theorem recurrenceReconstruction {α : Type} (d : Nat) (observed decoded : Nat → α)
    (initial : ∀ k, k < d → observed k = decoded k)
    (propagate : ∀ k, d ≤ k → (∀ j, j < k → observed j = decoded j) →
      observed k = decoded k) : ∀ k, observed k = decoded k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases base : k < d
    · exact initial k base
    · exact propagate k (by omega) ih

/-- Fixed-budget traces following k prescribed bit choices occupy 2^(b-k) padded paths. -/
theorem paddedPaths (b k : Nat) (h : k ≤ b) :
    2^k * 2^(b-k) = 2^b := by
  rw [← Nat.pow_add, Nat.add_sub_of_le h]

end ProgressiveRangeChecksum
