import Std

namespace ProjectedWordProducts

/-- The low pieces may occupy arbitrary disjointly selected word positions.
Only their sum with the high piece matters to multiplication. -/
theorem expand (g h x y : Nat) :
    (g + x) * (h + y) = g*h + y*g + x*h + x*y := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm g y]
  omega

/-- All rows with the same high inputs and claimed high result act on the
same column vector. This version is the integer identity before reduction. -/
theorem productRow (g h j x y z : Int) :
    (g+x)*(h+y) - (j+z) = y*g + x*h + (g*h-j) + (x*y-z) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm g y]
  omega

/-- Packing and rebuilding a private page dictionary preserves every cell
whenever the new indices decode back to exactly the same high word. -/
theorem page_rebuild {Slot Word Bits : Type}
    (old new : Slot → Word) (renumber : Slot → Slot)
    (cells : List (Slot × Bits))
    (preserved : ∀ cell ∈ cells, new (renumber cell.1) = old cell.1) :
    (cells.map (fun c => (renumber c.1, c.2))).map (fun c => (new c.1, c.2)) =
    cells.map (fun c => (old c.1, c.2)) := by
  induction cells with
  | nil => rfl
  | cons cell rest ih =>
    have hc := preserved cell (by simp)
    have hr : ∀ c ∈ rest, new (renumber c.1) = old c.1 := by
      intro c hm
      exact preserved c (by simp [hm])
    simp [hc, ih hr]

end ProjectedWordProducts
