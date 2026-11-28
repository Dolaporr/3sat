import Std

namespace UnreadModularPins

/-- A node can probe any one selector, including indices chosen from earlier replies. -/
inductive Tree (ι : Type) where
  | halt (answer : Bool)
  | probe (index : ι) (onZero onOne : Tree ι)

variable {ι σ : Type}

def Tree.run : Tree ι → (ι → Bool) → Bool
  | .halt b, _ => b
  | .probe i z o, x => if x i then o.run x else z.run x

def Tree.path : Tree ι → (ι → Bool) → List ι
  | .halt _, _ => []
  | .probe i z o, x => i :: (if x i then o.path x else z.path x)

theorem replay (t : Tree ι) (x y : ι → Bool) (agree : ∀ i ∈ t.path x, x i = y i) :
    t.run x = t.run y := by
  induction t with
  | halt => rfl
  | probe i z o hz ho =>
    have head := agree i (by simp [Tree.path])
    cases hi : x i <;>
      simp [Tree.run, hi, ← head] <;>
      first
      | apply hz; intro j hj; exact agree j (by simp [Tree.path, hi, hj])
      | apply ho; intro j hj; exact agree j (by simp [Tree.path, hi, hj])

/-- All completion inputs that agree on the provided data and on the observed
coordinate values must pass if the reference input passes. -/
theorem transcript_certifies (summary : (ι → Bool) → σ) (trees : σ → Tree ι)
    (passes : (ι → Bool) → Prop) (correct : ∀ x, (trees (summary x)).run x = true ↔ passes x)
    (x : ι → Bool) (old : passes x) (y : ι → Bool)
    (agree : ∀ i ∈ (trees (summary x)).path x, x i = y i) (same : summary y = summary x) :
    passes y := by
  apply (correct y).mp
  rw [same, ← replay _ x y agree]
  exact (correct x).mpr old

end UnreadModularPins
