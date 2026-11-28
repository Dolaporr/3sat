import Std

namespace HiddenScopeQueries

/-- Answers to the pattern-existence queries on each learned scope. -/
def occurs {ι σ π : Type} (scope : ι → σ) (forbid : ι → π) (s : σ) (b : π) : Prop :=
  ∃ j, scope j = s ∧ forbid j = b

/-- The final query preserves the satisfying assignment pointwise. -/
theorem same_assignment {ι σ π : Type} (scope : ι → σ) (forbid : ι → π)
    (frequent : σ → Prop) (bits : σ → π) :
    (∀ j, forbid j ≠ bits (scope j)) ↔
      (∀ s, frequent s → ¬occurs scope forbid s (bits s)) ∧
      (∀ j, ¬frequent (scope j) → forbid j ≠ bits (scope j)) := by
  classical
  constructor
  · intro h
    refine ⟨?_, fun j _ => h j⟩
    rintro s _ ⟨j, rfl, bad⟩
    exact h j bad
  · rintro ⟨h, h'⟩ j bad
    by_cases yes : frequent (scope j)
    · exact h (scope j) yes ⟨j, rfl, bad⟩
    · exact h' j yes bad

/-- A single witness of an oracle circuit, after the ordinary inputs are fixed.
The raw forbidden pattern is a stronger oracle reply than a one-bit clause test. -/
inductive ReadTree (ι π : Type) where
  | stop (answer : Bool)
  | read (index : ι) (next : π → ReadTree ι π)

def ReadTree.run {ι π : Type} (t : ReadTree ι π) (f : ι → π) : Bool :=
  match t with
  | .stop answer => answer
  | .read i next => (next (f i)).run f

def ReadTree.path {ι π : Type} (t : ReadTree ι π) (f : ι → π) : List ι :=
  match t with
  | .stop _ => []
  | .read i next => i :: (next (f i)).path f

theorem replay {ι π : Type} (t : ReadTree ι π) (f g : ι → π)
    (agree : ∀ i ∈ t.path f, f i = g i) : t.run f = t.run g := by
  induction t with
  | stop => rfl
  | read i next ih =>
    have head := agree i (by simp [ReadTree.path])
    simp only [ReadTree.run, ← head]
    apply ih
    intro j mem
    exact agree j (List.mem_cons_of_mem _ mem)

/-- If each position admits an opposite-verdict single edit, an accepting witness
of every sound positive query must have read *every* position. -/
theorem every_index_on_accept {ι π : Type} (t : ReadTree ι π) (f : ι → π)
    (yes : t.run f = true) (valid : (ι → π) → Prop)
    (sound : ∀ g, t.run g = true → valid g)
    (flip : ∀ i, ∃ g : ι → π, (∀ j, j ≠ i → f j = g j) ∧ ¬valid g) :
    ∀ i, i ∈ t.path f := by
  classical
  intro i
  apply Classical.byContradiction
  intro absent
  obtain ⟨g, elsewhere, fails⟩ := flip i
  have eq := replay t f g (by
    intro j mem
    exact elsewhere j (fun same => absent (same ▸ mem)))
  exact fails (sound g (eq ▸ yes))

end HiddenScopeQueries
