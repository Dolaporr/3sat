import Std

namespace MatchedClauseSupport

structure Graph (α : Type) where
  free : α → Prop
  pos : α → α → Prop
  neg : α → α → Prop

def Covered (g : Graph α) (blocked flip : α → Prop) : Prop :=
  (∀ i, flip i → ¬blocked i) ∧
  ∀ i, flip i → g.free i ∨ (∃ j, g.pos i j ∧ flip j) ∨ (∃ b, g.neg i b ∧ blocked b)

def viable (g : Graph α) (blocked : α → Prop) (i : α) : Prop :=
  ∃ flip, Covered g blocked flip ∧ flip i

theorem greatest_covered (g : Graph α) (blocked : α → Prop) :
    Covered g blocked (viable g blocked) := by
  constructor
  · intro i hi
    obtain ⟨flip, hf, hx⟩ := hi
    exact hf.1 i hx
  · intro i hi
    obtain ⟨flip, hf, hx⟩ := hi
    rcases hf.2 i hx with hfree | ⟨j, hpos, hj⟩ | hneg
    · exact Or.inl hfree
    · exact Or.inr (Or.inl ⟨j, hpos, flip, hf, hj⟩)
    · exact Or.inr (Or.inr hneg)

theorem fulfills_matched_rows (g : Graph α) (blocked flip : α → Prop)
    (h : Covered g blocked flip) (i : α) :
    ¬ flip i ∨ g.free i ∨ (∃ j, g.pos i j ∧ flip j) ∨ (∃ j, g.neg i j ∧ ¬flip j) := by
  classical
  by_cases hi : flip i
  · apply Or.inr
    rcases h.2 i hi with hf | hp | ⟨b, he, hb⟩
    · exact Or.inl hf
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr ⟨b, he, fun hfb => h.1 b hfb hb⟩)
  · exact Or.inl hi

theorem simultaneous (g : Graph α) (blocked roots : α → Prop)
    (h : ∀ s, roots s → ∃ flip, Covered g blocked flip ∧ flip s) :
    ∃ X, Covered g blocked X ∧ ∀ s, roots s → X s :=
  ⟨viable g blocked, greatest_covered g blocked, h⟩

end MatchedClauseSupport
