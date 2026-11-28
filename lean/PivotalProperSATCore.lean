import Std

namespace PivotalProperSATCore

/-- An entry 'true' releases this implication. -/
def chain : List Bool → Bool → Bool → Prop
  | [], a, b => a = b
  | cut :: tail, a, b =>
    ∃ z : Bool, (a = true → cut = false → z = true) ∧ chain tail z b

theorem constantPath (cuts : List Bool) (a : Bool) : chain cuts a a := by
  induction cuts with
  | nil => rfl
  | cons cut tail ih => exact ⟨a, fun h _ => h, ih⟩

theorem released (cuts : List Bool) : chain cuts true false ↔ true ∈ cuts := by
  induction cuts with
  | nil => simp [chain]
  | cons cut tail ih =>
    cases cut with
    | true =>
      simp only [List.mem_cons, true_or, iff_true]
      exact ⟨false, by simp, constantPath tail false⟩
    | false =>
      simp only [List.mem_cons, Bool.true_eq_false, false_or]
      constructor
      · rintro ⟨z,hz,rest⟩
        have hz' := hz rfl rfl
        subst z
        exact ih.mp rest
      · intro h
        exact ⟨true, by simp, ih.mpr h⟩

/-- 's' is the verdict of the enabled core, 'faults' marks contradictory filler clauses. -/
def hasModel (s : Prop) (cuts faults : List Bool) : Prop :=
  true ∉ faults ∧ ∃ e : Bool, chain cuts true e ∧ (e = true → s)

theorem verdict (s : Prop) (cuts faults : List Bool) :
    hasModel s cuts faults ↔ true ∉ faults ∧ (s ∨ true ∈ cuts) := by
  constructor
  · rintro ⟨hf,e,he,h⟩
    cases e with
    | true => exact ⟨hf, Or.inl (h rfl)⟩
    | false => exact ⟨hf, Or.inr ((released cuts).mp he)⟩
  · rintro ⟨hf,hs|hc⟩
    · exact ⟨hf,true,constantPath cuts true,fun _ => hs⟩
    · exact ⟨hf,false,(released cuts).mpr hc,by simp⟩

end PivotalProperSATCore
