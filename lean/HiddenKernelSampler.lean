import Std

namespace HiddenKernelSampler

abbrev Bits (n : Nat) := Fin n → Bool

def zero (n : Nat) : Bits n := fun _ => false

/-- Last coordinates after using the first column `Bu` in `[Bu | B]`. -/
def mix {n : Nat} (u x : Bits n) (t : Bool) : Bits n := fun i => x i ^^ (t && u i)

/-- The test allows every nonzero kernel vector with first coordinate zero.
    The hidden-core predicate applies when the first coordinate is one. -/
def accepts {n m : Nat} (B : Bits n → Bits m) (u : Bits n) (core : Bits n → Prop) : Prop :=
  ∃ t x, (t = true ∨ x ≠ zero n) ∧ B (mix u x t) = zero m ∧ (t = false ∨ core x)

theorem mix_false {n : Nat} (u x : Bits n) : mix u x false = x := by
  funext i
  simp [mix]

theorem mix_true_zero {n : Nat} (u x : Bits n) : mix u x true = zero n ↔ x = u := by
  constructor
  · intro h
    funext i
    have hbit := congrFun h i
    cases hx : x i <;> cases hu : u i <;> simp_all [mix, zero]
  · rintro rfl
    funext i
    simp [mix, zero]

theorem full_columns {n m : Nat} (B : Bits n → Bits m) (u : Bits n) (core : Bits n → Prop)
    (faithful : ∀ v, B v = zero m ↔ v = zero n) : accepts B u core ↔ core u := by
  constructor
  · rintro ⟨t, x, hn, hb, hc⟩
    have hzero := (faithful _).mp hb
    cases t with
    | false =>
      rw [mix_false] at hzero
      simp_all
    | true =>
      have eq := (mix_true_zero u x).mp hzero
      simp_all
  · intro h
    exact ⟨true, u, Or.inl rfl, (faithful _).mpr ((mix_true_zero u u).mpr rfl), Or.inr h⟩

theorem deficient_columns {n m : Nat} (B : Bits n → Bits m) (u : Bits n) (core : Bits n → Prop)
    (witness : ∃ v, v ≠ zero n ∧ B v = zero m) : accepts B u core := by
  obtain ⟨v, hv, hb⟩ := witness
  exact ⟨false, v, Or.inr hv, by rwa [mix_false], Or.inl rfl⟩

end HiddenKernelSampler
