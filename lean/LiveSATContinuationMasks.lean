import Std

namespace LiveSATContinuationMasks

/-- On a disabled core the two designated offsets also reject. -/
def Rejects {v : Nat} (a b x y : BitVec v) (core : Bool) : Prop :=
  y = x ∨ (core = false ∧ (y = x ^^^ a ∨ y = x ^^^ b))

theorem diagonal {v : Nat} (a b x : BitVec v) (core : Bool) :
    Rejects a b x x core := Or.inl rfl

/-- The fourth corner of the XOR square lies outside the three rejecting
    offsets even if the core is disabled. -/
private theorem fourth_corner {v : Nat} (a b x : BitVec v)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (core : Bool) :
    ¬ Rejects a b x (x ^^^ (a ^^^ b)) core := by
  have h0 : a ^^^ b ≠ 0 := fun h => hab (BitVec.xor_eq_zero_iff.mp h)
  have h1 : a ^^^ b ≠ a := by
    intro h
    exact hb ((BitVec.xor_right_inj a).mp (by simpa using h))
  have h2 : a ^^^ b ≠ b := by
    intro h
    exact ha ((BitVec.xor_left_inj b).mp (by simpa using h))
  rintro (h | ⟨_, h | h⟩)
  · exact h0 ((BitVec.xor_right_inj x).mp (by simpa using h))
  · exact h1 ((BitVec.xor_right_inj x).mp h)
  · exact h2 ((BitVec.xor_right_inj x).mp h)

/-- A rejecting rectangle contains at most two distinct diagonal labels.
    Three diagonal labels in the same rectangle must agree somewhere. -/
theorem three_diagonal_labels {v : Nat} (a b x z t : BitVec v)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (core : Bool)
    (xz : Rejects a b x z core) (xt : Rejects a b x t core)
    (zt : Rejects a b z t core) (tz : Rejects a b t z core) :
    x = z ∨ x = t ∨ z = t := by
  have cross : ¬ Rejects a b (x ^^^ a) (x ^^^ b) core := by
    have shift : (x ^^^ a) ^^^ (a ^^^ b) = x ^^^ b := by
      rw [BitVec.xor_assoc x a, ← BitVec.xor_assoc a a b]
      simp
    simpa [shift] using fourth_corner a b (x ^^^ a) ha hb hab core
  rcases xz with eq | ⟨_, za | zb⟩
  · exact Or.inl eq.symm
  · rcases xt with eq | ⟨_, ta | tb⟩
    · exact Or.inr (Or.inl eq.symm)
    · exact Or.inr (Or.inr (za.trans ta.symm))
    · exact (cross (za ▸ tb ▸ zt)).elim
  · rcases xt with eq | ⟨_, ta | tb⟩
    · exact Or.inr (Or.inl eq.symm)
    · exact (cross (ta ▸ zb ▸ tz)).elim
    · exact Or.inr (Or.inr (zb.trans tb.symm))

/-- Different left banks have different right-bank residuals for either
    truth value of the independent SAT core. -/
theorem residual_injective {v : Nat} (a b x z : BitVec v)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (core : Bool)
    (same : ∀ y, Rejects a b x y core ↔ Rejects a b z y core) :
    x = z := by
  have covers := (same z).mpr (diagonal a b z core)
  rcases covers with h | ⟨off, h | h⟩
  · exact h.symm
  · have inside : Rejects a b z (x ^^^ (a ^^^ b)) core :=
      Or.inr ⟨off, Or.inr (by rw [h, BitVec.xor_assoc])⟩
    exact (fourth_corner a b x ha hb hab core ((same _).mpr inside)).elim
  · have inside : Rejects a b z (x ^^^ (a ^^^ b)) core :=
      Or.inr ⟨off, Or.inl (by rw [h, BitVec.xor_assoc, BitVec.xor_comm b a])⟩
    exact (fourth_corner a b x ha hb hab core ((same _).mpr inside)).elim

/-- An arbitrary saved summary sufficient with every legal continuation
    determines the original left bank, even with the core verdict supplied. -/
theorem sufficient_summary_injective {v : Nat} {State : Type}
    (a b : BitVec v) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (core : Bool)
    (save : BitVec v → State) (continueWith : State → BitVec v → Prop)
    (correct : ∀ x y, continueWith (save x) y ↔ Rejects a b x y core)
    {x z : BitVec v} (same : save x = save z) : x = z := by
  apply residual_injective a b x z ha hb hab core
  intro y
  rw [← correct x y, ← correct z y, same]

end LiveSATContinuationMasks
