import Std

namespace PivotalSignBudget

-- h names have two pivotal supporting rows, and every other variable needs a
-- slot in a nonpivotal row.  For a unique model, supports use distinct rows.
theorem name_slots (v p q h : Nat) (slots : v ≤ h + 3*q) (heads : 2*h ≤ p) :
    2*v ≤ p + 6*q := by omega

theorem unique_model (v m p b : Nat) (supports : v + b + 2 ≤ m)
    (pivots : p ≤ 2*b) : p ≤ 2*(m-v-2) := by omega

-- Nine guard pairs are divided into exact-size bodies and overfilled bodies.
-- A repair with one outsider in its body serves at most three exact-size pairs.
theorem three_banks (d e more repairs : Nat) (lo : 5 ≤ d) (hi : d ≤ 7)
    (pairs : e ≤ 9) (overfill : e ≤ more)
    (covered : (9-e)*(d-4) ≤ 3*repairs) :
    3*(d-4) ≤ more + repairs := by
  have choices : d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases choices with h | h | h <;> subst d <;> simp at covered ⊢ <;> omega

theorem outside_heads (d r : Nat) (ge : 1 ≤ r) (le : r ≤ d) :
    d ≤ r*(d+1-r) := by
  obtain ⟨k, hk⟩ : ∃ k, d = r+k := ⟨d-r, by omega⟩
  subst d
  have hh : r+k+1-r = k+1 := by omega
  rw [hh, Nat.mul_add, Nat.mul_one]
  have H := Nat.mul_le_mul_right k ge
  simp only [Nat.one_mul] at H
  omega

end PivotalSignBudget
