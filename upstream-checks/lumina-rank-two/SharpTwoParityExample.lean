import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

/-! The sharp zero-probe input for two modular sums and two axis parities. -/

namespace SharpTwoParityExample

/-- The four blocks are +e₁, -e₁, +e₂ and -e₂ respectively. -/
abbrev Sites (q : ℕ) := Fin 4 × Fin (2*q-1)

theorem number_of_pins (q : ℕ) : Fintype.card (Sites q) = 8*q-4 := by
  simp [Sites]
  omega

/-- A selector mask sends each block to the set of positions selected there. -/
abbrev Mask (q : ℕ) := Fin 4 → Finset (Fin (2*q-1))

def total {q : ℕ} (x : Mask q) (pos neg : Fin 4) : ℤ :=
  ((x pos).card : ℤ) - (x neg).card

def parityInput {q : ℕ} (x : Mask q) (pos neg : Fin 4) : ℤ :=
  ((x pos).card : ℤ) + (x neg).card

private theorem axis {q : ℕ} (odd_q : Odd q) (x : Mask q) (pos neg : Fin 4)
    (low : (q : ℤ) ∣ total x pos neg) (par : (2 : ℤ) ∣ parityInput x pos neg) :
    total x pos neg = 0 := by
  obtain ⟨j, hj⟩ := low
  obtain ⟨h, hh⟩ := par
  obtain ⟨k, hk⟩ := odd_q
  have qodd : (q : ℤ) = 2*(k : ℤ)+1 := by exact_mod_cast hk
  have hp : (x pos).card ≤ 2*q-1 := by simpa using (x pos).card_le_univ
  have hn : (x neg).card ≤ 2*q-1 := by simpa using (x neg).card_le_univ
  have lower : -2*(q : ℤ) < total x pos neg := by unfold total; omega
  have upper : total x pos neg < 2*(q : ℤ) := by unfold total; omega
  have qnonneg : 0 ≤ (q : ℤ) := by omega
  have jl : -2 < j := by
    by_contra! le
    have hmul := mul_le_mul_of_nonneg_left le qnonneg
    omega
  have ju : j < 2 := by
    by_contra! le
    have hmul := mul_le_mul_of_nonneg_left le qnonneg
    omega
  have jp : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  rcases jp with e|e|e <;> rw [e] at hj <;>
    simp only [mul_neg, mul_one, mul_zero] at hj <;>
    unfold parityInput at hh <;> unfold total at hj ⊢ <;> omega

/-- The all-zero answer class of the two low sums and the two independent
parities contains only satisfiable masks. No selector bits need be read there. -/
theorem exact_zero_on_summary_fiber {q : ℕ} (odd_q : Odd q) (x : Mask q)
    (low₁ : (q : ℤ) ∣ total x 0 1) (low₂ : (q : ℤ) ∣ total x 2 3)
    (even₁ : (2 : ℤ) ∣ parityInput x 0 1) (even₂ : (2 : ℤ) ∣ parityInput x 2 3) :
    total x 0 1 = 0 ∧ total x 2 3 = 0 :=
  ⟨axis odd_q x 0 1 low₁ even₁, axis odd_q x 2 3 low₂ even₂⟩

theorem high_sums_vanish {q : ℕ} (odd_q : Odd q) (x : Mask q)
    (low₁ : (q : ℤ) ∣ total x 0 1) (low₂ : (q : ℤ) ∣ total x 2 3)
    (even₁ : (2 : ℤ) ∣ parityInput x 0 1) (even₂ : (2 : ℤ) ∣ parityInput x 2 3) :
    (q : ℤ)^2 ∣ total x 0 1 ∧ (q : ℤ)^2 ∣ total x 2 3 := by
  obtain ⟨a,b⟩ := exact_zero_on_summary_fiber odd_q x low₁ low₂ even₁ even₂
  simp [a,b]

#print axioms high_sums_vanish
#print axioms number_of_pins

end SharpTwoParityExample
