import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

namespace OneProbeSyndrome
open Finset

/-- For binary words a common probe position cannot distinguish two labels
and also have a value available to a third label. -/
theorem private_indices {Y J : Type*} [Fintype Y]
    (many : 3 ≤ Fintype.card Y) (probe : Y → J) (marker : Y → Bool)
    (value : Y → J → Bool) (own : ∀ y, value y (probe y) = marker y)
    (avoid : ∀ y z, y ≠ z → value z (probe y) ≠ marker y) :
    Function.Injective probe := by
  classical
  intro a b eq
  by_contra ne
  have third : ∃ t : Y, t ≠ a ∧ t ≠ b := by
    by_contra none
    have sub : (univ : Finset Y) ⊆ {a,b} := by
      intro t _
      by_contra h
      have h₁ : t ≠ a := by intro same; simp [same] at h
      have h₂ : t ≠ b := by intro same; simp [same] at h
      exact none ⟨t,h₁,h₂⟩
    have size := card_le_card sub
    simp [ne] at size
    omega
  obtain ⟨t,ha,hb⟩ := third
  have distinct : marker b ≠ marker a := by
    have h := avoid a b ne
    rw [eq,own] at h
    exact h
  have x := avoid a t (Ne.symm ha)
  rw [eq] at x
  have y := avoid b t (Ne.symm hb)
  cases m : marker a <;> cases n : marker b <;> cases v : value t (probe b) <;>
    simp_all

/-- A point pattern in m unbiased pairwise independent signs.
The sums are over the uniform finite fiber X; signs have already
been oriented to take value one on the prescribed atom E. -/
theorem sign_atom {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
    (v : X → I → ℤ) (E : Finset X)
    (at_atom : ∀ x ∈ E, ∀ i, v x i = 1)
    (centered : ∀ i, ∑ x, v x i = 0)
    (orthogonal : ∀ i j, ∑ x, v x i * v x j =
      if i=j then (Fintype.card X : ℤ) else 0) :
    E.card * (Fintype.card I + 1) ≤ Fintype.card X := by
  classical
  let W (x : X) := ∑ i, v x i
  have mean : ∑ x, W x = 0 := by
    dsimp [W]
    rw [sum_comm]
    simp [centered]
  have second : ∑ x, W x ^ 2 = (Fintype.card I : ℤ) * Fintype.card X := by
    calc
      _ = ∑ x : X, ∑ i : I, ∑ j : I, v x i * v x j := by
        apply sum_congr rfl
        intro x _
        exact pow_two (W x) ▸ Fintype.sum_mul_sum _ _
      _ = ∑ i : I, ∑ j : I, ∑ x : X, v x i * v x j := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by simp [orthogonal]
  have energy : ∑ x, (1+W x)^2 = (Fintype.card X : ℤ) * (Fintype.card I+1) := by
    calc
      _ = ∑ x, (1 + 2 * W x + W x^2) := by
        apply sum_congr rfl
        intro x _
        ring
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, ← mul_sum, mean,second]; simp; ring
  have subsum := sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (f := fun x => (1+W x)^2) (fun x _ _ => sq_nonneg _)
  have target (x : X) (hx : x ∈ E) : (1+W x)^2 = ((Fintype.card I : ℤ)+1)^2 := by
    have same : W x = Fintype.card I := by simp [W,at_atom x hx]
    rw [same,add_comm]
  rw [sum_congr rfl target, energy] at subsum
  simp only [sum_const, nsmul_eq_mul] at subsum
  have eq (z m : ℤ) : z * (m+1)^2 = z*(m+1)*(m+1) := by ring
  rw [eq] at subsum
  have pos : 0 < (Fintype.card I : ℤ)+1 := by omega
  have result := (mul_le_mul_iff_left₀ pos).mp subsum
  exact_mod_cast result

#print axioms private_indices
#print axioms sign_atom
end OneProbeSyndrome
