import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

namespace ConditionalRowDegree
open Finset

noncomputable def weight {I A : Type*} [Fintype I] [Zero A] (v : I → A) : ℕ := by
  classical
  exact (univ.filter fun i => v i ≠ 0).card

theorem weight_sub {I A : Type*} [Fintype I] [AddCommGroup A] (v w : I → A) :
    weight (v-w) ≤ weight v + weight w := by
  classical
  unfold weight
  apply le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  simp only [mem_filter, mem_univ, true_and, Pi.sub_apply] at hi
  simp only [mem_union, mem_filter, mem_univ, true_and]
  by_contra! h
  simp [h.1,h.2] at hi

section Spectrum
variable {X Q F : Type*} [Fintype X] [AddCommGroup Q] [Field F]

/-- Unnormalized coefficient. The given character system can be over any
splitting field, including positive characteristic different from the group prime. -/
def coefficient (χ : Q → X → F) (g : X → F) (q : Q) : F :=
  ∑ x, g x * χ (-q) x

theorem shifted (χ : Q → X → F) (mult : ∀ a b x, χ (a+b) x = χ a x * χ b x)
    (g : X → F) (row q : Q) (fiber : ∀ x, g x ≠ 0 → χ row x = 1) :
    coefficient χ g (q-row) = coefficient χ g q := by
  unfold coefficient
  apply sum_congr rfl
  intro x _
  by_cases h : g x = 0
  · simp [h]
  · rw [neg_sub, sub_eq_add_neg, mult, fiber x h, one_mul]

/-- Orthogonality on the subgroup extracts precisely the terms with the given
restricted frequency, including collisions of different ambient frequencies. -/
theorem extract {T : Type*} [Fintype T] [DecidableEq Q]
    (χ : Q → X → F) (mult : ∀ a b x, χ (a+b) x = χ a x * χ b x)
    (m : F) (orth : ∀ a, ∑ x, χ a x = if a = 0 then m else 0)
    (b : T → F) (v : T → Q) (g : X → F)
    (expansion : ∀ x, g x = ∑ t, b t * χ (v t) x) (q : Q) :
    coefficient χ g q = ∑ t, if v t = q then b t * m else 0 := by
  classical
  unfold coefficient
  simp_rw [expansion, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  calc
    ∑ x, b t * χ (v t) x * χ (-q) x = b t * ∑ x, χ (v t - q) x := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [sub_eq_add_neg, mult, mul_assoc]
    _ = _ := by rw [orth]; by_cases h : v t = q <;> simp [h, sub_eq_zero]

/-- A nonzero function on a character fiber has two D-sparse ambient
frequencies whose difference represents the row. The expansion is supplied
explicitly. Its frequencies may collide after passing to the quotient. -/
theorem degree_bound {I A T : Type*} [Fintype I] [AddCommGroup A] [Fintype T]
    [Fintype Q] [DecidableEq Q] (π : (I → A) →+ Q)
    (χ : Q → X → F) (mult : ∀ a b x, χ (a+b) x = χ a x * χ b x)
    (m : F) (hm : m ≠ 0) (orth : ∀ a, ∑ x, χ a x = if a = 0 then m else 0)
    (x₀ : X) (trivialAtOrigin : ∀ q, χ q x₀ = 1)
    (b : T → F) (v : T → I → A) (g : X → F) (live : g x₀ ≠ 0)
    (expansion : ∀ x, g x = ∑ t, b t * χ (π (v t)) x)
    (row : Q) (fiber : ∀ x, g x ≠ 0 → χ row x = 1)
    (D δ : ℕ) (sparse : ∀ t, weight (v t) ≤ D)
    (distance : ∀ w, π w = row → δ ≤ weight w) : δ ≤ 2*D := by
  classical
  have formula := extract χ mult m orth b (fun t => π (v t)) g expansion
  have sums : ∑ q, coefficient χ g q = (∑ t, b t)*m := by
    simp_rw [formula]
    rw [sum_comm, sum_mul]
    apply sum_congr rfl
    intro t _
    simp
  have total : ∑ t, b t ≠ 0 := by
    simpa [expansion, trivialAtOrigin] using live
  obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero (sums ▸ mul_ne_zero total hm)
  have rep (u : Q) (hu : coefficient χ g u ≠ 0) : ∃ t, π (v t) = u := by
    rw [formula] at hu
    obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero hu
    exact ⟨t, by by_contra h; simp [h] at ht⟩
  obtain ⟨s,hs⟩ := rep q hq
  obtain ⟨t,ht⟩ := rep (q-row) ((shifted χ mult g row q fiber) ▸ hq)
  have coset : π (v s - v t) = row := by rw [map_sub, hs, ht, sub_sub_cancel]
  have h := (distance _ coset).trans (weight_sub (v s) (v t))
  have h₁ := sparse s
  have h₂ := sparse t
  omega

/-- Nonzero coefficients survive every step around the row's translation orbit. -/
theorem orbit_coeff (χ : Q → X → F) (mult : ∀ a b x, χ (a+b) x = χ a x * χ b x)
    (g : X → F) (row q : Q) (fiber : ∀ x, g x ≠ 0 → χ row x = 1) (n : ℕ) :
    coefficient χ g (q - n • row) = coefficient χ g q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← sub_sub, shifted χ mult g row (q-n • row) fiber, ih]

/-- Average the characters in one translated orbit. Its value at a point on
the row fiber can be any scalar character value. -/
def orbitWitness (χ : Q → X → F) (β row : Q) (p : ℕ) (x : X) : F :=
  (p : F)⁻¹ * ∑ t ∈ range p, χ (β + t • row) x

omit [Fintype X] in
theorem orbit_value [DecidableEq F] (χ : Q → X → F) (mult : ∀ a b x, χ (a+b) x = χ a x * χ b x)
    (one : ∀ x, χ 0 x = 1) (β row : Q) (p : ℕ) (hm : (p : F) ≠ 0)
    (period : p • row = 0) (x : X) :
    orbitWitness χ β row p x = if χ row x = 1 then χ β x else 0 := by
  classical
  have power (t : ℕ) : χ (t • row) x = (χ row x)^t := by
    induction t with
    | zero => simp [one]
    | succ t ih => rw [succ_nsmul, mult, ih, pow_succ]
  have root : (χ row x)^p = 1 := by rw [← power, period, one]
  have evalSum : ∑ t ∈ range p, χ (β + t • row) x =
      χ β x * ∑ t ∈ range p, (χ row x)^t := by
    rw [mul_sum]
    exact sum_congr rfl (fun t _ => by rw [mult, power])
  unfold orbitWitness
  rw [evalSum]
  by_cases h : χ row x = 1
  · simp [h, mul_left_comm, hm]
  · have zero : (∑ t ∈ range p, (χ row x)^t) = 0 := by
      have prod := geom_sum_mul (χ row x) p
      rw [root, sub_self] at prod
      exact (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr h)
    simp [zero, h]

omit [Fintype X] in
/-- Substituting a sparse ambient representative separately at every orbit
position leaves the witness unchanged on the subgroup. -/
theorem realize_orbit {I A : Type*} [AddCommGroup A] (π : (I → A) →+ Q)
    (χ : Q → X → F) (β row : Q) (p : ℕ) (v : ℕ → I → A)
    (rep : ∀ t < p, π (v t) = β + t • row) (x : X) :
    orbitWitness χ β row p x = (p : F)⁻¹ * ∑ t ∈ range p, χ (π (v t)) x := by
  unfold orbitWitness
  congr 1
  exact sum_congr rfl (fun t ht => by rw [rep t (mem_range.mp ht)])

end Spectrum

/-- Applying a linear projection to a certificate termwise preserves its local
coordinate dependencies, its normalization, and its vanishing on the bad set. -/
theorem descend_terms {B E X T : Type*} [Field B] [Field E] [Module B E] [Fintype T]
    (project : E →ₗ[B] B) (normalized : project 1 = 1)
    (terms : T → X → E) (x₀ : X) (bad : X → Prop)
    (live : ∑ t, terms t x₀ = 1) (vanish : ∀ x, bad x → ∑ t, terms t x = 0) :
    (∑ t, project (terms t x₀)) = 1 ∧
      (∀ x, bad x → ∑ t, project (terms t x) = 0) ∧
      (∀ t x y, terms t x = terms t y → project (terms t x) = project (terms t y)) := by
  refine ⟨by rw [← map_sum, live, normalized], ?_, fun _ _ _ h => congrArg project h⟩
  intro x hx
  rw [← map_sum, vanish x hx, map_zero]

#print axioms degree_bound
end ConditionalRowDegree
