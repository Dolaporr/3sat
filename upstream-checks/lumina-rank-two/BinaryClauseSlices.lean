import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

namespace BinaryClauseSlices

open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

abbrev Bit := ZMod 2

def sites {T : Type*} [Fintype T] (v : T → Bit) : Finset T :=
  univ.filter (fun i => v i ≠ 0)

def encode (basisWords : I → J → Bit) (v : I → Bit) : J → Bit :=
  ∑ i, v i • basisWords i

/-- The support of the synthesized word lies in the union of the active
coefficient columns, even when distinct columns cancel in their overlap. -/
theorem support_subset [DecidableEq J] (basisWords : I → J → Bit) (v : I → Bit) :
    sites (encode basisWords v) ⊆ (sites v).biUnion (fun i => sites (basisWords i)) := by
  intro j hj
  by_contra missing
  apply (mem_filter.mp hj).2
  simp only [encode, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_eq_zero
  intro i _
  by_cases zero : v i = 0
  · simp [zero]
  · have outside : basisWords i j = 0 := by
      by_contra inside
      exact missing (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, zero⟩,
        mem_filter.mpr ⟨mem_univ _, inside⟩⟩)
    simp [outside]

theorem weight_encode (basisWords : I → J → Bit) (v : I → Bit) (b : ℕ)
    (bound : ∀ i, (sites (basisWords i)).card ≤ b) :
    (sites (encode basisWords v)).card ≤ (sites v).card * b := by
  classical
  calc
    _ ≤ ((sites v).biUnion (fun i => sites (basisWords i))).card :=
      card_le_card (support_subset basisWords v)
    _ ≤ ∑ i ∈ sites v, (sites (basisWords i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ sites v, b := sum_le_sum (fun i _ => bound i)
    _ = _ := by simp

/-- The nonzero coefficient words mapping into a distance-d code inherit
distance at least ceil(d/2) if the independent synthesis columns have
weight at most two. This uses no disjointness of their supports. -/
theorem coefficient_distance (basisWords : I → J → Bit)
    (independent : Function.Injective (encode basisWords))
    (small : ∀ i, (sites (basisWords i)).card ≤ 2)
    (C : Set (J → Bit)) (d : ℕ)
    (distance : ∀ y ∈ C, y ≠ 0 → d ≤ (sites y).card)
    (v : I → Bit) (inside : encode basisWords v ∈ C) (live : v ≠ 0) :
    (d+1)/2 ≤ (sites v).card := by
  have atZero : encode basisWords 0 = 0 := by
    funext j
    simp [encode, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have nonzero : encode basisWords v ≠ 0 := fun h => live (independent (h.trans atZero.symm))
  have lo := distance _ inside nonzero
  have hi := weight_encode basisWords v 2 small
  omega

/-- Mask out the support of the word used for taking a residual code. -/
def outside (u v : J → Bit) : J → Bit := fun j => if u j = 0 then v j else 0

private def nz (a : Bit) : ℕ := if a ≠ 0 then 1 else 0

private theorem weight_as_sum (v : J → Bit) : (sites v).card = ∑ j, nz (v j) :=
  card_filter _ _

private theorem moment : ∀ a b : Bit,
    nz a + (nz (if a = 0 then b else 0) + nz (if a = 0 then b else 0)) =
    nz b + nz (a + b) := by decide

/-- Each coordinate in supp(u) is counted once in wt(v)+wt(u+v).
Outside supp(u) both terms agree. -/
theorem residual_identity (u v : J → Bit) :
    (sites u).card + 2 * (sites (outside u v)).card =
    (sites v).card + (sites (u+v)).card := by
  simp only [weight_as_sum, two_mul, ← sum_add_distrib]
  exact sum_congr rfl (fun j _ => moment (u j) (v j))

theorem residual_distance (C : Set (J → Bit))
    (closed : ∀ a ∈ C, ∀ b ∈ C, a+b ∈ C) (u : J → Bit) (hu : u ∈ C)
    (minimum : ∀ y ∈ C, y ≠ 0 → (sites u).card ≤ (sites y).card)
    (v : J → Bit) (hv : v ∈ C) (notZero : v ≠ 0) (notMin : v ≠ u) :
    ((sites u).card+1)/2 ≤ (sites (outside u v)).card := by
  have live : u+v ≠ 0 := by
    intro eq
    apply notMin
    funext j
    have h := congrFun eq j
    change u j + v j = 0 at h
    have bit : ∀ a b : Bit, a+b=0 → b=a := by decide
    exact bit _ _ h
  have lo := minimum v hv notZero
  have lo' := minimum (u+v) (closed u hu v hv) live
  have exactWeight := residual_identity u v
  omega

/-- For a positive-distance minimum word, all fibers of the residual map
have at most these two possible displacements. In particular its kernel
on the code consists of precisely zero and the chosen word. -/
theorem residual_kernel (C : Set (J → Bit))
    (closed : ∀ a ∈ C, ∀ b ∈ C, a+b ∈ C) (u : J → Bit) (hu : u ∈ C)
    (positive : 0 < (sites u).card)
    (minimum : ∀ y ∈ C, y ≠ 0 → (sites u).card ≤ (sites y).card)
    (v : J → Bit) (hv : v ∈ C) : outside u v = 0 ↔ v = 0 ∨ v = u := by
  constructor
  · intro h
    by_contra missing
    have hz : v ≠ 0 := fun z => missing (Or.inl z)
    have hm : v ≠ u := fun z => missing (Or.inr z)
    have dist := residual_distance C closed u hu minimum v hv hz hm
    rw [h] at dist
    have blank : (sites (0 : J → Bit)).card = 0 := by simp [sites]
    omega
  · rintro (rfl | rfl)
    · funext j
      simp [outside]
    · funext j
      simp [outside]

#print axioms coefficient_distance
#print axioms residual_kernel
end BinaryClauseSlices
