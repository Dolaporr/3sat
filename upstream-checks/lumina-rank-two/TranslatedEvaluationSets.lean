import ConditionalRowDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi

namespace TranslatedEvaluationSets

open Finset
open ConditionalRowDegree (weight weight_sub)

/-- Count the incidence pairs (g,t) with t∈T and g+t∈E. -/
theorem translate_density {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (E T : Finset G) (bound : ℕ)
    (each : ∀ g : G, (T.filter fun t => g + t ∈ E).card ≤ bound) :
    E.card * T.card ≤ Fintype.card G * bound := by
  classical
  have column (t : G) : (∑ g : G, if g + t ∈ E then 1 else 0 : ℕ) = E.card := by
    calc
      _ = ∑ g : G, if g ∈ E then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight t) (fun g => if g ∈ E then (1 : ℕ) else 0)
      _ = E.card := by rw [sum_boole]; simp
  calc
    _ = ∑ t ∈ T, ∑ g : G, if g + t ∈ E then 1 else 0 := by
      simp [column, Nat.mul_comm]
    _ = ∑ g : G, (T.filter fun t => g + t ∈ E).card := by
      rw [sum_comm]
      exact sum_congr rfl fun g _ => (card_filter _ _).symm
    _ ≤ ∑ _g : G, bound := sum_le_sum fun g _ => each g
    _ = _ := by simp

/-- The row at g+t is the row at t scaled diagonally by the nonzero
character values at g. Hence translation preserves independence. -/
theorem translated_independent {G J I K : Type*} [Add G] [Field K]
    (row : G → J → K) (nonzero : ∀ g j, row g j ≠ 0)
    (character : ∀ g t j, row (g+t) j = row g j * row t j)
    (points : I → G) (ind : LinearIndependent K (row ∘ points)) (g : G) :
    LinearIndependent K (fun i => row (g+points i)) := by
  let diagonal : (J → K) →ₗ[K] (J → K) :=
    LinearMap.pi fun j => (row g j) • (LinearMap.proj j : (J → K) →ₗ[K] K)
  have inj : Function.Injective diagonal := by
    intro u v eq
    funext j
    exact mul_left_cancel₀ (nonzero g j) (congrFun eq j)
  have same : (fun i => row (g+points i)) = diagonal ∘ row ∘ points := by
    funext i j
    exact character g (points i) j
  rw [same]
  exact ind.map' diagonal (LinearMap.ker_eq_bot.mpr inj)

/-- A seed set of independent evaluation rows forces proportionate rank
on every subset E of the ambient input group. -/
theorem evaluation_rank_density {G J K : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [Fintype J] [Field K]
    (row : G → J → K) (nonzero : ∀ g j, row g j ≠ 0)
    (character : ∀ g t j, row (g+t) j = row g j * row t j)
    (E T : Finset G) (ind : LinearIndependent K (fun t : T => row t)) :
    E.card * T.card ≤ Fintype.card G *
      Module.finrank K (Submodule.span K (row '' (E : Set G))) := by
  classical
  apply translate_density E T
  intro g
  let S := T.filter fun t => g+t ∈ E
  let into : S → T := fun t => ⟨t.val, (mem_filter.mp t.property).1⟩
  have hinj : Function.Injective into := by
    intro u v eq
    exact Subtype.ext (congrArg (fun z : T => z.val) eq)
  have onS : LinearIndependent K (fun t : S => row (g+t.val)) :=
    (translated_independent row nonzero character (fun t : T => t.val) ind g).comp into hinj
  have subset : Set.range (fun t : S => row (g+t.val)) ⊆ row '' (E : Set G) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨g+t.val, (mem_filter.mp t.property).2, rfl⟩
  have bound := Set.finrank_mono (K := K) subset
  unfold Set.finrank at bound
  rw [finrank_span_eq_card onS] at bound
  rw [Fintype.card_coe] at bound
  exact bound

/-- Biorthogonality of the columns supplies a full independent minor among
the evaluation rows. The dual coefficients may incorporate a normalizing scalar. -/
theorem seed_of_dual {G J K : Type*} [Fintype G] [Fintype J] [Field K]
    [DecidableEq J] (row : G → J → K) (dual : J → G → K)
    (orth : ∀ i j, ∑ g, dual i g * row g j = if j=i then 1 else 0) :
    ∃ T : Finset G, T.card = Fintype.card J ∧
      LinearIndependent K (fun t : T => row t) := by
  classical
  obtain ⟨s, hs, maximal⟩ := exists_maximal_linearIndepOn K row
  let U := Submodule.span K (row '' s)
  have member (g : G) : row g ∈ U := by
    by_cases hg : g ∈ s
    · exact Submodule.subset_span ⟨g,hg,rfl⟩
    · obtain ⟨a,ha,amem⟩ := maximal g hg
      simpa [smul_smul,ha] using U.smul_mem a⁻¹ amem
  have unit (i : J) : Pi.single i (1:K) ∈ U := by
    have eq : (∑ g, dual i g • row g) = Pi.single i 1 := by
      funext j
      simpa [sum_apply, Pi.single_apply] using orth i j
    rw [← eq]
    exact U.sum_mem fun g _ => U.smul_mem _ (member g)
  have all : U = ⊤ := by
    apply top_unique
    intro v _
    rw [← univ_sum_single v]
    apply U.sum_mem
    intro i _
    have eq : Pi.single i (v i) = v i • Pi.single i (1:K) := by
      funext j
      by_cases h : j=i <;> simp [h]
    rw [eq]
    exact U.smul_mem _ (unit i)
  let T := s.toFinset
  have ind : LinearIndependent K (fun t : T => row t) := by
    exact hs.comp (fun t : T => (⟨t.val, Set.mem_toFinset.mp t.property⟩ : s))
      (fun u v h => Subtype.ext (congrArg (fun t : s => t.val) h))
  refine ⟨T,?_,ind⟩
  have same : Set.range (fun t : T => row t) = row '' s := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t.val, Set.mem_toFinset.mp t.property, rfl⟩
    · rintro ⟨g,hs',rfl⟩
      exact ⟨⟨g,Set.mem_toFinset.mpr hs'⟩,rfl⟩
  have eq := finrank_span_eq_card ind
  rw [same] at eq
  change Module.finrank K U = Fintype.card T at eq
  rw [all, finrank_top, Module.finrank_pi, Fintype.card_coe] at eq
  exact eq.symm

theorem orthogonal_rank_density {G J K : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [Fintype J] [DecidableEq J] [Field K]
    (row : G → J → K) (nonzero : ∀ g j, row g j ≠ 0)
    (character : ∀ g t j, row (g+t) j = row g j * row t j)
    (dual : J → G → K)
    (orth : ∀ i j, ∑ g, dual i g * row g j = if j=i then 1 else 0)
    (E : Finset G) :
    E.card * Fintype.card J ≤ Fintype.card G *
      Module.finrank K (Submodule.span K (row '' (E : Set G))) := by
  obtain ⟨T,card,ind⟩ := seed_of_dual row dual orth
  simpa only [card] using evaluation_rank_density row nonzero character E T ind

#print axioms orthogonal_rank_density
#print axioms seed_of_dual

/-- Distinct centers at distance >2h have disjoint h-balls.
Only the supplied shifts in the ball need to be considered. -/
theorem disjoint_shifts {I A : Type*} [Fintype I] [AddCommGroup A]
    (C B : Finset (I → A)) (h : ℕ)
    (separated : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 2*h < weight (u-v))
    (sparse : ∀ u ∈ B, weight u ≤ h) :
    Set.InjOn (fun uv : (I → A) × (I → A) => uv.1 + uv.2) ↑(C ×ˢ B) := by
  classical
  rintro ⟨u,v⟩ huv ⟨u',v'⟩ huv' eq
  obtain ⟨hc,hb⟩ := mem_product.mp huv
  obtain ⟨hc',hb'⟩ := mem_product.mp huv'
  change u+v = u'+v' at eq
  have diff : u - u' = v' - v := sub_eq_sub_iff_add_eq_add.mpr (by
    simpa only [add_comm v' u'] using eq)
  have small := weight_sub v' v
  have left := sparse v hb
  have right := sparse v' hb'
  by_cases same : u = u'
  · subst u'
    exact Prod.ext rfl (add_left_cancel eq)
  · have far := separated u hc u' hc' same
    rw [diff] at far
    omega

theorem shift_count {I A : Type*} [Fintype I] [AddCommGroup A] [DecidableEq (I → A)]
    (C B : Finset (I → A)) (h : ℕ)
    (separated : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → 2*h < weight (u-v))
    (sparse : ∀ u ∈ B, weight u ≤ h) :
    ((C ×ˢ B).image fun uv => uv.1 + uv.2).card = C.card * B.card := by
  rw [card_image_of_injOn (disjoint_shifts C B h separated sparse), card_product]

#print axioms evaluation_rank_density
#print axioms translate_density
#print axioms shift_count
end TranslatedEvaluationSets
