import RankTwo

namespace WeightedFiberIsolation
open Finset

variable {ι A : Type*} [DecidableEq ι] [AddCommGroup A]

/-- The sum of all coefficients with the positive and negative membership tests. -/
private noncomputable def restricted (terms : Finset (Finset ι)) (c : Finset ι → A)
    (positive negative : Finset ι) : A := by
  classical
  exact ∑ j ∈ terms with positive ⊆ j ∧ Disjoint negative j, c j

private theorem split (terms : Finset (Finset ι)) (c : Finset ι → A)
    (yes no : Finset ι) (a : ι) :
    restricted terms c (insert a yes) no + restricted terms c yes (insert a no) =
      restricted terms c yes no := by
  classical
  let pool := terms.filter (fun j => yes ⊆ j ∧ Disjoint no j)
  have eq1 : pool.filter (fun j => a ∈ j) =
      terms.filter (fun j => insert a yes ⊆ j ∧ Disjoint no j) := by
    ext j
    simp only [pool,mem_filter,insert_subset_iff]
    tauto
  have eq2 : pool.filter (fun j => a ∉ j) =
      terms.filter (fun j => yes ⊆ j ∧ Disjoint (insert a no) j) := by
    ext j
    simp only [pool,mem_filter,disjoint_insert_left]
    tauto
  have parts := sum_filter_add_sum_filter_not pool (fun j => a ∈ j) c
  rw [eq1,eq2] at parts
  exact parts

/-- Zero sums against every disjointness test on S isolate the coefficient
at S whenever no strict superset of S occurs among the candidate top terms. -/
theorem isolate_maximal (s : Finset ι) (terms : Finset (Finset ι)) (c : Finset ι → A)
    (member : s ∈ terms)
    (maximal : ∀ j ∈ terms, s ⊆ j → j = s)
    (equations : ∀ u ⊆ s, (∑ j ∈ terms with Disjoint u j, c j) = 0) :
    c s = 0 := by
  classical
  have refineTests (v : Finset ι) : v ⊆ s →
      ∀ u ⊆ s, restricted terms c v u = 0 := by
    induction v using Finset.induction_on with
    | empty =>
      intro _ u hu
      simpa [restricted] using equations u hu
    | insert a v _ ih =>
      intro hv u hu
      obtain ⟨as,vs⟩ := insert_subset_iff.mp hv
      have h := split terms c v u a
      rw [ih vs (insert a u) (insert_subset_iff.mpr ⟨as,hu⟩), ih vs u hu, add_zero] at h
      exact h
  have all := refineTests s (by rfl) ∅ (empty_subset s)
  have e : (∑ j ∈ terms with s ⊆ j, c j) = c s := by
    apply Finset.sum_eq_single
    · intro j hj neq
      obtain ⟨m,sub⟩ := mem_filter.mp hj
      exact (neq (maximal j m sub)).elim
    · simp [member]
  simpa [restricted,e] using all

#print axioms isolate_maximal
end WeightedFiberIsolation
