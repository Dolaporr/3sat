import PolynomialPinDegrees

namespace SparsePinMonomials
open Finset

abbrev Axis (M : ℕ) := Finset (Fin M)
abbrev Term (M : ℕ) := Axis M × Axis M

/-- A rectangular set of surviving variables must contain a monomial of
bidegree at least (d,d). Count all such monomials, with no degree cap. -/
theorem count {M n d : ℕ} (hd : d ≤ n) (terms : Finset (Term M))
    (large : ∀ s ∈ terms, d ≤ s.1.card ∧ d ≤ s.2.card)
    (covers : ∀ l r : Axis M, l.card = n → r.card = n →
      ∃ s ∈ terms, s.1 ⊆ l ∧ s.2 ⊆ r) :
    (M.choose n)^2 ≤ terms.card * ((M-d).choose (n-d))^2 := by
  classical
  let axes := (Finset.univ : Axis M).powersetCard n
  let containing (s : Axis M) := axes.filter (s ⊆ ·)
  let rect (s : Term M) := containing s.1 ×ˢ containing s.2
  have covered : axes ×ˢ axes ⊆ terms.biUnion rect := by
    rintro ⟨l,r⟩ mem
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp mem
    obtain ⟨s,hs,sl,sr⟩ := covers l r (mem_powersetCard.mp hl).2 (mem_powersetCard.mp hr).2
    exact mem_biUnion.mpr ⟨s,hs,mem_product.mpr ⟨mem_filter.mpr ⟨hl,sl⟩,mem_filter.mpr ⟨hr,sr⟩⟩⟩
  have axisCount (s : Axis M) (h : d ≤ s.card) :
      (containing s).card ≤ (M-d).choose (n-d) := by
    obtain ⟨sub,inside,sz⟩ := Finset.exists_subset_card_eq h
    have inc : containing s ⊆ containing sub := by
      intro x hx
      obtain ⟨mem,hx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem,inside.trans hx⟩
    have eq := card_filter_powersetCard_subset sub univ n (subset_univ _) (sz ▸ hd)
    rw [sz,card_univ,Fintype.card_fin] at eq
    exact (card_le_card inc).trans_eq eq
  calc
    _ = (axes ×ˢ axes).card := by simp [axes,pow_two,card_product]
    _ ≤ (terms.biUnion rect).card := card_le_card covered
    _ ≤ ∑ t ∈ terms, (rect t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ terms, ((M-d).choose (n-d))^2 := by
      refine sum_le_sum (fun t ht => ?_)
      obtain ⟨h1,h2⟩ := large t ht
      simpa [rect,card_product,pow_two] using Nat.mul_le_mul (axisCount t.1 h1) (axisCount t.2 h2)
    _ = _ := Finset.sum_const_nat (fun _ _ => rfl)

open PolynomialPinDegrees

section Bidegree
variable {K I : Type*} [Field K] [DecidableEq I] [Fintype I]

private theorem surviving_union (c l : Coeff I K) (u : Finset I)
    (live : mulCoeffs c l u ≠ 0) :
    ∃ s t, s ∪ t = u ∧ c s ≠ 0 ∧ l t ≠ 0 := by
  classical
  obtain ⟨⟨s,t⟩,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero live
  by_cases eq : s ∪ t = u
  · refine ⟨s,t,eq,?_⟩
    simpa [eq,mul_ne_zero_iff] using h
  · simp [eq] at h

/-- Evaluation as the point indicator forces the full multilinear coefficient. -/
theorem full_of_point (g : Coeff I K)
    (point : ∀ x, eval g x = if x = ∅ then 1 else 0) : g univ ≠ 0 := by
  classical
  have coeff (s : Finset I) : g s = (-1)^s.card := by
    induction s using Finset.strongInductionOn
    rename_i s ih
    have h := (point s).trans (eval_delta (K := K) s).symm
    change (∑ t ∈ s.powerset, g t) = ∑ t ∈ s.powerset, (-1:K)^t.card at h
    have z : ∑ t ∈ s.powerset, (g t - (-1:K)^t.card) = 0 := by
      rw [sum_sub_distrib,h,sub_self]
    rw [Finset.sum_eq_single s] at z
    · exact sub_eq_zero.mp z
    · intro t ht ne
      exact sub_eq_zero.mpr (ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht,ne⟩))
    · simp
  rw [coeff]
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

abbrev Selector (n : ℕ) := Fin 2 × Fin n
def onSide {n : ℕ} (j : Fin 2) (s : Finset (Selector n)) := s.filter (fun i => i.1 = j)

private theorem side_univ {n : ℕ} (j : Fin 2) : (onSide j (univ : Finset (Selector n))).card = n := by
  have eq : onSide j (univ : Finset (Selector n)) = ({j} : Finset (Fin 2)) ×ˢ univ := by
    ext ⟨a,b⟩
    simp [onSide,eq_comm]
  simp [eq]

/-- On each restriction, if the two low-window factors have supports of size
at most k confined to separate banks, a single surviving certificate monomial
has degree at least n-k in both banks simultaneously. -/
theorem heavy_both {n k : ℕ} (c l r : Coeff (Selector n) K)
    (left : ∀ s, l s ≠ 0 → s.card ≤ k ∧ onSide 1 s = ∅)
    (right : ∀ s, r s ≠ 0 → s.card ≤ k ∧ onSide 0 s = ∅)
    (point : ∀ x, eval c x * (eval l x * eval r x) = if x = ∅ then 1 else 0) :
    ∃ s, c s ≠ 0 ∧ n-k ≤ (onSide 0 s).card ∧ n-k ≤ (onSide 1 s).card := by
  classical
  have live := full_of_point (mulCoeffs c (mulCoeffs l r)) (by simpa only [eval_mul] using point)
  obtain ⟨s,t,all,cs,lr⟩ := surviving_union _ _ _ live
  obtain ⟨a,b,ab,la,rb⟩ := surviving_union _ _ _ lr
  obtain ⟨ac,az⟩ := left a la
  obtain ⟨bc,bz⟩ := right b rb
  have un (j : Fin 2) (i h : Finset (Selector n)) :
      onSide j (i ∪ h) = onSide j i ∪ onSide j h := filter_union _ _ _
  rw [← ab] at all
  have e0 := congrArg (onSide 0) all
  have e1 := congrArg (onSide 1) all
  simp only [un,bz,union_empty] at e0
  simp only [un,az,empty_union] at e1
  have t0 := Finset.card_union_le (onSide 0 s) (onSide 0 a)
  have t1 := Finset.card_union_le (onSide 1 s) (onSide 1 b)
  rw [e0,side_univ] at t0
  rw [e1,side_univ] at t1
  have aa : (onSide 0 a).card ≤ a.card := card_filter_le _ _
  have bb : (onSide 1 b).card ≤ b.card := card_filter_le _ _
  exact ⟨s,cs,by omega,by omega⟩

/-- The binomial window on one bank has no support on a variable of the other bank. -/
theorem axis_window_support (p : ℕ) [Fact p.Prime] {n : ℕ} (k : ℕ) (j h : Fin 2)
    (different : h ≠ j) (s : Finset (Selector n))
    (live : binomCoeffs p (fun i : Selector n => if i.1 = j then 1 else 0) k k s ≠ 0) :
    s.card ≤ k ∧ onSide h s = ∅ := by
  classical
  constructor
  · apply Nat.le_of_not_gt
    intro big
    exact live (bounded_binom p _ k k s big)
  · apply filter_eq_empty_iff.mpr
    intro i hi eq
    have ne : i.1 ≠ j := eq ▸ different
    have vanish : (∏ a ∈ s,
        ((1 + Polynomial.X)^(if a.1 = j then 1 else 0 : ℕ) - 1 : Polynomial (ZMod p))) = 0 := by
      apply Finset.prod_eq_zero hi
      simp [ne]
    exact live (by simp only [binomCoeffs,vanish,mul_zero,Polynomial.coeff_zero])
end Bidegree

#print axioms heavy_both
#print axioms count
end SparsePinMonomials
