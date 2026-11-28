import RankTwo
import Mathlib.Data.Nat.Choose.Sum

namespace PolynomialPinDegrees
open Finset Polynomial

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

abbrev Coeff (I K : Type*) := Finset I → K

def eval (c : Coeff I K) (x : Finset I) : K := ∑ s ∈ x.powerset, c s

def bounded (c : Coeff I K) (d : ℕ) := ∀ s, d < s.card → c s = 0

def mulCoeffs (c l : Coeff I K) (u : Finset I) : K :=
  ∑ v : Finset I × Finset I, if v.1 ∪ v.2 = u then c v.1 * l v.2 else 0

theorem eval_mul (c l : Coeff I K) (x : Finset I) :
    eval (mulCoeffs c l) x = eval c x * eval l x := by
  classical
  unfold eval mulCoeffs
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_powerset, Finset.union_subset_iff,
    Fintype.sum_prod_type]
  have sep (s t : Finset I) : (if s ⊆ x ∧ t ⊆ x then c s * l t else 0) =
      (if s ∈ x.powerset then c s else 0) * (if t ∈ x.powerset then l t else 0) := by
    by_cases a : s ⊆ x <;> by_cases b : t ⊆ x <;> simp [a,b]
  simp_rw [sep, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_ite_mem_eq]

theorem bounded_mul (c l : Coeff I K) {d e : ℕ} (hc : bounded c d) (hl : bounded l e) :
    bounded (mulCoeffs c l) (d+e) := by
  intro u tooLarge
  apply Finset.sum_eq_zero
  rintro ⟨s,t⟩ _
  by_cases h : s ∪ t = u
  · have h' := Finset.card_union_le (s := s) (t := t)
    rw [h] at h'
    rcases (show d < s.card ∨ e < t.card by omega) with bad | bad
    · simp [h,hc _ bad]
    · simp [h,hl _ bad]
  · simp [h]

omit [Fintype I] [DecidableEq I] in
private theorem uniqueCoeffs (c l : Coeff I K) (h : ∀ x, eval c x = eval l x) :
    ∀ s, c s = l s := by
  intro s
  induction s using Finset.strongInductionOn
  rename_i s ih

  have sum := h s
  unfold eval at sum
  have diff : (∑ a ∈ s.powerset, (c a - l a)) = 0 := by rw [sum_sub_distrib,sum,sub_self]
  rw [Finset.sum_eq_single s] at diff
  · exact sub_eq_zero.mp diff
  · intro t ht ne
    exact sub_eq_zero.mpr (ih t ((Finset.ssubset_iff_subset_ne).mpr ⟨mem_powerset.mp ht,ne⟩))
  · simp

private def deltaCoeffs (s : Finset I) : K := (-1)^s.card

omit [Fintype I] in
theorem eval_delta (x : Finset I) :
    eval (deltaCoeffs (K := K)) x = if x = ∅ then 1 else 0 := by
  have m := congrArg (fun z : ℤ => (z : K)) (Finset.sum_powerset_neg_one_pow_card (x := x))
  simpa [eval,deltaCoeffs,apply_ite] using m

/-- Every certificate valid with a free low check that isolates the
origin needs at least the remaining degree of the full point indicator. -/
theorem relative_point_degree (certificate low : Coeff I K) (d e : ℕ)
    (hc : bounded certificate d) (hl : bounded low e)
    (onCube : ∀ x, eval certificate x * eval low x = if x = ∅ then 1 else 0) :
    Fintype.card I ≤ d+e := by
  have eq := uniqueCoeffs (mulCoeffs certificate low) deltaCoeffs
    (fun x => (eval_mul _ _ _).trans ((onCube x).trans (eval_delta x).symm)) univ
  by_contra! small
  have zero := bounded_mul certificate low hc hl univ (by simpa using small)
  rw [zero] at eq
  exact (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero : (1:K) ≠ 0))) eq.symm


section Windows
variable (p : ℕ) [Fact p.Prime]

noncomputable def binomCoeffs (a : I → ℕ) (offset k : ℕ) (s : Finset I) : ZMod p :=
  (((1+X)^(offset) : (ZMod p)[X]) * ∏ i ∈ s, ((1+X)^(a i) - 1)).coeff k

omit [Fintype I] [DecidableEq I] in
theorem eval_binom (a : I → ℕ) (offset k : ℕ) (x : Finset I) :
    eval (binomCoeffs p a offset k) x = ((offset + ∑ i ∈ x, a i).choose k : ZMod p) := by
  classical
  unfold eval binomCoeffs
  rw [← Polynomial.finsetSum_coeff, ← Finset.mul_sum, ← Finset.prod_one_add]
  simp only [add_sub_cancel]
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Polynomial.coeff_one_add_X_pow]

omit [Fintype I] [DecidableEq I] in
theorem bounded_binom (a : I → ℕ) (offset k : ℕ) :
    bounded (binomCoeffs p a offset k) k := by
  intro s h
  apply Polynomial.X_pow_dvd_iff.mp _ k h
  apply dvd_mul_of_dvd_right
  have atom (i : I) : (X : (ZMod p)[X]) ∣ (1+X)^(a i)-1 := by
    apply Polynomial.X_dvd_iff.mpr
    simp [Polynomial.coeff_one_add_X_pow]
  simpa only [Finset.prod_const] using s.prod_dvd_prod_of_dvd
    (fun _ => (X : (ZMod p)[X])) (fun i => (1+X)^(a i)-1) (fun i _ => atom i)

theorem low_window (e n : ℕ) :
    ((n+(p^e-1)).choose (p^e-1) : ZMod p) = if p^e ∣ n then 1 else 0 := by
  simpa only [Nat.mul_zero, Nat.zero_add, Nat.choose_zero_right, Nat.cast_one] using
    CarryDigit.shifted p e n 0

private theorem strip_zero_digits (e n b : ℕ) :
    (n.choose (p^e*b) : ZMod p) = ((n/p^e).choose b : ZMod p) := by
  have hp := (Fact.out : p.Prime).pos
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc]
    have step := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=n) (k:=p*(p^e*b)))
    simpa only [Nat.mul_mod_right, Nat.choose_zero_right, Nat.mul_div_cancel_left _ hp,
      Nat.one_mul, ih, Nat.div_div_eq_div_mul] using step

/-- The output of the high-digit window is Boolean even off the promised low fiber. -/
theorem high_window_any (e n : ℕ) :
    let q := p^e
    ((n+q*(q-1)).choose (q*(q-1)) : ZMod p) = if q ∣ n/q then 1 else 0 := by
  dsimp only
  rw [strip_zero_digits, Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos _)]
  exact low_window p e _

theorem high_window (e n : ℕ) (low : p^e ∣ n) :
    let q := p^e
    ((n+q*(q-1)).choose (q*(q-1)) : ZMod p) = if q*q ∣ n then 1 else 0 := by
  dsimp only
  have pos := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨h,rfl⟩ := low
  rw [high_window_any]
  simp only [Nat.mul_div_cancel_left _ pos, Nat.mul_dvd_mul_iff_left pos]


noncomputable def twoWindows (a b : I → ℕ) (k : ℕ) :=
  mulCoeffs (binomCoeffs p a k k) (binomCoeffs p b k k)

theorem upper_certificate (e : ℕ) (a b : I → ℕ) :
    let q := p^e
    let k := q*(q-1)
    bounded (twoWindows p a b k) (2*k) ∧ ∀ x : Finset I,
      q ∣ ∑ i ∈ x, a i → q ∣ ∑ i ∈ x, b i →
      eval (twoWindows p a b k) x =
        if q*q ∣ ∑ i ∈ x, a i then (if q*q ∣ ∑ i ∈ x, b i then 1 else 0) else 0 := by
  dsimp only
  constructor
  · simpa only [twoWindows,two_mul] using bounded_mul _ _ (bounded_binom p a _ _) (bounded_binom p b _ _)
  · intro x ha hb
    simp only [twoWindows,eval_mul,eval_binom,add_comm (p^e*(p^e-1)),high_window p e _ ha,
      high_window p e _ hb]
    split_ifs <;> simp

private def unitOnAxis {n : ℕ} (j : Fin 2) (i : Fin 2 × Fin n) : ℕ :=
  if i.1 = j then 1 else 0

private theorem axisBound {n : ℕ} (j : Fin 2) (x : Finset (Fin 2 × Fin n)) :
    ∑ i ∈ x, unitOnAxis j i ≤ n := by
  calc
    _ ≤ ∑ i : Fin 2 × Fin n, unitOnAxis j i :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = n := by rw [Fintype.sum_prod_type]; fin_cases j <;> simp [unitOnAxis]

private theorem nonempty_axis {n : ℕ} (x : Finset (Fin 2 × Fin n)) (h : x.Nonempty) :
    ∃ j : Fin 2, 0 < ∑ i ∈ x, unitOnAxis j i := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i.1, ?_⟩
  have bound := Finset.single_le_sum (f:=unitOnAxis i.1) (fun k _ => Nat.zero_le _) hi
  simpa [unitOnAxis] using bound

/-- Two banks of q²−1 unit weights require the entire upper degree even for
a polynomial that only certifies the all-zero accepted input. -/
theorem sharp_at_zero (e : ℕ) :
    let q := p^e
    let n := q*q-1
    ∀ (c : Coeff (Fin 2 × Fin n) (ZMod p)) (d : ℕ), bounded c d → eval c ∅ = 1 →
    (∀ x : Finset (Fin 2 × Fin n), (∀ j, q ∣ ∑ i ∈ x, unitOnAxis j i) →
      (∃ j, ¬ q*q ∣ ∑ i ∈ x, unitOnAxis j i) → eval c x = 0) →
    2*(q*(q-1)) ≤ d := by
  intro q n c d deg atZero vanishes
  let l := twoWindows p (@unitOnAxis n 0) (unitOnAxis 1) (q-1)
  have cost : bounded l ((q-1)+(q-1)) := bounded_mul _ _
    (bounded_binom p _ _ _) (bounded_binom p _ _ _)
  have pos : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have square : 0 < q*q := Nat.mul_pos pos pos
  have val (x : Finset (Fin 2 × Fin n)) : eval l x =
      (if q ∣ ∑ i ∈ x, unitOnAxis 0 i then (1 : ZMod p) else 0) *
      (if q ∣ ∑ i ∈ x, unitOnAxis 1 i then (1 : ZMod p) else 0) := by
    simp only [l,twoWindows,eval_mul,eval_binom,add_comm (q-1),q,low_window]
  have top := relative_point_degree c l d _ deg cost (by
    intro x
    by_cases hx : x = ∅
    · subst x; simp [atZero,val]
    · rw [if_neg hx,val]
      by_cases hz : ∀ j, q ∣ ∑ i ∈ x, unitOnAxis j i
      · obtain ⟨j, nonz⟩ := nonempty_axis x (Finset.nonempty_iff_ne_empty.mpr hx)
        have bound := axisBound j x
        have small : ¬q*q ∣ ∑ i ∈ x, unitOnAxis j i := by
          intro dvd
          exact (Nat.not_le_of_lt (lt_of_le_of_lt bound (Nat.sub_lt square (by decide))))
            (Nat.le_of_dvd nonz dvd)
        simp [vanishes x hz ⟨j,small⟩]
      · obtain ⟨j,bad⟩ := Classical.not_forall.mp hz
        fin_cases j <;> simp_all)
  simp only [Fintype.card_prod, Fintype.card_fin,n] at top
  rw [Nat.mul_sub,Nat.mul_one]
  omega

#print axioms upper_certificate
#print axioms sharp_at_zero
end Windows
end PolynomialPinDegrees
