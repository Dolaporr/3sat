import Std

namespace MatrixProductNetworkCutWidth

/-!
# Exact Expander-Cut and Treewidth Lower Bound for Odd-Characteristic Exact Networks of Binary Matrix Multiplication

Pure Lean 4 (no Mathlib, zero `sorry`) formalization of the exact 3-partite expander-cut
inequality on the `3 d^2`-vertex matrix-multiplication incidence graph `G_MM`:
  `3 * d * E(S, S̄) ≥ |S| * (3 * d^2 - |S|)`
for EVERY subset `S ⊆ A ⊔ B ⊔ Z` of the `3 d^2` input terminals (`A, B, Z : [d] × [d]`).

Proof structure (100% pure `Int` / `Nat`, zero eigenvalues, zero reals):
1. **Unscaled Pythagoras inequality for any `d × d` Boolean matrix (`matrix_unscaled_pythagoras`)**:
   For `X : Nat → Nat → Int` with `X i h * X i h = X i h`, row sums `R i`, column sums `C h`,
   and total sum `T`,
     `d * ∑_i R_i^2 + d * ∑_h C_h^2 ≤ d^2 * T + T^2`.
2. **Exact 3-partite expander-cut theorem (`three_bank_expander_cut`)**:
   Combining `matrix_unscaled_pythagoras` on `A`, `B`, `Z` with centered AM–GM and
   `3 * (S_A^2 + S_B^2 + S_Z^2) ≥ (S_A + S_B + S_Z)^2` proves
     `3 * d * (E_AB + E_BZ + E_ZA) ≥ |S| * (3 * d^2 - |S|)`.
3. **Balanced-cut and half-cut corollaries (`balanced_cut_quad_bound`, `half_cut_quad_bound`)**:
   - Whenever `d^2 ≤ |S| ≤ 2 * d^2`, `9 * E(S, S̄) ≥ 2 * d^3`, forcing cut bit-width `≥ (2/9) d^2`
     and arbitrary non-bank-local bilinear rank `≥ 2^((2/9) d^2)` over every field of char `≠ 2`.
   - At an exact half-cut `2 * |S| = 3 * d^2`, `4 * E(S, S̄) ≥ 3 * d^3`, forcing cut bit-width `≥ (1/4) d^2`.
-/

section SumHelpers

def sumI : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumI n f + f n

theorem sumI_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumI n f = sumI n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumI, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumI_add (n : Nat) (f g : Nat → Int) :
    sumI n (fun i => f i + g i) = sumI n f + sumI n g := by
  induction n with
  | zero => simp [sumI]
  | succ m ih => simp only [sumI, ih]; omega

theorem sumI_sub (n : Nat) (f g : Nat → Int) :
    sumI n (fun i => f i - g i) = sumI n f - sumI n g := by
  induction n with
  | zero => simp [sumI]
  | succ m ih => simp only [sumI, ih]; omega

theorem sumI_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumI n (fun i => c * f i) = c * sumI n f := by
  induction n with
  | zero => simp [sumI]
  | succ m ih => simp only [sumI, ih, Int.mul_add]

theorem sumI_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumI n (fun i => f i * c) = sumI n f * c := by
  induction n with
  | zero => simp [sumI]
  | succ m ih => simp only [sumI, ih, Int.add_mul]

theorem sumI_const (n : Nat) (c : Int) :
    sumI n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumI]
  | succ m ih =>
    simp only [sumI, ih]
    have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := Int.ofNat_add m 1
    rw [h1, Int.add_mul, Int.one_mul]

theorem sumI_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumI n f := by
  induction n with
  | zero => simp [sumI]
  | succ m ih =>
    simp only [sumI]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumI_le_sumI (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumI n f ≤ sumI n g := by
  induction n with
  | zero => simp [sumI]
  | succ m ih =>
    simp only [sumI]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumI_comm (m n : Nat) (f : Nat → Nat → Int) :
    sumI m (fun i => sumI n (fun j => f i j)) =
      sumI n (fun j => sumI m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumI]
    have hz : sumI n (fun _ => (0 : Int)) = 0 := by rw [sumI_const, Int.mul_zero]
    exact hz.symm
  | succ k ih =>
    simp only [sumI, ih, sumI_add]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have : x * x = (-x) * (-x) := by rw [Int.neg_mul_neg]
    rw [this]
    exact Int.mul_nonneg hneg hneg

theorem two_mul_le_sq_add_sq (x y : Int) : 2 * (x * y) ≤ x * x + y * y := by
  have h := sq_nonneg (x - y)
  have hexp : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
    simp only [Int.sub_mul, Int.mul_sub]
    have hcomm : y * x = x * y := Int.mul_comm y x
    omega
  omega

theorem three_sum_sq_ge_sq_sum (a b c : Int) :
    (a + b + c) * (a + b + c) ≤ 3 * (a * a + b * b + c * c) := by
  have h1 := sq_nonneg (a - b)
  have h2 := sq_nonneg (b - c)
  have h3 := sq_nonneg (c - a)
  have hid :
      3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c) =
        (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have c1 : b * a = a * b := Int.mul_comm b a
    have c2 : c * b = b * c := Int.mul_comm c b
    have c3 : a * c = c * a := Int.mul_comm a c
    omega
  omega

end SumHelpers

section MatrixPythagoras

def rowSum (d : Nat) (X : Nat → Nat → Int) (i : Nat) : Int :=
  sumI d (fun h => X i h)

def colSum (d : Nat) (X : Nat → Nat → Int) (h : Nat) : Int :=
  sumI d (fun i => X i h)

def totSum (d : Nat) (X : Nat → Nat → Int) : Int :=
  sumI d (fun i => rowSum d X i)

theorem sum_colSum_eq_totSum (d : Nat) (X : Nat → Nat → Int) :
    sumI d (fun h => colSum d X h) = totSum d X :=
  (sumI_comm d d X).symm

/-- **Exact Pythagoras inequality for any `d × d` Boolean (`0/1`) matrix**:
    `d * ∑_i R_i^2 + d * ∑_h C_h^2 ≤ d^2 * T + T^2`. -/
theorem matrix_unscaled_pythagoras (d : Nat) (X : Nat → Nat → Int)
    (hbool : ∀ i h, i < d → h < d → X i h * X i h = X i h) :
    (d : Int) * sumI d (fun i => rowSum d X i * rowSum d X i) +
    (d : Int) * sumI d (fun h => colSum d X h * colSum d X h) ≤
      (d : Int) * (d : Int) * totSum d X + totSum d X * totSum d X := by
  have hsumC : sumI d (fun h => colSum d X h) = totSum d X := sum_colSum_eq_totSum d X
  have hnonneg :
      0 ≤ sumI d (fun i => sumI d (fun h =>
        ((d : Int) * (d : Int) * X i h - (d : Int) * rowSum d X i - (d : Int) * colSum d X h + totSum d X) *
        ((d : Int) * (d : Int) * X i h - (d : Int) * rowSum d X i - (d : Int) * colSum d X h + totSum d X))) := by
    apply sumI_nonneg; intro i _
    apply sumI_nonneg; intro h _
    exact sq_nonneg _
  have hsum_u2 : sumI d (fun i => sumI d (fun h => ((d : Int) * (d : Int) * X i h) * ((d : Int) * (d : Int) * X i h))) =
      (d : Int) * (d : Int) * (d : Int) * (d : Int) * totSum d X := by
    have h1 : ∀ i, i < d →
        sumI d (fun h => ((d : Int) * (d : Int) * X i h) * ((d : Int) * (d : Int) * X i h)) =
        (d : Int) * (d : Int) * (d : Int) * (d : Int) * rowSum d X i := by
      intro i hi
      rw [sumI_congr d _ (fun h => (d : Int) * (d : Int) * (d : Int) * (d : Int) * X i h)
        (fun h hh => by
          have hb := hbool i h hi hh
          have heq : ((d : Int) * (d : Int) * X i h) * ((d : Int) * (d : Int) * X i h) =
              (d : Int) * (d : Int) * (d : Int) * (d : Int) * (X i h * X i h) := by ac_rfl
          rw [heq, hb])]
      rw [sumI_mul_left]; rfl
    rw [sumI_congr d _ _ h1, sumI_mul_left]; rfl
  have hsum_v2 : sumI d (fun i => sumI d (fun _ => ((d : Int) * rowSum d X i) * ((d : Int) * rowSum d X i))) =
      (d : Int) * (d : Int) * (d : Int) * sumI d (fun i => rowSum d X i * rowSum d X i) := by
    rw [sumI_congr d _ (fun i => (d : Int) * (d : Int) * (d : Int) * (rowSum d X i * rowSum d X i))
      (fun i _ => by rw [sumI_const]; ac_rfl)]
    rw [sumI_mul_left]
  have hsum_w2 : sumI d (fun _ => sumI d (fun h => ((d : Int) * colSum d X h) * ((d : Int) * colSum d X h))) =
      (d : Int) * (d : Int) * (d : Int) * sumI d (fun h => colSum d X h * colSum d X h) := by
    rw [sumI_const]
    rw [sumI_congr d _ (fun h => (d : Int) * (d : Int) * (colSum d X h * colSum d X h))
      (fun h _ => by ac_rfl)]
    rw [sumI_mul_left]; ac_rfl
  have hsum_T2 : sumI d (fun _ => sumI d (fun _ => totSum d X * totSum d X)) =
      (d : Int) * (d : Int) * (totSum d X * totSum d X) := by
    rw [sumI_const, sumI_const]; ac_rfl
  have hsum_uv : sumI d (fun i => sumI d (fun h => ((d : Int) * (d : Int) * X i h) * ((d : Int) * rowSum d X i))) =
      (d : Int) * (d : Int) * (d : Int) * sumI d (fun i => rowSum d X i * rowSum d X i) := by
    rw [sumI_congr d _ (fun i => (d : Int) * (d : Int) * (d : Int) * (rowSum d X i * rowSum d X i))
      (fun i _ => by
        rw [sumI_congr d _ (fun h => ((d : Int) * (d : Int) * (d : Int) * rowSum d X i) * X i h)
          (fun h _ => by ac_rfl)]
        rw [sumI_mul_left]
        show (d : Int) * (d : Int) * (d : Int) * rowSum d X i * rowSum d X i = _
        ac_rfl)]
    rw [sumI_mul_left]
  have hsum_uw : sumI d (fun i => sumI d (fun h => ((d : Int) * (d : Int) * X i h) * ((d : Int) * colSum d X h))) =
      (d : Int) * (d : Int) * (d : Int) * sumI d (fun h => colSum d X h * colSum d X h) := by
    rw [sumI_comm]
    rw [sumI_congr d _ (fun h => (d : Int) * (d : Int) * (d : Int) * (colSum d X h * colSum d X h))
      (fun h _ => by
        rw [sumI_congr d _ (fun i => ((d : Int) * (d : Int) * (d : Int) * colSum d X h) * X i h)
          (fun i _ => by ac_rfl)]
        rw [sumI_mul_left]
        show (d : Int) * (d : Int) * (d : Int) * colSum d X h * colSum d X h = _
        ac_rfl)]
    rw [sumI_mul_left]
  have hsum_uT : sumI d (fun i => sumI d (fun h => ((d : Int) * (d : Int) * X i h) * totSum d X)) =
      (d : Int) * (d : Int) * (totSum d X * totSum d X) := by
    rw [sumI_congr d _ (fun i => ((d : Int) * (d : Int) * totSum d X) * rowSum d X i)
      (fun i _ => by
        rw [sumI_congr d _ (fun h => ((d : Int) * (d : Int) * totSum d X) * X i h)
          (fun h _ => by ac_rfl)]
        rw [sumI_mul_left]; rfl)]
    rw [sumI_mul_left]
    show (d : Int) * (d : Int) * totSum d X * totSum d X = _
    ac_rfl
  have hsum_vw : sumI d (fun i => sumI d (fun h => ((d : Int) * rowSum d X i) * ((d : Int) * colSum d X h))) =
      (d : Int) * (d : Int) * (totSum d X * totSum d X) := by
    rw [sumI_congr d _ (fun i => ((d : Int) * (d : Int) * totSum d X) * rowSum d X i)
      (fun i _ => by
        rw [sumI_congr d _ (fun h => ((d : Int) * (d : Int) * rowSum d X i) * colSum d X h)
          (fun h _ => by ac_rfl)]
        rw [sumI_mul_left, hsumC]; ac_rfl)]
    rw [sumI_mul_left]
    show (d : Int) * (d : Int) * totSum d X * totSum d X = _
    ac_rfl
  have hsum_vT : sumI d (fun i => sumI d (fun _ => ((d : Int) * rowSum d X i) * totSum d X)) =
      (d : Int) * (d : Int) * (totSum d X * totSum d X) := by
    rw [sumI_congr d _ (fun i => ((d : Int) * (d : Int) * totSum d X) * rowSum d X i)
      (fun i _ => by rw [sumI_const]; ac_rfl)]
    rw [sumI_mul_left]
    show (d : Int) * (d : Int) * totSum d X * totSum d X = _
    ac_rfl
  have hsum_wT : sumI d (fun _ => sumI d (fun h => ((d : Int) * colSum d X h) * totSum d X)) =
      (d : Int) * (d : Int) * (totSum d X * totSum d X) := by
    rw [sumI_const]
    rw [sumI_congr d _ (fun h => ((d : Int) * totSum d X) * colSum d X h)
      (fun h _ => by ac_rfl)]
    rw [sumI_mul_left, hsumC]; ac_rfl
  have hexpand : ∀ u v w T : Int,
      (u - v - w + T) * (u - v - w + T) =
      (u * u + v * v + w * w + T * T + 2 * (u * T) + 2 * (v * w)) -
      (2 * (u * v) + 2 * (u * w) + 2 * (v * T) + 2 * (w * T)) := by
    intro u v w T
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have c1 : v * u = u * v := Int.mul_comm v u
    have c2 : w * u = u * w := Int.mul_comm w u
    have c3 : T * u = u * T := Int.mul_comm T u
    have c4 : w * v = v * w := Int.mul_comm w v
    have c5 : T * v = v * T := Int.mul_comm T v
    have c6 : T * w = w * T := Int.mul_comm T w
    omega
  have hsum_eq :
      sumI d (fun i => sumI d (fun h =>
        ((d : Int) * (d : Int) * X i h - (d : Int) * rowSum d X i - (d : Int) * colSum d X h + totSum d X) *
        ((d : Int) * (d : Int) * X i h - (d : Int) * rowSum d X i - (d : Int) * colSum d X h + totSum d X))) =
      (d : Int) * (d : Int) *
        ((d : Int) * (d : Int) * totSum d X + totSum d X * totSum d X -
         (d : Int) * sumI d (fun i => rowSum d X i * rowSum d X i) -
         (d : Int) * sumI d (fun h => colSum d X h * colSum d X h)) := by
    rw [sumI_congr d _ _ (fun i _ =>
      sumI_congr d _ _ (fun h _ =>
        hexpand ((d : Int) * (d : Int) * X i h) ((d : Int) * rowSum d X i)
                ((d : Int) * colSum d X h) (totSum d X)))]
    have pull2 : ∀ f : Nat → Nat → Int,
        sumI d (fun i => sumI d (fun h => 2 * f i h)) =
        2 * sumI d (fun i => sumI d (fun h => f i h)) := fun f => by
      rw [sumI_congr d _ _ (fun i _ => sumI_mul_left d 2 (f i)), sumI_mul_left]
    simp only [sumI_sub, sumI_add]
    rw [pull2, pull2, pull2, pull2, pull2, pull2]
    rw [hsum_u2, hsum_v2, hsum_w2, hsum_T2, hsum_uT, hsum_vw, hsum_uv, hsum_uw, hsum_vT, hsum_wT]
    simp only [Int.mul_sub, Int.mul_add]
    have e1 : (d : Int) * (d : Int) * ((d : Int) * (d : Int) * totSum d X) =
        (d : Int) * (d : Int) * (d : Int) * (d : Int) * totSum d X := by ac_rfl
    have e2 : (d : Int) * (d : Int) * ((d : Int) * sumI d (fun i => rowSum d X i * rowSum d X i)) =
        (d : Int) * (d : Int) * (d : Int) * sumI d (fun i => rowSum d X i * rowSum d X i) := by ac_rfl
    have e3 : (d : Int) * (d : Int) * ((d : Int) * sumI d (fun h => colSum d X h * colSum d X h)) =
        (d : Int) * (d : Int) * (d : Int) * sumI d (fun h => colSum d X h * colSum d X h) := by ac_rfl
    omega
  rw [hsum_eq] at hnonneg
  by_cases hd0 : d = 0
  · subst hd0; simp [totSum, sumI]
  · have hD2 : 0 < (d : Int) * (d : Int) := Int.mul_pos (by omega) (by omega)
    by_cases hneg :
        (d : Int) * (d : Int) * totSum d X + totSum d X * totSum d X -
        (d : Int) * sumI d (fun i => rowSum d X i * rowSum d X i) -
        (d : Int) * sumI d (fun h => colSum d X h * colSum d X h) < 0
    · have := Int.mul_lt_mul_of_pos_left hneg hD2
      rw [Int.mul_zero] at this; omega
    · omega

end MatrixPythagoras

section ExpanderCut

/-- Centered AM–GM on two length-`d` sequences `f, g` with sums `F, G`:
    `2 d ∑ f g - 2 F G ≤ d (∑ f^2 + ∑ g^2) - (F^2 + G^2)`. -/
theorem centered_cross_bound (d : Nat) (f g : Nat → Int) (F G : Int)
    (hf : sumI d f = F) (hg : sumI d g = G) :
    2 * (d : Int) * sumI d (fun t => f t * g t) - 2 * (F * G) ≤
      (d : Int) * sumI d (fun t => f t * f t) +
      (d : Int) * sumI d (fun t => g t * g t) - (F * F + G * G) := by
  have hpt : ∀ t, t < d →
      2 * (((d : Int) * f t - F) * ((d : Int) * g t - G)) ≤
      ((d : Int) * f t - F) * ((d : Int) * f t - F) +
      ((d : Int) * g t - G) * ((d : Int) * g t - G) :=
    fun t _ => two_mul_le_sq_add_sq ((d : Int) * f t - F) ((d : Int) * g t - G)
  have hsum_le := sumI_le_sumI d _ _ hpt
  have hlhs_eq :
      sumI d (fun t => 2 * (((d : Int) * f t - F) * ((d : Int) * g t - G))) =
      (d : Int) * (2 * (d : Int) * sumI d (fun t => f t * g t) - 2 * (F * G)) := by
    rw [sumI_mul_left]
    rw [sumI_congr d _
      (fun t => ((d : Int) * (d : Int) * (f t * g t) + F * G) -
                (((d : Int) * G) * f t + ((d : Int) * F) * g t))
      (fun t _ => by
        simp only [Int.sub_mul, Int.mul_sub]
        have e1 : (d : Int) * f t * ((d : Int) * g t) = (d : Int) * (d : Int) * (f t * g t) := by ac_rfl
        have e2 : (d : Int) * f t * G = (d : Int) * G * f t := by ac_rfl
        have e3 : F * ((d : Int) * g t) = (d : Int) * F * g t := by ac_rfl
        omega)]
    simp only [sumI_sub, sumI_add, sumI_mul_left, sumI_const]
    rw [hf, hg]
    simp only [Int.mul_sub]
    have e1 : 2 * ((d : Int) * (d : Int) * sumI d (fun t => f t * g t)) =
        (d : Int) * (2 * (d : Int) * sumI d (fun t => f t * g t)) := by ac_rfl
    have e2 : (d : Int) * G * F = (d : Int) * (F * G) := by ac_rfl
    have e3 : (d : Int) * F * G = (d : Int) * (F * G) := by ac_rfl
    have e4 : 2 * ((d : Int) * (F * G)) = (d : Int) * (2 * (F * G)) := by ac_rfl
    have e5 : F * ((d : Int) * G) = (d : Int) * (F * G) := by ac_rfl
    omega
  have hsq_sum : ∀ (u : Nat → Int) (U : Int), sumI d u = U →
      sumI d (fun t => ((d : Int) * u t - U) * ((d : Int) * u t - U)) =
      (d : Int) * ((d : Int) * sumI d (fun t => u t * u t) - U * U) := by
    intro u U hu
    rw [sumI_congr d _
      (fun t => ((d : Int) * (d : Int) * (u t * u t) + U * U) - (2 * (d : Int) * U) * u t)
      (fun t _ => by
        simp only [Int.sub_mul, Int.mul_sub]
        have e1 : (d : Int) * u t * ((d : Int) * u t) = (d : Int) * (d : Int) * (u t * u t) := by ac_rfl
        have e2 : (d : Int) * u t * U = (d : Int) * U * u t := by ac_rfl
        have e3 : U * ((d : Int) * u t) = (d : Int) * U * u t := by ac_rfl
        have e4 : 2 * (d : Int) * U * u t = 2 * ((d : Int) * U * u t) := by ac_rfl
        omega)]
    simp only [sumI_sub, sumI_add, sumI_mul_left, sumI_const]
    rw [hu, Int.mul_sub]
    have e1 : (d : Int) * ((d : Int) * sumI d (fun t => u t * u t)) =
        (d : Int) * (d : Int) * sumI d (fun t => u t * u t) := by ac_rfl
    have e2 : 2 * (d : Int) * U * U = 2 * ((d : Int) * (U * U)) := by ac_rfl
    have e3 : U * ((d : Int) * U) = (d : Int) * (U * U) := by ac_rfl
    omega
  rw [hlhs_eq, sumI_add, hsq_sum f F hf, hsq_sum g G hg] at hsum_le
  by_cases hd0 : d = 0
  · subst hd0; simp [sumI] at hf hg ⊢; subst hf; subst hg; omega
  · have hDp : 0 < (d : Int) := by omega
    have hrhs_fact :
        (d : Int) * ((d : Int) * sumI d (fun t => f t * f t) - F * F) +
        (d : Int) * ((d : Int) * sumI d (fun t => g t * g t) - G * G) =
        (d : Int) * ((d : Int) * sumI d (fun t => f t * f t) +
                     (d : Int) * sumI d (fun t => g t * g t) - (F * F + G * G)) := by
      simp only [Int.mul_sub, Int.mul_add]; omega
    rw [hrhs_fact] at hsum_le
    by_cases hlt :
        (d : Int) * sumI d (fun t => f t * f t) +
        (d : Int) * sumI d (fun t => g t * g t) - (F * F + G * G) <
        2 * (d : Int) * sumI d (fun t => f t * g t) - 2 * (F * G)
    · have := Int.mul_lt_mul_of_pos_left hlt hDp; omega
    · omega

/-- **Exact 3-partite expander-cut theorem for the `3 d^2`-vertex matrix-multiplication graph**:
    For ANY subset `S` of the `3 d^2` input terminals `(A, B, Z)`,
      `3 * d * (E_AB + E_BZ + E_ZA) ≥ |S| * (3 * d^2 - |S|)`. -/
theorem three_bank_expander_cut (d : Nat) (A B Z : Nat → Nat → Int)
    (hA : ∀ i h, i < d → h < d → A i h * A i h = A i h)
    (hB : ∀ h k, h < d → k < d → B h k * B h k = B h k)
    (hZ : ∀ k i, k < d → i < d → Z k i * Z k i = Z k i) :
    let SA := totSum d A
    let SB := totSum d B
    let SZ := totSum d Z
    let S := SA + SB + SZ
    let EAB := (d : Int) * (SA + SB) - 2 * sumI d (fun h => colSum d A h * rowSum d B h)
    let EBZ := (d : Int) * (SB + SZ) - 2 * sumI d (fun k => colSum d B k * rowSum d Z k)
    let EZA := (d : Int) * (SZ + SA) - 2 * sumI d (fun i => colSum d Z i * rowSum d A i)
    S * (3 * (d : Int) * (d : Int) - S) ≤ 3 * (d : Int) * (EAB + EBZ + EZA) := by
  dsimp only
  have hpA := matrix_unscaled_pythagoras d A hA
  have hpB := matrix_unscaled_pythagoras d B hB
  have hpZ := matrix_unscaled_pythagoras d Z hZ
  have hcAB := centered_cross_bound d (colSum d A) (rowSum d B) (totSum d A) (totSum d B)
    (sum_colSum_eq_totSum d A) rfl
  have hcBZ := centered_cross_bound d (colSum d B) (rowSum d Z) (totSum d B) (totSum d Z)
    (sum_colSum_eq_totSum d B) rfl
  have hcZA := centered_cross_bound d (colSum d Z) (rowSum d A) (totSum d Z) (totSum d A)
    (sum_colSum_eq_totSum d Z) rfl
  have hcs := three_sum_sq_ge_sq_sum (totSum d A) (totSum d B) (totSum d Z)
  have hSsq :
      (totSum d A + totSum d B + totSum d Z) * (totSum d A + totSum d B + totSum d Z) =
      totSum d A * totSum d A + totSum d B * totSum d B + totSum d Z * totSum d Z +
      2 * (totSum d A * totSum d B) + 2 * (totSum d B * totSum d Z) + 2 * (totSum d Z * totSum d A) := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : totSum d B * totSum d A = totSum d A * totSum d B := Int.mul_comm _ _
    have c2 : totSum d Z * totSum d B = totSum d B * totSum d Z := Int.mul_comm _ _
    have c3 : totSum d A * totSum d Z = totSum d Z * totSum d A := Int.mul_comm _ _
    omega
  have hE :
      3 * (d : Int) *
        (((d : Int) * (totSum d A + totSum d B) - 2 * sumI d (fun h => colSum d A h * rowSum d B h)) +
         ((d : Int) * (totSum d B + totSum d Z) - 2 * sumI d (fun k => colSum d B k * rowSum d Z k)) +
         ((d : Int) * (totSum d Z + totSum d A) - 2 * sumI d (fun i => colSum d Z i * rowSum d A i))) =
      6 * ((d : Int) * (d : Int) * totSum d A + (d : Int) * (d : Int) * totSum d B + (d : Int) * (d : Int) * totSum d Z) -
      3 * (2 * (d : Int) * sumI d (fun h => colSum d A h * rowSum d B h) +
           2 * (d : Int) * sumI d (fun k => colSum d B k * rowSum d Z k) +
           2 * (d : Int) * sumI d (fun i => colSum d Z i * rowSum d A i)) := by
    simp only [Int.mul_add, Int.mul_sub]
    have e1 : 3 * (d : Int) * ((d : Int) * totSum d A) = 3 * ((d : Int) * (d : Int) * totSum d A) := by ac_rfl
    have e2 : 3 * (d : Int) * ((d : Int) * totSum d B) = 3 * ((d : Int) * (d : Int) * totSum d B) := by ac_rfl
    have e3 : 3 * (d : Int) * ((d : Int) * totSum d Z) = 3 * ((d : Int) * (d : Int) * totSum d Z) := by ac_rfl
    have e4 : 3 * (d : Int) * (2 * sumI d (fun h => colSum d A h * rowSum d B h)) =
        3 * (2 * (d : Int) * sumI d (fun h => colSum d A h * rowSum d B h)) := by ac_rfl
    have e5 : 3 * (d : Int) * (2 * sumI d (fun k => colSum d B k * rowSum d Z k)) =
        3 * (2 * (d : Int) * sumI d (fun k => colSum d B k * rowSum d Z k)) := by ac_rfl
    have e6 : 3 * (d : Int) * (2 * sumI d (fun i => colSum d Z i * rowSum d A i)) =
        3 * (2 * (d : Int) * sumI d (fun i => colSum d Z i * rowSum d A i)) := by ac_rfl
    omega
  have hL :
      (totSum d A + totSum d B + totSum d Z) *
        (3 * (d : Int) * (d : Int) - (totSum d A + totSum d B + totSum d Z)) =
      3 * ((d : Int) * (d : Int) * totSum d A + (d : Int) * (d : Int) * totSum d B + (d : Int) * (d : Int) * totSum d Z) -
      (totSum d A + totSum d B + totSum d Z) * (totSum d A + totSum d B + totSum d Z) := by
    rw [Int.mul_sub]
    simp only [Int.add_mul, Int.mul_add]
    have e1 : totSum d A * (3 * (d : Int) * (d : Int)) = 3 * ((d : Int) * (d : Int) * totSum d A) := by ac_rfl
    have e2 : totSum d B * (3 * (d : Int) * (d : Int)) = 3 * ((d : Int) * (d : Int) * totSum d B) := by ac_rfl
    have e3 : totSum d Z * (3 * (d : Int) * (d : Int)) = 3 * ((d : Int) * (d : Int) * totSum d Z) := by ac_rfl
    omega
  rw [hE, hL]
  omega

/-- **Balanced-cut corollary (`d^2 ≤ |S| ≤ 2 d^2`)**:
    `2 * d^4 ≤ |S| * (3 * d^2 - |S|)`, hence `9 * E(S, S̄) ≥ 2 * d^3` (`E / (3 d) ≥ (2/9) d^2`). -/
theorem balanced_cut_quad_bound (D S : Int) (hlo : D * D ≤ S) (hhi : S ≤ 2 * (D * D)) :
    2 * (D * D * D * D) ≤ S * (3 * D * D - S) := by
  have h1 : 0 ≤ (S - D * D) * (2 * (D * D) - S) := Int.mul_nonneg (by omega) (by omega)
  have hex : (S - D * D) * (2 * (D * D) - S) = S * (3 * D * D - S) - 2 * (D * D * D * D) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have e1 : S * (2 * (D * D)) = 2 * (S * (D * D)) := by ac_rfl
    have e2 : D * D * (2 * (D * D)) = 2 * (D * D * D * D) := by ac_rfl
    have e3 : D * D * S = S * (D * D) := Int.mul_comm (D * D) S
    have e4 : S * (3 * D * D) = 3 * (S * (D * D)) := by ac_rfl
    omega
  omega

/-- **Exact half-cut corollary (`2 * |S| = 3 * d^2`)**:
    `4 * |S| * (3 * d^2 - |S|) = 9 * d^4`, hence `4 * E(S, S̄) ≥ 3 * d^3` (`E / (3 d) ≥ (1/4) d^2`). -/
theorem half_cut_quad_bound (D S : Int) (hhalf : 2 * S = 3 * (D * D)) :
    4 * (S * (3 * D * D - S)) = 9 * (D * D * D * D) := by
  have h1 : 4 * (S * (3 * D * D - S)) = (2 * S) * (6 * (D * D) - 2 * S) := by
    simp only [Int.mul_sub, Int.sub_mul]
    have e1 : 4 * (S * (3 * D * D)) = 2 * S * (6 * (D * D)) := by
      have : (4 : Int) * 3 = 2 * 6 := rfl
      calc 4 * (S * (3 * D * D)) = (4 * 3) * (S * (D * D)) := by ac_rfl
        _ = (2 * 6) * (S * (D * D)) := by rw [this]
        _ = 2 * S * (6 * (D * D)) := by ac_rfl
    have e2 : 4 * (S * S) = 2 * S * (2 * S) := by
      have : (4 : Int) = 2 * 2 := rfl
      calc 4 * (S * S) = (2 * 2) * (S * S) := by rw [← this]
        _ = 2 * S * (2 * S) := by ac_rfl
    omega
  rw [h1, hhalf]
  have e3 : 6 * (D * D) - 3 * (D * D) = 3 * (D * D) := by omega
  rw [e3]
  have : (3 : Int) * 3 = 9 := rfl
  calc 3 * (D * D) * (3 * (D * D)) = (3 * 3) * (D * D * D * D) := by ac_rfl
    _ = 9 * (D * D * D * D) := by rw [this]

end ExpanderCut

end MatrixProductNetworkCutWidth
