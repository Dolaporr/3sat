import Std

namespace LoomisWhitneyAndBasisDiscrepancy

/-!
# Discrete 3D Loomis–Whitney Inequality, Unmaterialized Query Bound, and Biased Basis-Alignment Discrepancy

Pure Lean 4 (no Mathlib, zero `sorry`) formalization of:
1. **Discrete 3D Loomis–Whitney inequality (`loomis_whitney_3d`)**:
   For arbitrary finite dimensions `B1 B2 B3` and arbitrary indicator predicates
   `SU`, `SV`, `SW`,
     `cardE ^ 2 ≤ cardSU * cardSV * cardSW`.
2. **Cubic AM–GM and sparsity-moment bound (`am_gm_3_nat`, `term_lw_amgm`)**:
   `27 * cardE ^ 2 ≤ (cardSU + cardSV + cardSW) ^ 3`.
3. **Zero-log-loss bucketed unmaterialized query lower bound (`bucket_query_lower_bound`)**:
   For any partition of rank terms into dyadic sparsity buckets `(W_k, R_k, s_k, q_k)` with
   `s_k ≥ 3`, `27 * W_k ^ 2 ≤ 8 * R_k ^ 2 * s_k ^ 3`, and `R_k * s_k ^ 2 ≤ q_k ^ 2`,
     `3 * (∑_k W_k) ≤ (∑_k q_k) ^ 2`.
4. **Biased basis-alignment static-signing discrepancy bound (`basis_alignment_quad_max`,
   `walsh_sum_zero`)**:
   - Nontrivial Walsh characters over `Bool^n` sum to exactly `0`.
   - If `r3 * u * v ≤ M * v^2 + D * u^2` for all `0 < u ≤ v` (with `r3 ≥ 1`, `D ≤ R - r3`,
     `r3 ≤ R`), then `r3 ^ 2 ≤ 4 * R * M`.
-/

section Helpers

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_le_sumRange (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Nat.mul_add]

theorem sumRange_mul_right (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Nat.add_mul]

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih => simp [sumRange, ih]

theorem sq_le_sq_iff_le {x y : Nat} (h : x * x ≤ y * y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : y < x := by omega
    have h1 : y * y ≤ y * x := Nat.mul_le_mul_left y (by omega)
    have h2 : y * x < x * x := Nat.mul_lt_mul_of_pos_right hlt (by omega)
    omega

theorem sumRange_sq_expand (n : Nat) (f : Nat → Nat) :
    sumRange n f * sumRange n f =
      sumRange n (fun i => sumRange n (fun j => f i * f j)) := by
  have hgen : ∀ m, sumRange m f * sumRange n f =
      sumRange m (fun i => sumRange n (fun j => f i * f j)) := by
    intro m
    induction m with
    | zero => simp [sumRange]
    | succ k ih =>
      simp only [sumRange, Nat.add_mul, ih, sumRange_mul_left]
  exact hgen n

end Helpers

section LoomisWhitney

variable (B1 B2 B3 : Nat) (SU SV SW : Nat → Nat → Bool)

def b2n (b : Bool) : Nat := if b then 1 else 0

def degU (i : Nat) : Nat := sumRange B2 (fun h => b2n (SU i h))
def degW (i : Nat) : Nat := sumRange B3 (fun k => b2n (SW i k))

def cardSU : Nat := sumRange B1 (fun i => degU B2 SU i)
def cardSV : Nat := sumRange B2 (fun h => sumRange B3 (fun k => b2n (SV h k)))
def cardSW : Nat := sumRange B1 (fun i => degW B3 SW i)

def sliceE (i : Nat) : Nat :=
  sumRange B2 (fun h => sumRange B3 (fun k => b2n (SU i h && SV h k && SW i k)))

def cardE : Nat := sumRange B1 (fun i => sliceE B2 B3 SU SV SW i)

theorem sliceE_le_prod (i : Nat) :
    sliceE B2 B3 SU SV SW i ≤ degU B2 SU i * degW B3 SW i := by
  unfold sliceE degU degW
  have h1 : ∀ h, h < B2 →
      sumRange B3 (fun k => b2n (SU i h && SV h k && SW i k)) ≤
        b2n (SU i h) * sumRange B3 (fun k => b2n (SW i k)) := by
    intro h _
    cases hsu : SU i h with
    | false =>
      have hz : sumRange B3 (fun k => b2n (false && SV h k && SW i k)) = 0 := by
        simpa [b2n] using sumRange_zero B3
      rw [hz]
      exact Nat.zero_le _
    | true =>
      have h1b : b2n true = 1 := rfl
      rw [h1b, Nat.one_mul]
      apply sumRange_le_sumRange
      intro k _
      cases SV h k <;> cases SW i k <;> simp [b2n]
  have hsum := sumRange_le_sumRange B2 _ _ h1
  rw [sumRange_mul_right] at hsum
  exact hsum

theorem sliceE_le_cardSV (i : Nat) :
    sliceE B2 B3 SU SV SW i ≤ cardSV B2 B3 SV := by
  unfold sliceE cardSV
  apply sumRange_le_sumRange
  intro h _
  apply sumRange_le_sumRange
  intro k _
  cases SU i h <;> cases SV h k <;> cases SW i k <;> simp [b2n]

theorem sliceE_sq_le (i : Nat) :
    sliceE B2 B3 SU SV SW i * sliceE B2 B3 SU SV SW i ≤
      cardSV B2 B3 SV * (degU B2 SU i * degW B3 SW i) :=
  Nat.mul_le_mul (sliceE_le_cardSV B2 B3 SU SV SW i) (sliceE_le_prod B2 B3 SU SV SW i)

theorem four_mul_le_sq_add (x y : Nat) : 4 * x * y ≤ (x + y) * (x + y) := by
  by_cases h : x ≤ y
  · let d := y - x
    have hy : y = x + d := by omega
    rw [hy]
    have h1 : (x + (x + d)) * (x + (x + d)) =
        4 * (x * x) + 4 * (x * d) + d * d := by
      simp only [Nat.mul_add, Nat.add_mul]
      have hcomm : d * x = x * d := Nat.mul_comm d x
      omega
    have h2 : 4 * x * (x + d) = 4 * (x * x) + 4 * (x * d) := by
      simp only [Nat.mul_add, Nat.mul_assoc]
    omega
  · let d := x - y
    have hx : x = y + d := by omega
    rw [hx]
    have h1 : (y + d + y) * (y + d + y) =
        4 * (y * y) + 4 * (y * d) + d * d := by
      simp only [Nat.mul_add, Nat.add_mul]
      have hcomm : d * y = y * d := Nat.mul_comm d y
      omega
    have h2 : 4 * (y + d) * y = 4 * (y * y) + 4 * (y * d) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      have hcomm : d * y = y * d := Nat.mul_comm d y
      omega
    omega

theorem two_mul_slice_prod_le (i j : Nat) :
    2 * (sliceE B2 B3 SU SV SW i * sliceE B2 B3 SU SV SW j) ≤
      cardSV B2 B3 SV * (degU B2 SU i * degW B3 SW j + degU B2 SU j * degW B3 SW i) := by
  apply sq_le_sq_iff_le
  let ei := sliceE B2 B3 SU SV SW i
  let ej := sliceE B2 B3 SU SV SW j
  let S := cardSV B2 B3 SV
  let ai := degU B2 SU i
  let aj := degU B2 SU j
  let ci := degW B3 SW i
  let cj := degW B3 SW j
  change (2 * (ei * ej)) * (2 * (ei * ej)) ≤
    (S * (ai * cj + aj * ci)) * (S * (ai * cj + aj * ci))
  have hi : ei * ei ≤ S * (ai * ci) := sliceE_sq_le B2 B3 SU SV SW i
  have hj : ej * ej ≤ S * (aj * cj) := sliceE_sq_le B2 B3 SU SV SW j
  have h1 : (2 * (ei * ej)) * (2 * (ei * ej)) = 4 * (ei * ei) * (ej * ej) := by
    have h22 : 2 * 2 = 4 := rfl
    calc (2 * (ei * ej)) * (2 * (ei * ej))
        = (2 * 2) * (ei * ei) * (ej * ej) := by ac_rfl
      _ = 4 * (ei * ei) * (ej * ej) := by rw [h22]
  have h2 : 4 * (ei * ei) * (ej * ej) ≤ 4 * (S * (ai * ci)) * (S * (aj * cj)) := by
    have ha := Nat.mul_le_mul hi hj
    have hb := Nat.mul_le_mul_left 4 ha
    simpa [Nat.mul_assoc] using hb
  have h3 : 4 * (S * (ai * ci)) * (S * (aj * cj)) =
      (S * S) * (4 * (ai * cj) * (aj * ci)) := by
    ac_rfl
  have h4 : 4 * (ai * cj) * (aj * ci) ≤ (ai * cj + aj * ci) * (ai * cj + aj * ci) :=
    four_mul_le_sq_add (ai * cj) (aj * ci)
  have h5 : (S * S) * (4 * (ai * cj) * (aj * ci)) ≤
      (S * (ai * cj + aj * ci)) * (S * (ai * cj + aj * ci)) := by
    have hm := Nat.mul_le_mul_left (S * S) h4
    have heq : (S * S) * ((ai * cj + aj * ci) * (ai * cj + aj * ci)) =
        (S * (ai * cj + aj * ci)) * (S * (ai * cj + aj * ci)) := by ac_rfl
    omega
  omega

/-- **Discrete 3D Loomis–Whitney inequality** in pure `Nat`:
    `(#E)^2 ≤ |SU| · |SV| · |SW|`. -/
theorem loomis_whitney_3d :
    cardE B1 B2 B3 SU SV SW * cardE B1 B2 B3 SU SV SW ≤
      cardSU B1 B2 SU * cardSV B2 B3 SV * cardSW B1 B3 SW := by
  let S := cardSV B2 B3 SV
  have hstep :
      2 * (cardE B1 B2 B3 SU SV SW * cardE B1 B2 B3 SU SV SW) ≤
        2 * (cardSU B1 B2 SU * S * cardSW B1 B3 SW) := by
    unfold cardE
    rw [sumRange_sq_expand]
    rw [← sumRange_mul_left]
    have hinner :
        sumRange B1 (fun i => 2 * sumRange B1 (fun j =>
          sliceE B2 B3 SU SV SW i * sliceE B2 B3 SU SV SW j)) ≤
        sumRange B1 (fun i => sumRange B1 (fun j =>
          S * (degU B2 SU i * degW B3 SW j + degU B2 SU j * degW B3 SW i))) := by
      apply sumRange_le_sumRange
      intro i _
      rw [← sumRange_mul_left]
      apply sumRange_le_sumRange
      intro j _
      exact two_mul_slice_prod_le B2 B3 SU SV SW i j
    have hrhs :
        sumRange B1 (fun i => sumRange B1 (fun j =>
          S * (degU B2 SU i * degW B3 SW j + degU B2 SU j * degW B3 SW i))) =
        2 * (cardSU B1 B2 SU * S * cardSW B1 B3 SW) := by
      have h1 : ∀ i,
          sumRange B1 (fun j =>
            S * (degU B2 SU i * degW B3 SW j + degU B2 SU j * degW B3 SW i)) =
          S * (degU B2 SU i * cardSW B1 B3 SW + cardSU B1 B2 SU * degW B3 SW i) := by
        intro i
        rw [sumRange_mul_left, sumRange_add, sumRange_mul_left, sumRange_mul_right]
        rfl
      have h2 :
          sumRange B1 (fun i =>
            sumRange B1 (fun j =>
              S * (degU B2 SU i * degW B3 SW j + degU B2 SU j * degW B3 SW i))) =
          sumRange B1 (fun i =>
            S * (degU B2 SU i * cardSW B1 B3 SW + cardSU B1 B2 SU * degW B3 SW i)) := by
        have hgen : ∀ m,
            sumRange m (fun i =>
              sumRange B1 (fun j =>
                S * (degU B2 SU i * degW B3 SW j + degU B2 SU j * degW B3 SW i))) =
            sumRange m (fun i =>
              S * (degU B2 SU i * cardSW B1 B3 SW + cardSU B1 B2 SU * degW B3 SW i)) := by
          intro m
          induction m with
          | zero => simp [sumRange]
          | succ k ih => simp only [sumRange, ih, h1 k]
        exact hgen B1
      rw [h2, sumRange_mul_left, sumRange_add, sumRange_mul_right, sumRange_mul_left]
      unfold cardSU cardSW
      let A := sumRange B1 (fun i => degU B2 SU i)
      let C := sumRange B1 (fun i => degW B3 SW i)
      change S * (A * C + A * C) = 2 * (A * S * C)
      have h2ac : A * C + A * C = 2 * (A * C) := by omega
      rw [h2ac]
      ac_rfl
    omega
  exact Nat.le_of_mul_le_mul_left hstep (by omega)

end LoomisWhitney

section SparsityAndBuckets

/-- Pure `Nat` cubic AM–GM in sorted order `a ≤ b ≤ c`:
    `(3a + 2x + y)^3 - 27 a(a+x)(a+x+y) = 9 a (x^2 + x y + y^2) + (2x + y)^3 ≥ 0`. -/
theorem am_gm_3_sorted (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    27 * a * b * c ≤ (a + b + c) ^ 3 := by
  let x := b - a
  let y := c - b
  have hb : b = a + x := by omega
  have hc : c = a + x + y := by omega
  rw [hb, hc]
  have hpow : (a + (a + x) + (a + x + y)) ^ 3 =
      (3 * a + (2 * x + y)) * (3 * a + (2 * x + y)) * (3 * a + (2 * x + y)) := by
    have hsum : a + (a + x) + (a + x + y) = 3 * a + (2 * x + y) := by omega
    rw [hsum]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [hpow]
  let z := 2 * x + y
  change 27 * a * (a + x) * (a + x + y) ≤ (3 * a + z) * (3 * a + z) * (3 * a + z)
  have hlhs : 27 * a * (a + x) * (a + x + y) =
      27 * (a * a * a) + 27 * (a * a * z) + 27 * (a * (x * x + x * y)) := by
    have h1 : (a + x) * (a + x + y) = a * a + a * z + (x * x + x * y) := by
      have hz : z = 2 * x + y := rfl
      rw [hz]
      simp only [Nat.mul_add, Nat.add_mul]
      have hc1 : x * a = a * x := Nat.mul_comm x a
      have hc2 : y * a = a * y := Nat.mul_comm y a
      have h2x : a * (2 * x) = 2 * (a * x) := by ac_rfl
      omega
    rw [Nat.mul_assoc (27 * a), h1]
    simp only [Nat.mul_add, Nat.mul_assoc]
  have hrhs : (3 * a + z) * (3 * a + z) * (3 * a + z) =
      27 * (a * a * a) + 27 * (a * a * z) + 9 * (a * (z * z)) + z * z * z := by
    have hsq : (3 * a + z) * (3 * a + z) = 9 * (a * a) + 6 * (a * z) + z * z := by
      simp only [Nat.mul_add, Nat.add_mul]
      have h9 : 3 * a * (3 * a) = 9 * (a * a) := by
        have : 3 * 3 = 9 := rfl
        calc 3 * a * (3 * a) = (3 * 3) * (a * a) := by ac_rfl
          _ = 9 * (a * a) := by rw [this]
      have h31 : 3 * a * z = 3 * (a * z) := by ac_rfl
      have h32 : z * (3 * a) = 3 * (a * z) := by ac_rfl
      omega
    rw [hsq]
    simp only [Nat.mul_add, Nat.add_mul]
    have t1 : 9 * (a * a) * (3 * a) = 27 * (a * a * a) := by
      have : 9 * 3 = 27 := rfl
      calc 9 * (a * a) * (3 * a) = (9 * 3) * (a * a * a) := by ac_rfl
        _ = 27 * (a * a * a) := by rw [this]
    have t2 : 9 * (a * a) * z = 9 * (a * a * z) := by ac_rfl
    have t3 : 6 * (a * z) * (3 * a) = 18 * (a * a * z) := by
      have : 6 * 3 = 18 := rfl
      calc 6 * (a * z) * (3 * a) = (6 * 3) * (a * a * z) := by ac_rfl
        _ = 18 * (a * a * z) := by rw [this]
    have t4 : 6 * (a * z) * z = 6 * (a * (z * z)) := by ac_rfl
    have t5 : z * z * (3 * a) = 3 * (a * (z * z)) := by ac_rfl
    omega
  have hmid : 3 * (x * x + x * y) ≤ z * z := by
    have hz : z = 2 * x + y := rfl
    rw [hz]
    simp only [Nat.mul_add, Nat.add_mul]
    have h4 : 2 * x * (2 * x) = 4 * (x * x) := by
      have : 2 * 2 = 4 := rfl
      calc 2 * x * (2 * x) = (2 * 2) * (x * x) := by ac_rfl
        _ = 4 * (x * x) := by rw [this]
    have h21 : 2 * x * y = 2 * (x * y) := by ac_rfl
    have h22 : y * (2 * x) = 2 * (x * y) := by ac_rfl
    omega
  have hmid9 : 27 * (a * (x * x + x * y)) ≤ 9 * (a * (z * z)) := by
    have hm := Nat.mul_le_mul_left (9 * a) hmid
    have hl : 9 * a * (3 * (x * x + x * y)) = 27 * (a * (x * x + x * y)) := by
      have : 9 * 3 = 27 := rfl
      calc 9 * a * (3 * (x * x + x * y)) = (9 * 3) * (a * (x * x + x * y)) := by ac_rfl
        _ = 27 * (a * (x * x + x * y)) := by rw [this]
    have hr : 9 * a * (z * z) = 9 * (a * (z * z)) := by ac_rfl
    omega
  omega

/-- Pure `Nat` cubic AM–GM: `27 * a * b * c ≤ (a + b + c)^3`. -/
theorem am_gm_3_nat (a b c : Nat) : 27 * a * b * c ≤ (a + b + c) ^ 3 := by
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · exact am_gm_3_sorted a b c hab hbc
    · by_cases hac : a ≤ c
      · have h := am_gm_3_sorted a c b hac (by omega)
        have hm : 27 * a * b * c = 27 * a * c * b := by ac_rfl
        have hs : a + b + c = a + c + b := by omega
        rw [hm, hs]; exact h
      · have h := am_gm_3_sorted c a b (by omega) hab
        have hm : 27 * a * b * c = 27 * c * a * b := by ac_rfl
        have hs : a + b + c = c + a + b := by omega
        rw [hm, hs]; exact h
  · by_cases hac : a ≤ c
    · have h := am_gm_3_sorted b a c (by omega) hac
      have hm : 27 * a * b * c = 27 * b * a * c := by ac_rfl
      have hs : a + b + c = b + a + c := by omega
      rw [hm, hs]; exact h
    · by_cases hbc : b ≤ c
      · have h := am_gm_3_sorted b c a hbc (by omega)
        have hm : 27 * a * b * c = 27 * b * c * a := by ac_rfl
        have hs : a + b + c = b + c + a := by omega
        rw [hm, hs]; exact h
      · have h := am_gm_3_sorted c b a (by omega) (by omega)
        have hm : 27 * a * b * c = 27 * c * b * a := by ac_rfl
        have hs : a + b + c = c + b + a := by omega
        rw [hm, hs]; exact h

/-- Combined Loomis–Whitney + AM–GM sparsity-moment bound per rank-1 term:
    `27 * (#E)^2 ≤ (|SU| + |SV| + |SW|)^3`. -/
theorem term_lw_amgm (B1 B2 B3 : Nat) (SU SV SW : Nat → Nat → Bool) :
    27 * (cardE B1 B2 B3 SU SV SW * cardE B1 B2 B3 SU SV SW) ≤
      (cardSU B1 B2 SU + cardSV B2 B3 SV + cardSW B1 B3 SW) ^ 3 := by
  have hlw := loomis_whitney_3d B1 B2 B3 SU SV SW
  have ham := am_gm_3_nat (cardSU B1 B2 SU) (cardSV B2 B3 SV) (cardSW B1 B3 SW)
  have hmul := Nat.mul_le_mul_left 27 hlw
  have hassoc : 27 * (cardSU B1 B2 SU * cardSV B2 B3 SV * cardSW B1 B3 SW) =
      27 * cardSU B1 B2 SU * cardSV B2 B3 SV * cardSW B1 B3 SW := by ac_rfl
  omega

/-- Per-bucket pure-`Nat` bound: if `s ≥ 3`, `27 * W^2 ≤ 8 * R^2 * s^3`, and `R * s^2 ≤ q^2`,
    then `3 * W ≤ q^2` (using `8 * s^3 ≤ 3 * s^4` for `s ≥ 3`). -/
theorem bucket_single_bound (W R s q : Nat)
    (hs : 3 ≤ s)
    (hW : 27 * (W * W) ≤ 8 * (R * R) * (s * s * s))
    (hq : R * (s * s) ≤ q * q) :
    3 * W ≤ q * q := by
  have hs4 : 8 * (s * s * s) ≤ 3 * (s * s * s * s) := by
    have h3 : 8 ≤ 3 * s := by omega
    have hmul := Nat.mul_le_mul_right (s * s * s) h3
    have heq : (3 * s) * (s * s * s) = 3 * (s * s * s * s) := by ac_rfl
    omega
  have h1 : 27 * (W * W) ≤ 3 * (R * R * (s * s * s * s)) := by
    have hmul := Nat.mul_le_mul_left (R * R) hs4
    have hl : R * R * (8 * (s * s * s)) = 8 * (R * R) * (s * s * s) := by ac_rfl
    have hr : R * R * (3 * (s * s * s * s)) = 3 * (R * R * (s * s * s * s)) := by ac_rfl
    omega
  have h2 : (3 * W) * (3 * W) ≤ (R * (s * s)) * (R * (s * s)) := by
    have hl : 3 * ((3 * W) * (3 * W)) = 27 * (W * W) := by
      have : (3 * W) * (3 * W) = 9 * (W * W) := by
        have h9 : 3 * 3 = 9 := rfl
        calc (3 * W) * (3 * W) = (3 * 3) * (W * W) := by ac_rfl
          _ = 9 * (W * W) := by rw [h9]
      omega
    have hr : R * R * (s * s * s * s) = (R * (s * s)) * (R * (s * s)) := by ac_rfl
    omega
  have h3 : 3 * W ≤ R * (s * s) := sq_le_sq_iff_le h2
  omega

/-- Sum of squares is bounded by square of sums for `Nat`. -/
theorem sum_sq_le_sq_sum (n : Nat) (q : Nat → Nat) :
    sumRange n (fun k => q k * q k) ≤ sumRange n q * sumRange n q := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, Nat.add_mul, Nat.mul_add]
    omega

/-- **Zero-log-loss bucketed unmaterialized query lower bound**:
    If `K` dyadic sparsity buckets cover `∑_{k < K} W_k` matrix-multiplication triples,
    with each bucket satisfying `s_k ≥ 3`, `27 * W_k^2 ≤ 8 * R_k^2 * s_k^3`, and `R_k * s_k^2 ≤ q_k^2`,
    then `3 * (∑_{k < K} W_k) ≤ (∑_{k < K} q_k)^2`. -/
theorem bucket_query_lower_bound (K : Nat) (W R s q : Nat → Nat)
    (hs : ∀ k, k < K → 3 ≤ s k)
    (hW : ∀ k, k < K → 27 * (W k * W k) ≤ 8 * (R k * R k) * (s k * s k * s k))
    (hq : ∀ k, k < K → R k * (s k * s k) ≤ q k * q k) :
    3 * sumRange K W ≤ sumRange K q * sumRange K q := by
  rw [← sumRange_mul_left]
  have h1 : sumRange K (fun k => 3 * W k) ≤ sumRange K (fun k => q k * q k) := by
    apply sumRange_le_sumRange
    intro k hk
    exact bucket_single_bound (W k) (R k) (s k) (q k) (hs k hk) (hW k hk) (hq k hk)
  have h2 := sum_sq_le_sq_sum K q
  omega

end SparsityAndBuckets

section BiasedBasisAlignment

def bitParity : Nat → Bool
  | 0 => false
  | n + 1 => xor (decide ((n + 1) % 2 = 1)) (bitParity ((n + 1) / 2))
termination_by n => n

def walshSign (u x : Nat) : Int :=
  if bitParity (u &&& x) then -1 else 1

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih => simp only [sumInt, ih]; omega

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih => simp [sumInt, ih]

theorem sumInt_split_pow2 (m : Nat) (f : Nat → Int) :
    sumInt (2 ^ (m + 1)) f =
      sumInt (2 ^ m) (fun x => f (2 * x) + f (2 * x + 1)) := by
  have hgen : ∀ k, sumInt (2 * k) f = sumInt k (fun x => f (2 * x) + f (2 * x + 1)) := by
    intro k
    induction k with
    | zero => simp [sumInt]
    | succ j ih =>
      have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [h2]
      simp only [sumInt, ih]
      omega
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  exact hgen (2 ^ m)

theorem bitParity_two_mul (k : Nat) : bitParity (2 * k) = bitParity k := by
  cases k with
  | zero => simp [bitParity]
  | succ j =>
    have hpos : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [hpos]
    conv => lhs; rw [bitParity]
    have hmod : (2 * j + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    simp [hmod, hdiv]

theorem bitParity_two_mul_add_one (k : Nat) : bitParity (2 * k + 1) = !(bitParity k) := by
  conv => lhs; rw [bitParity]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hmod, hdiv]

theorem land_two_mul (u x : Nat) : u &&& (2 * x) = 2 * ((u / 2) &&& x) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_and, Nat.testBit_zero]
  | succ j =>
    simp only [Nat.testBit_and]
    have h1 : (2 * x).testBit (j + 1) = x.testBit j := by
      rw [Nat.testBit_succ]; simp [show (2 * x) / 2 = x by omega]
    have h2 : (2 * ((u / 2) &&& x)).testBit (j + 1) = ((u / 2) &&& x).testBit j := by
      rw [Nat.testBit_succ]; simp [show (2 * ((u / 2) &&& x)) / 2 = (u / 2) &&& x by omega]
    rw [h1, h2, Nat.testBit_and, Nat.testBit_div_two]

theorem land_two_mul_add_one (u x : Nat) :
    u &&& (2 * x + 1) = 2 * ((u / 2) &&& x) + (u % 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    simp only [Nat.testBit_and, Nat.testBit_zero]
    have h1 : (2 * x + 1) % 2 = 1 := by omega
    have h2 : (2 * ((u / 2) &&& x) + u % 2) % 2 = u % 2 := by omega
    simp [h1, h2]
  | succ j =>
    simp only [Nat.testBit_and]
    have h1 : (2 * x + 1).testBit (j + 1) = x.testBit j := by
      rw [Nat.testBit_succ]; simp [show (2 * x + 1) / 2 = x by omega]
    have h2 : (2 * ((u / 2) &&& x) + u % 2).testBit (j + 1) = ((u / 2) &&& x).testBit j := by
      rw [Nat.testBit_succ]; simp [show (2 * ((u / 2) &&& x) + u % 2) / 2 = (u / 2) &&& x by omega]
    rw [h1, h2, Nat.testBit_and, Nat.testBit_div_two]

/-- **Walsh character orthogonality**: for every `n` and every `0 < u < 2^n`,
    `∑_{x < 2^n} walshSign u x = 0`. -/
theorem walsh_sum_zero : ∀ n u, 0 < u → u < 2 ^ n →
    sumInt (2 ^ n) (fun x => walshSign u x) = 0 := by
  intro n
  induction n with
  | zero => intro u hu1 hu2; simp at hu2; omega
  | succ m ih =>
    intro u hu1 hu2
    rw [sumInt_split_pow2]
    by_cases hodd : u % 2 = 1
    · have hpair : ∀ x, walshSign u (2 * x) + walshSign u (2 * x + 1) = 0 := by
        intro x
        unfold walshSign
        rw [land_two_mul, land_two_mul_add_one, hodd, bitParity_two_mul, bitParity_two_mul_add_one]
        cases bitParity ((u / 2) &&& x) <;> rfl
      have hcongr : sumInt (2 ^ m) (fun x => walshSign u (2 * x) + walshSign u (2 * x + 1)) =
          sumInt (2 ^ m) (fun _ => 0) := by
        have hgen : ∀ k, sumInt k (fun x => walshSign u (2 * x) + walshSign u (2 * x + 1)) =
            sumInt k (fun _ => 0) := by
          intro k; induction k with
          | zero => simp [sumInt]
          | succ j ihj => simp only [sumInt, ihj, hpair j]
        exact hgen (2 ^ m)
      rw [hcongr, sumInt_zero]
    · have heven : u % 2 = 0 := by omega
      have hdiv_pos : 0 < u / 2 := by omega
      have hdiv_lt : u / 2 < 2 ^ m := by
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hpair : ∀ x, walshSign u (2 * x) + walshSign u (2 * x + 1) =
          walshSign (u / 2) x + walshSign (u / 2) x := by
        intro x
        unfold walshSign
        rw [land_two_mul, land_two_mul_add_one, heven, Nat.add_zero, bitParity_two_mul]
      have hcongr : sumInt (2 ^ m) (fun x => walshSign u (2 * x) + walshSign u (2 * x + 1)) =
          sumInt (2 ^ m) (fun x => walshSign (u / 2) x + walshSign (u / 2) x) := by
        have hgen : ∀ k, sumInt k (fun x => walshSign u (2 * x) + walshSign u (2 * x + 1)) =
            sumInt k (fun x => walshSign (u / 2) x + walshSign (u / 2) x) := by
          intro k; induction k with
          | zero => simp [sumInt]
          | succ j ihj => simp only [sumInt, ihj, hpair j]
        exact hgen (2 ^ m)
      rw [hcongr, sumInt_add, ih (u / 2) hdiv_pos hdiv_lt]
      rfl

/-- **Biased basis-alignment quadratic optimization**:
    If `M` upper-bounds the biased alignment expectation for every rational `p = u/v ∈ (0, 1]`,
    i.e., `r3 * u * v ≤ M * v^2 + D * u^2` for all `0 < u ≤ v`, with `1 ≤ r3 ≤ R` and `D ≤ R - r3`,
    then `r3^2 ≤ 4 * R * M`. -/
theorem basis_alignment_quad_max (r3 R D M : Nat)
    (hr3 : 1 ≤ r3) (hR : r3 ≤ R) (hD : D ≤ R - r3)
    (hbound : ∀ u v, 0 < u → u ≤ v → r3 * u * v ≤ M * (v * v) + D * (u * u)) :
    r3 * r3 ≤ 4 * R * M := by
  by_cases hcase : 2 * D ≤ r3
  · have h1 := hbound 1 1 (by omega) (by omega)
    simp only [Nat.mul_one] at h1
    have h2 : r3 ≤ 2 * M := by omega
    have hmul := Nat.mul_le_mul hR h2
    have h24 : R * (2 * M) ≤ 4 * R * M := by
      have hm := Nat.mul_le_mul_right (R * M) (show 2 ≤ 4 by omega)
      have hl : R * (2 * M) = 2 * (R * M) := by ac_rfl
      have hr : 4 * R * M = 4 * (R * M) := by ac_rfl
      omega
    omega
  · have hlt : r3 ≤ 2 * D := by omega
    have hDpos : 0 < D := by omega
    have h1 := hbound r3 (2 * D) (by omega) hlt
    have hlhs : r3 * r3 * (2 * D) = 2 * (D * (r3 * r3)) := by ac_rfl
    have hrhs1 : M * ((2 * D) * (2 * D)) = D * (4 * D * M) := by
      have h4 : 2 * 2 = 4 := rfl
      calc M * ((2 * D) * (2 * D)) = D * ((2 * 2) * D * M) := by ac_rfl
        _ = D * (4 * D * M) := by rw [h4]
    have h2 : D * (r3 * r3) ≤ D * (4 * D * M) := by omega
    have h3 : r3 * r3 ≤ 4 * D * M := Nat.le_of_mul_le_mul_left h2 hDpos
    have hDR : D ≤ R := by omega
    have h4 : 4 * D * M ≤ 4 * R * M := by
      have hm := Nat.mul_le_mul_right M (Nat.mul_le_mul_left 4 hDR)
      simpa [Nat.mul_assoc] using hm
    omega

end BiasedBasisAlignment

end LoomisWhitneyAndBasisDiscrepancy
