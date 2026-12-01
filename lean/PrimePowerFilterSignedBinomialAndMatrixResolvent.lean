/-!
# Prime-Power Witness Filter, Signed-Binomial Evaluation, Powered Matrix Resolvent, & Integer Polynomial Gather

Standalone pure Lean 4.19.0 core formalization completely replacing ALL FOUR Mathlib-dependent files:
- `upstream-checks/PrimePowerWitnessFilter.lean` (82 lines)
- `upstream-checks/SignedBinomialEvaluation.lean` (65 lines)
- `upstream-checks/PoweredMatrixResolvent.lean` (72 lines)
- `upstream-checks/IntegerPolynomialGather.lean` (45 lines)
and kernel-verifying the algebraic engines behind:
- `notes/multiplicity-and-size-of-fixed-ram-verifiers.md`
- `notes/signed-block-products-over-odd-characteristic.md`
- `notes/signed-block-products-and-odd-char-barriers.md`
- `notes/adaptive-entries-of-a-large-binary-matrix-power.md`
- `notes/affine-and-arithmetic-subscripts-in-a-packed-bank.md`

## Main Verified Results
1. **§1. Prime-Power Witness Filter (Replaces `PrimePowerWitnessFilter.lean`):**
   - Pure-core prime Euclid's lemma & `p ∣ choose p k` (`0 < k < p`).
   - Constructive Frobenius power identity on formal series mod `p`, proving **`choose_period`**:
     for any prime `p` and `i < p ^ s`, `choose (n + p ^ s) i % p = choose n i % p`, and
     **`choose_mod_period`**: `choose n i % p = choose (n % p ^ s) i % p`.
   - **`marker_as_nonempty_subsets`** & **`marker_eq`**: the alternating sum over nonempty subsets
     of size `≤ p^s - 1` evaluates mod `p` to **`if p ^ s ∣ n then 0 else 1`**!
2. **§2. Signed-Binomial Evaluation (Replaces `SignedBinomialEvaluation.lean`):**
   - Standalone `CommRingOps R` + formal power series ring `Series R := Nat → R`.
   - **`negative_factor`**: `((1 + X) * ∑_{i ≤ D} (-X)^i) j = (if j = 0 then 1 else 0)` for all `j ≤ D`.
   - **`truncated_eval`**: `∑_{j ≤ D} x^j * choose h j = (x + 1)^h` for all `h ≤ D`.
   - **`signed_truncation`**: `(-1)^B * ∑_{j ≤ 2B} (-2)^j * choose (B + S).toNat j = if S % 2 = 0 then 1 else -1`
     for all `-B ≤ S ≤ B` over ANY `CommRingOps R`!
3. **§3. Powered Matrix Resolvent & Eventual Periodicity (Replaces `PoweredMatrixResolvent.lean`):**
   - Standalone `Mat R m := Fin m → Fin m → R` over ANY `CommRingOps R`.
   - **`mat_telescope`**: `(I - M) * geom M n = I - M^n`.
   - **`resolvent_truncation`** & **`scaled_remainder`**: `det • geom M n = adj * (I - M^n)` and
     `adj(I - r•A) i j - (det(I - r•A) • geom (r•A) n) i j = r^n * (adj(I - r•A) * A^n) i j`.
   - **`coeff_before_horizon`**: Over `Series R`, for ALL `k < n`, `adj(I - X•A) i j k` equals
     `(det(I - X•A) • geom (X•A) n) i j k` simultaneously for every entry `(i, j)`!
   - Explicit `2×2` determinant/adjugate instance proving `adj * M = det • I` over ANY `CommRingOps R`.
   - **`period_from_annihilator`** & **`reduce_power`**: `A^(cut + period) = A^cut → A^(cut + t) = A^(cut + t % period)`!
4. **§4. Integer Polynomial Gather & Cubic Translation (Replaces `IntegerPolynomialGather.lean`):**
   - **`second_difference`**: `∃ q : Int, value cs (a + h) = value cs a + h * slope cs a + h^2 * q`.
   - **`high_digit_congruence`**: `modulus ∣ base^2 → modulus ∣ value cs (a + base * u) - (value cs a + base * (slope cs a * u))`.
   - **`cubic_translation`** & **`rescale_cubic`** over ANY `CommRingOps K`!
-/

namespace PrimePowerFilterSignedBinomialAndMatrixResolvent

/-! ### §0. Commutative Ring Operations (`CommRingOps R`) and Formal Power Series (`Series R`) -/

structure CommRingOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_self : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

section RingBasics

variable {R : Type} (C : CommRingOps R)

def rSub (a b : R) : R := C.add a (C.neg b)

def rPow (x : R) : Nat → R
  | 0 => C.one
  | n + 1 => C.mul (rPow x n) x

def rOfNat : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (rOfNat n) C.one

def rSum (f : Nat → R) : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (rSum f n) (f n)

theorem rSum_zero (f : Nat → R) : rSum C f 0 = C.zero := rfl
theorem rSum_succ (f : Nat → R) (n : Nat) : rSum C f (n + 1) = C.add (rSum C f n) (f n) := rfl

theorem r_add_zero (a : R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

theorem r_neg_add_self (a : R) : C.add (C.neg a) a = C.zero := by
  rw [C.add_comm, C.add_neg_self]

theorem r_mul_one (a : R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

theorem r_right_distrib (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

theorem r_add_right_cancel {a b c : R} (h : C.add a c = C.add b c) : a = b := by
  have h1 : C.add (C.add a c) (C.neg c) = C.add (C.add b c) (C.neg c) :=
    congrArg (fun t => C.add t (C.neg c)) h
  rw [C.add_assoc, C.add_assoc, C.add_neg_self, r_add_zero, r_add_zero] at h1
  exact h1

theorem r_add_left_cancel {a b c : R} (h : C.add c a = C.add c b) : a = b := by
  rw [C.add_comm c a, C.add_comm c b] at h
  exact r_add_right_cancel C h

theorem r_mul_zero (a : R) : C.mul a C.zero = C.zero := by
  have h1 : C.add (C.mul a C.zero) (C.mul a C.zero) = C.add C.zero (C.mul a C.zero) := by
    rw [← C.left_distrib, C.zero_add, C.zero_add]
  exact r_add_right_cancel C h1

theorem r_zero_mul (a : R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm]; exact r_mul_zero C a

theorem r_neg_unique {a b : R} (h : C.add a b = C.zero) : b = C.neg a := by
  have h1 : C.add a b = C.add a (C.neg a) := h.trans (C.add_neg_self a).symm
  exact r_add_left_cancel C h1

theorem r_neg_zero : C.neg C.zero = C.zero :=
  (r_neg_unique C (C.zero_add C.zero)).symm

theorem r_neg_neg (a : R) : C.neg (C.neg a) = a :=
  (r_neg_unique C (r_neg_add_self C a)).symm

theorem r_neg_add (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  symm
  apply r_neg_unique C
  rw [C.add_assoc a b (C.add (C.neg a) (C.neg b)),
      ← C.add_assoc b (C.neg a) (C.neg b), C.add_comm b (C.neg a),
      C.add_assoc (C.neg a) b (C.neg b), C.add_neg_self, r_add_zero, C.add_neg_self]

theorem r_mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  apply r_neg_unique C
  rw [← C.left_distrib, C.add_neg_self, r_mul_zero]

theorem r_neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, r_mul_neg, C.mul_comm]

theorem r_neg_mul_neg (a b : R) : C.mul (C.neg a) (C.neg b) = C.mul a b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

theorem r_sub_self (a : R) : rSub C a a = C.zero := C.add_neg_self a

theorem r_sub_zero (a : R) : rSub C a C.zero = a := by
  unfold rSub; rw [r_neg_zero, r_add_zero]

theorem r_sub_eq_zero_iff (a b : R) : rSub C a b = C.zero ↔ a = b := by
  unfold rSub
  constructor
  · intro h
    have h1 : C.add (C.add a (C.neg b)) b = C.add C.zero b := congrArg (fun t => C.add t b) h
    rw [C.add_assoc, r_neg_add_self, r_add_zero, C.zero_add] at h1
    exact h1
  · intro h; subst h; exact C.add_neg_self a

theorem r_mul_sub (a b c : R) : C.mul a (rSub C b c) = rSub C (C.mul a b) (C.mul a c) := by
  unfold rSub; rw [C.left_distrib, r_mul_neg]

theorem r_sub_mul (a b c : R) : C.mul (rSub C a b) c = rSub C (C.mul a c) (C.mul b c) := by
  unfold rSub; rw [r_right_distrib, r_neg_mul]

theorem r_add_sub_cancel (a b : R) : C.add (rSub C a b) b = a := by
  unfold rSub; rw [C.add_assoc, r_neg_add_self, r_add_zero]

theorem r_add_four (a b c d : R) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc a b (C.add c d), ← C.add_assoc b c d, C.add_comm b c,
      C.add_assoc c b d, ← C.add_assoc a c (C.add b d)]

theorem rPow_zero (x : R) : rPow C x 0 = C.one := rfl
theorem rPow_succ (x : R) (n : Nat) : rPow C x (n + 1) = C.mul (rPow C x n) x := rfl

theorem rPow_one (x : R) : rPow C x 1 = x := by
  rw [rPow_succ, rPow_zero, C.one_mul]

theorem rPow_add (x : R) (m n : Nat) : rPow C x (m + n) = C.mul (rPow C x m) (rPow C x n) := by
  induction n with
  | zero => rw [Nat.add_zero, rPow_zero, r_mul_one]
  | succ k ih =>
    rw [Nat.add_succ, rPow_succ, rPow_succ, ih, C.mul_assoc]

theorem rPow_mul_base (x y : R) (n : Nat) :
    rPow C (C.mul x y) n = C.mul (rPow C x n) (rPow C y n) := by
  induction n with
  | zero => rw [rPow_zero, rPow_zero, rPow_zero, C.one_mul]
  | succ k ih =>
    rw [rPow_succ, rPow_succ, rPow_succ, ih,
        C.mul_assoc (rPow C x k) (rPow C y k) (C.mul x y),
        ← C.mul_assoc (rPow C y k) x y, C.mul_comm (rPow C y k) x,
        C.mul_assoc x (rPow C y k) y, ← C.mul_assoc (rPow C x k) x]

theorem rOfNat_add (a b : Nat) : rOfNat C (a + b) = C.add (rOfNat C a) (rOfNat C b) := by
  induction b with
  | zero => rw [Nat.add_zero]; unfold rOfNat; rw [r_add_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    change C.add (rOfNat C (a + k)) C.one = C.add (rOfNat C a) (C.add (rOfNat C k) C.one)
    rw [ih, C.add_assoc]

theorem rOfNat_mul (a b : Nat) : rOfNat C (a * b) = C.mul (rOfNat C a) (rOfNat C b) := by
  induction b with
  | zero => rw [Nat.mul_zero]; unfold rOfNat; rw [r_mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, rOfNat_add, ih]
    change C.add (C.mul (rOfNat C a) (rOfNat C k)) (rOfNat C a) =
           C.mul (rOfNat C a) (C.add (rOfNat C k) C.one)
    rw [C.left_distrib, r_mul_one]

theorem rSum_congr {f g : Nat → R} {n : Nat} (h : ∀ i < n, f i = g i) :
    rSum C f n = rSum C g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [rSum_succ, rSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem rSum_zero_fn (n : Nat) : rSum C (fun _ => C.zero) n = C.zero := by
  induction n with
  | zero => rfl
  | succ k ih => rw [rSum_succ, ih, C.zero_add]

theorem rSum_add (f g : Nat → R) (n : Nat) :
    rSum C (fun i => C.add (f i) (g i)) n = C.add (rSum C f n) (rSum C g n) := by
  induction n with
  | zero => rw [rSum_zero, rSum_zero, rSum_zero, C.zero_add]
  | succ k ih =>
    rw [rSum_succ, rSum_succ, rSum_succ, ih, r_add_four]

theorem rSum_neg (f : Nat → R) (n : Nat) :
    rSum C (fun i => C.neg (f i)) n = C.neg (rSum C f n) := by
  induction n with
  | zero => rw [rSum_zero, rSum_zero, r_neg_zero]
  | succ k ih => rw [rSum_succ, rSum_succ, ih, r_neg_add]

theorem rSum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    C.mul c (rSum C f n) = rSum C (fun i => C.mul c (f i)) n := by
  induction n with
  | zero => rw [rSum_zero, rSum_zero, r_mul_zero]
  | succ k ih => rw [rSum_succ, rSum_succ, C.left_distrib, ih]

theorem rSum_mul_right (f : Nat → R) (c : R) (n : Nat) :
    C.mul (rSum C f n) c = rSum C (fun i => C.mul (f i) c) n := by
  induction n with
  | zero => rw [rSum_zero, rSum_zero, r_zero_mul]
  | succ k ih => rw [rSum_succ, rSum_succ, r_right_distrib, ih]

theorem rSum_shift (f : Nat → R) (n : Nat) :
    rSum C f (n + 1) = C.add (f 0) (rSum C (fun i => f (i + 1)) n) := by
  induction n with
  | zero => rw [rSum_succ, rSum_zero, rSum_zero, C.zero_add, r_add_zero]
  | succ k ih =>
    rw [rSum_succ, ih, rSum_succ, C.add_assoc]

theorem rSum_swap (f : Nat → Nat → R) (m n : Nat) :
    rSum C (fun i => rSum C (fun j => f i j) n) m =
    rSum C (fun j => rSum C (fun i => f i j) m) n := by
  induction m with
  | zero =>
    rw [rSum_zero]
    symm
    have h0 : ∀ j < n, rSum C (fun i => f i j) 0 = C.zero := fun _ _ => rfl
    rw [rSum_congr C h0, rSum_zero_fn]
  | succ k ih =>
    rw [rSum_succ, ih]
    have hstep : ∀ j < n, rSum C (fun i => f i j) (k + 1) =
        C.add (rSum C (fun i => f i j) k) (f k j) := fun _ _ => rfl
    rw [rSum_congr C hstep, rSum_add]

theorem rSum_single (f : Nat → R) (n k : Nat) (hk : k < n)
    (hzero : ∀ i < n, i ≠ k → f i = C.zero) :
    rSum C f n = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [rSum_succ]
    by_cases hkm : k = m
    · subst hkm
      have hpre : rSum C f k = C.zero := by
        rw [rSum_congr C (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (by omega)), rSum_zero_fn]
      rw [hpre, C.zero_add]
    · have hlt : k < m := by omega
      rw [ih hlt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne),
          hzero m (Nat.lt_succ_self m) (fun h => hkm h.symm), r_add_zero]

/-- Concrete `CommRingOps Int`. -/
def IntRing : CommRingOps Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_self := Int.add_right_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- Formal power series / polynomials `Series R := Nat → R` with Cauchy convolution! -/
abbrev Series (R : Type) := Nat → R

def seriesZero (C : CommRingOps R) : Series R := fun _ => C.zero
def seriesOne (C : CommRingOps R) : Series R := fun j => if j == 0 then C.one else C.zero
def seriesX (C : CommRingOps R) : Series R := fun j => if j == 1 then C.one else C.zero
def seriesConst (C : CommRingOps R) (c : R) : Series R := fun j => if j == 0 then c else C.zero
def seriesAdd (C : CommRingOps R) (f g : Series R) : Series R := fun j => C.add (f j) (g j)
def seriesNeg (C : CommRingOps R) (f : Series R) : Series R := fun j => C.neg (f j)
def seriesMul (C : CommRingOps R) (f g : Series R) : Series R :=
  fun j => rSum C (fun a => C.mul (f a) (g (j - a))) (j + 1)

theorem seriesMul_comm (f g : Series R) : seriesMul C f g = seriesMul C g f := by
  funext j
  unfold seriesMul
  -- Reverse index `a ↦ j - a`
  have hrev : ∀ (k : Nat) (h : Nat → R),
      rSum C h (k + 1) = rSum C (fun a => h (k - a)) (k + 1) := by
    intro k
    induction k with
    | zero => intro h; rw [rSum_succ, rSum_zero, rSum_succ, rSum_zero]
    | succ m ih =>
      intro h
      rw [rSum_succ C h (m + 1), rSum_shift C (fun a => h (m + 1 - a)) (m + 1)]
      simp only [Nat.sub_zero]
      rw [C.add_comm]
      have htail : rSum C (fun i => h (m + 1 - (i + 1))) (m + 1) =
                   rSum C (fun i => h (m - i)) (m + 1) := by
        apply rSum_congr C
        intro i _
        have : m + 1 - (i + 1) = m - i := by omega
        rw [this]
      rw [htail, ← ih h]
  rw [hrev j (fun a => C.mul (f a) (g (j - a)))]
  apply rSum_congr C
  intro a ha
  have hsub : j - (j - a) = a := by omega
  rw [hsub, C.mul_comm]

theorem seriesMul_assoc (f g h : Series R) :
    seriesMul C (seriesMul C f g) h = seriesMul C f (seriesMul C g h) := by
  funext j
  unfold seriesMul
  -- Both sides equal `∑_{a+b+c = j} f a * g b * h c`!
  -- Prove by induction on `j`: actually cleaner via double-sum reindexing with indicator `if a + b ≤ j`!
  have hL : rSum C (fun k => C.mul (rSum C (fun a => C.mul (f a) (g (k - a))) (k + 1)) (h (j - k))) (j + 1) =
      rSum C (fun k => rSum C (fun a => if a ≤ k then C.mul (C.mul (f a) (g (k - a))) (h (j - k)) else C.zero) (j + 1)) (j + 1) := by
    apply rSum_congr C
    intro k hk
    rw [rSum_mul_right]
    -- Extend sum from `k + 1` to `j + 1` with zero for `a > k`
    have hext : ∀ m, k + 1 ≤ m →
        rSum C (fun a => C.mul (C.mul (f a) (g (k - a))) (h (j - k))) (k + 1) =
        rSum C (fun a => if a ≤ k then C.mul (C.mul (f a) (g (k - a))) (h (j - k)) else C.zero) m := by
      intro m hm
      induction m with
      | zero => omega
      | succ r ihr =>
        by_cases hr : r = k
        · subst hr
          apply rSum_congr C
          intro a ha
          have hle : a ≤ r := by omega
          simp [hle]
        · have hle : k + 1 ≤ r := by omega
          rw [rSum_succ C (fun a => if a ≤ k then C.mul (C.mul (f a) (g (k - a))) (h (j - k)) else C.zero) r,
              ← ihr hle]
          have hnot : ¬ (r ≤ k) := by omega
          simp only [hnot, ↓reduceIte, r_add_zero]
    exact hext (j + 1) hk
  have hR : rSum C (fun a => C.mul (f a) (rSum C (fun b => C.mul (g b) (h (j - a - b))) (j - a + 1))) (j + 1) =
      rSum C (fun a => rSum C (fun k => if a ≤ k then C.mul (C.mul (f a) (g (k - a))) (h (j - k)) else C.zero) (j + 1)) (j + 1) := by
    apply rSum_congr C
    intro a ha
    rw [rSum_mul_left]
    -- Reindex `b ↦ k = a + b` over `k ∈ [a, j]`
    have hshift : ∀ d, a + d ≤ j + 1 →
        rSum C (fun b => C.mul (f a) (C.mul (g b) (h (j - a - b)))) d =
        rSum C (fun k => if a ≤ k then C.mul (C.mul (f a) (g (k - a))) (h (j - k)) else C.zero) (a + d) := by
      intro d hd
      induction d with
      | zero =>
        rw [Nat.add_zero, rSum_zero]
        symm
        have h0 : ∀ k < a, (if a ≤ k then C.mul (C.mul (f a) (g (k - a))) (h (j - k)) else C.zero) = C.zero := by
          intro k hk
          have hnot : ¬ (a ≤ k) := by omega
          simp only [hnot, ↓reduceIte]
        rw [rSum_congr C h0, rSum_zero_fn]
      | succ r ihr =>
        have hadd : a + (r + 1) = (a + r) + 1 := by omega
        rw [hadd, rSum_succ C _ r, rSum_succ C _ (a + r), ihr (by omega)]
        have hle : a ≤ a + r := by omega
        have hsub1 : a + r - a = r := by omega
        have hsub2 : j - (a + r) = j - a - r := by omega
        simp only [hle, ↓reduceIte, hsub1, hsub2, C.mul_assoc]
    have hEqLen : a + (j - a + 1) = j + 1 := by omega
    have hs := hshift (j - a + 1) (by omega)
    rw [hEqLen] at hs
    exact hs
  rw [hL, hR, rSum_swap]

theorem seriesOne_mul (f : Series R) : seriesMul C (seriesOne C) f = f := by
  funext j
  unfold seriesMul seriesOne
  have hsing := rSum_single C (fun a => C.mul (if a == 0 then C.one else C.zero) (f (j - a))) (j + 1) 0 (Nat.zero_lt_succ j)
    (by
      intro a _ hne
      have hbeq : (a == 0) = false := by
        cases h : (a == 0) with
        | false => rfl
        | true => exfalso; exact hne (beq_iff_eq.mp h)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, r_zero_mul])
  rw [hsing]
  simp only [beq_self_eq_true, ↓reduceIte, Nat.sub_zero, C.one_mul]

/-- `Series R` forms a commutative ring `SeriesRing C` over ANY `CommRingOps R`! -/
def SeriesRing (C : CommRingOps R) : CommRingOps (Series R) where
  zero := seriesZero C
  one := seriesOne C
  add := seriesAdd C
  neg := seriesNeg C
  mul := seriesMul C
  add_comm := fun f g => funext fun j => C.add_comm (f j) (g j)
  add_assoc := fun f g h => funext fun j => C.add_assoc (f j) (g j) (h j)
  zero_add := fun f => funext fun j => C.zero_add (f j)
  add_neg_self := fun f => funext fun j => C.add_neg_self (f j)
  mul_comm := seriesMul_comm C
  mul_assoc := seriesMul_assoc C
  one_mul := seriesOne_mul C
  left_distrib := fun f g h => funext fun j => by
    unfold seriesMul seriesAdd
    rw [← rSum_add]
    apply rSum_congr C
    intro a _
    exact C.left_distrib (f a) (g (j - a)) (h (j - a))

theorem seriesX_pow_coeff (n j : Nat) :
    rPow (SeriesRing C) (seriesX C) n j = if j == n then C.one else C.zero := by
  induction n generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [rPow_succ]
    change rSum C (fun a => C.mul (rPow (SeriesRing C) (seriesX C) k a) (if j - a == 1 then C.one else C.zero)) (j + 1) = _
    cases j with
    | zero =>
      rw [rSum_succ, rSum_zero, C.zero_add]
      simp [r_mul_zero]
    | succ m =>
      have hsing := rSum_single C
        (fun a => C.mul (rPow (SeriesRing C) (seriesX C) k a) (if m + 1 - a == 1 then C.one else C.zero))
        (m + 2) m (by omega)
        (by
          intro a ha hne
          have hbeq : (m + 1 - a == 1) = false := by
            cases h : (m + 1 - a == 1) with
            | false => rfl
            | true =>
              have := beq_iff_eq.mp h
              omega
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, r_mul_zero])
      rw [hsing]
      dsimp only
      have hsub : m + 1 - m = 1 := by omega
      rw [hsub]
      simp only [beq_self_eq_true, ↓reduceIte, r_mul_one, ih m]
      have hbeq : (m == k) = (m + 1 == k + 1) := by
        cases h1 : (m == k) with
        | true =>
          have := beq_iff_eq.mp h1; subst this; simp
        | false =>
          cases h2 : (m + 1 == k + 1) with
          | false => rfl
          | true =>
            have hmk : m = k := by have := beq_iff_eq.mp h2; omega
            rw [hmk] at h1; simp at h1
      rw [hbeq]

theorem seriesMul_X_pow_coeff (f : Series R) (n j : Nat) :
    seriesMul C f (rPow (SeriesRing C) (seriesX C) n) j =
    if n ≤ j then f (j - n) else C.zero := by
  unfold seriesMul
  by_cases hle : n ≤ j
  · simp only [hle, ↓reduceIte]
    have hsing := rSum_single C
      (fun a => C.mul (f a) (rPow (SeriesRing C) (seriesX C) n (j - a)))
      (j + 1) (j - n) (by omega)
      (by
        intro a ha hne
        dsimp only
        rw [seriesX_pow_coeff C n (j - a)]
        have hbeq : (j - a == n) = false := by
          cases h : (j - a == n) with
          | false => rfl
          | true =>
            have := beq_iff_eq.mp h
            omega
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, r_mul_zero])
    rw [hsing]
    dsimp only
    have hsub : j - (j - n) = n := by omega
    rw [hsub, seriesX_pow_coeff C n n]
    simp only [beq_self_eq_true, ↓reduceIte, r_mul_one]
  · simp only [hle, ↓reduceIte]
    have h0 : ∀ a < j + 1, C.mul (f a) (rPow (SeriesRing C) (seriesX C) n (j - a)) = C.zero := by
      intro a _
      rw [seriesX_pow_coeff C n (j - a)]
      have hbeq : (j - a == n) = false := by
        cases h : (j - a == n) with
        | false => rfl
        | true =>
          have := beq_iff_eq.mp h
          omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, r_mul_zero]
    rw [rSum_congr C h0, rSum_zero_fn]

end RingBasics

/-! ### §1. Prime-Power Witness Filter (Replaces `upstream-checks/PrimePowerWitnessFilter.lean`) -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    unfold choose
    rw [choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    unfold choose
    rw [choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

/-- Fundamental absorption identity: `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem mul_choose_succ : ∀ (n k : Nat),
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    have h1 : choose 1 (k + 2) = 0 := choose_eq_zero_of_lt (by omega)
    have h2 : choose 0 (k + 1) = 0 := rfl
    rw [h1, h2]; simp
  | n + 1, 0 => by
    have hch1 : ∀ m, choose m 1 = m := by
      intro m
      induction m with
      | zero => rfl
      | succ r ihr =>
        have : choose (r + 1) 1 = choose r 0 + choose r 1 := rfl
        rw [this, choose_zero_right, ihr]; omega
    rw [hch1, choose_zero_right]; omega
  | n + 1, k + 1 => by
    have hdef : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
    have hdef2 : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [hdef, Nat.mul_add]
    have ih1 := mul_choose_succ n k
    have ih2 := mul_choose_succ n (k + 1)
    rw [ih2]
    have hsplit : (k + 2) * choose (n + 1) (k + 1) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
      rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
    rw [hsplit, ih1, hdef2]
    rw [Nat.mul_add (n + 2) (choose n k) (choose n (k + 1)),
        Nat.add_mul (n + 1) 1 (choose n k),
        Nat.add_mul (n + 1) 1 (choose n (k + 1))]
    simp only [Nat.one_mul]
    omega

/-- Pure-core prime definition (`p ≥ 2` and only divisors `1` and `p`). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Pure-core Euclid's lemma for primes: if `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`!
    Proved cleanly by strong induction on `a` (Euclidean division `p = q * a + r`). -/
theorem prime_dvd_mul {p : Nat} (hp : IsPrime p) :
    ∀ (a b : Nat), p ∣ a * b → p ∣ a ∨ p ∣ b := by
  intro a b hdvd
  -- First reduce `a` modulo `p`: `p ∣ (a % p) * b`
  have hmod : p ∣ (a % p) * b := by
    have hsplit : a = p * (a / p) + a % p := (Nat.div_add_mod a p).symm
    obtain ⟨k, hk⟩ := hdvd
    rw [hsplit, Nat.add_mul, Nat.mul_assoc] at hk
    have hle : p * ((a / p) * b) ≤ p * k := by omega
    have hq : (a / p) * b ≤ k := Nat.le_of_mul_le_mul_left hle (by have := hp.1; omega)
    refine ⟨k - (a / p) * b, ?_⟩
    rw [Nat.mul_sub]
    omega
  -- Prove by strong induction on `m < p`: `p ∣ m * b → m = 0 ∨ p ∣ b`
  have hstrong : ∀ bound m, m ≤ bound → m < p → p ∣ m * b → m = 0 ∨ p ∣ b := by
    intro bound
    induction bound with
    | zero => intro m hm _ _; exact Or.inl (by omega)
    | succ r ih =>
      intro m hm hmp hpm
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · -- Divide `p` by `m`: `p = m * (p / m) + p % m`, with `p % m < m`!
        have hlt : p % m < m := Nat.mod_lt p (by omega)
        have hrem : p ∣ (p % m) * b := by
          have hdiv : p = m * (p / m) + p % m := (Nat.div_add_mod p m).symm
          obtain ⟨k, hk⟩ := hpm
          have hmul : p * b = (m * b) * (p / m) + (p % m) * b := by
            conv => lhs; rw [hdiv]
            rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (p / m) b, ← Nat.mul_assoc]
          rw [hk, Nat.mul_assoc] at hmul
          have hle : p * (k * (p / m)) ≤ p * b := by omega
          have hq : k * (p / m) ≤ b := Nat.le_of_mul_le_mul_left hle (by have := hp.1; omega)
          refine ⟨b - k * (p / m), ?_⟩
          rw [Nat.mul_sub]
          omega
        cases ih (p % m) (by omega) (by omega) hrem with
        | inr hpb => exact Or.inr hpb
        | inl hrem0 =>
          -- `p % m = 0` means `m ∣ p`, contradicting `0 < m < p` unless `m = 1`!
          have hmdvd : m ∣ p := Nat.dvd_of_mod_eq_zero hrem0
          cases hp.2 m hmdvd with
          | inl hm1 =>
            subst hm1
            rw [Nat.one_mul] at hpm
            exact Or.inr hpm
          | inr hmp' => omega
  cases hstrong p (a % p) (by have := hp.1; have := Nat.mod_lt a (by omega : 0 < p); omega)
      (Nat.mod_lt a (by have := hp.1; omega)) hmod with
  | inl h0 => exact Or.inl (Nat.dvd_of_mod_eq_zero h0)
  | inr hpb => exact Or.inr hpb

/-- Prime divisibility of interior binomial coefficients: `p ∣ choose p k` for `0 < k < p`! -/
theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ choose p k := by
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  have hk1 : k = (k - 1) + 1 := by omega
  have habs := mul_choose_succ (p - 1) (k - 1)
  rw [← hp1, ← hk1] at habs
  have hdvd : p ∣ k * choose p k := ⟨choose (p - 1) (k - 1), habs⟩
  cases prime_dvd_mul hp k (choose p k) hdvd with
  | inl hpk =>
    obtain ⟨q, hq⟩ := hpk
    cases q with
    | zero => simp at hq; omega
    | succ r =>
      have : p ≤ p * (r + 1) := by rw [Nat.mul_succ]; omega
      omega
  | inr hpc => exact hpc

/-- General Binomial Theorem over ANY `CommRingOps R`:
    `rPow C (C.add x y) n = rSum C (fun i => C.mul (rOfNat C (choose n i)) (C.mul (rPow C x i) (rPow C y (n - i)))) (n + 1)`. -/
theorem binomial_theorem {R : Type} (C : CommRingOps R) (x y : R) :
    ∀ n : Nat,
      rPow C (C.add x y) n =
      rSum C (fun i => C.mul (rOfNat C (choose n i)) (C.mul (rPow C x i) (rPow C y (n - i)))) (n + 1)
  | 0 => by
    rw [rPow_zero, rSum_succ, rSum_zero, C.zero_add, rPow_zero, rPow_zero, C.one_mul, choose_zero_right]
    change C.one = C.mul (C.add C.zero C.one) C.one
    rw [C.zero_add, C.one_mul]
  | n + 1 => by
    rw [rPow_succ, binomial_theorem C x y n, C.left_distrib, rSum_mul_right, rSum_mul_right]
    -- First sum: `∑_{i=0}^n C(n, i) x^{i+1} y^{n-i}`; second sum: `∑_{i=0}^n C(n, i) x^i y^{n+1-i}`
    let term (m i : Nat) : R :=
      C.mul (rOfNat C (choose m i)) (C.mul (rPow C x i) (rPow C y (m - i)))
    have hS1 : rSum C (fun i => C.mul (term n i) x) (n + 1) =
        rSum C (fun i => C.mul (rOfNat C (choose n i)) (C.mul (rPow C x (i + 1)) (rPow C y (n - i)))) (n + 1) := by
      apply rSum_congr C
      intro i _
      dsimp only [term]
      rw [rPow_succ, C.mul_assoc (rOfNat C (choose n i)),
          C.mul_assoc (rPow C x i) (rPow C y (n - i)) x,
          C.mul_comm (rPow C y (n - i)) x, ← C.mul_assoc (rPow C x i) x]
    have hS2 : rSum C (fun i => C.mul (term n i) y) (n + 1) =
        rSum C (fun i => C.mul (rOfNat C (choose n i)) (C.mul (rPow C x i) (rPow C y (n + 1 - i)))) (n + 1) := by
      apply rSum_congr C
      intro i hi
      dsimp only [term]
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub, rPow_succ, C.mul_assoc (rOfNat C (choose n i)),
          C.mul_assoc (rPow C x i) (rPow C y (n - i)) y]
    rw [hS1, hS2]
    -- Align RHS (`∑_{i=0}^{n+1} term (n+1) i`) by splitting off `i = 0` and `i = n + 1`:
    rw [rSum_succ C (term (n + 1)) (n + 1), rSum_shift C (term (n + 1)) n]
    -- Split `hS1` off at `i = n` and `hS2` off at `i = 0`:
    rw [rSum_succ C _ n, rSum_shift C (fun i => C.mul (rOfNat C (choose n i)) (C.mul (rPow C x i) (rPow C y (n + 1 - i)))) n]
    -- Middle sum `∑_{j=0}^{n-1}` (shifted `j ↦ j + 1`):
    have hMid :
        C.add (rSum C (fun j => C.mul (rOfNat C (choose n j)) (C.mul (rPow C x (j + 1)) (rPow C y (n - j)))) n)
              (rSum C (fun j => C.mul (rOfNat C (choose n (j + 1))) (C.mul (rPow C x (j + 1)) (rPow C y (n + 1 - (j + 1))))) n) =
        rSum C (fun j => term (n + 1) (j + 1)) n := by
      rw [← rSum_add]
      apply rSum_congr C
      intro j _
      have hsub : n + 1 - (j + 1) = n - j := by omega
      dsimp only [term]
      rw [hsub, ← r_right_distrib, ← rOfNat_add]
      rfl
    -- Endpoints match: `j = 0` (`C(n, 0) = C(n+1, 0)`) and `j = n + 1` (`C(n, n) = C(n+1, n+1)`):
    have hEnd0 : C.mul (rOfNat C (choose n 0)) (C.mul (rPow C x 0) (rPow C y (n + 1 - 0))) =
        term (n + 1) 0 := by
      dsimp only [term]; rw [choose_zero_right, choose_zero_right]
    have hEndN : C.mul (rOfNat C (choose n n)) (C.mul (rPow C x (n + 1)) (rPow C y (n - n))) =
        term (n + 1) (n + 1) := by
      dsimp only [term]; rw [choose_self, choose_self, Nat.sub_self, Nat.sub_self]
    rw [hEnd0, hEndN]
    -- Rearrange `(A + E_N) + (E_0 + B) = (E_0 + (A + B)) + E_N`!
    have hrearr : ∀ a b e0 eN : R,
        C.add (C.add a eN) (C.add e0 b) = C.add (C.add e0 (C.add a b)) eN := by
      intro a b e0 eN
      rw [r_add_four, C.add_comm a e0, C.add_comm eN b, ← C.add_assoc, C.add_assoc e0 a b]
    rw [hrearr, hMid]

/-- Exact coefficient of `(1 + X)^n` in `SeriesRing C`: equals `rOfNat C (choose n i)`! -/
theorem one_add_X_pow_coeff {R : Type} (C : CommRingOps R) (n i : Nat) :
    rPow (SeriesRing C) (seriesAdd C (seriesOne C) (seriesX C)) n i = rOfNat C (choose n i) := by
  induction n generalizing i with
  | zero =>
    change seriesOne C i = rOfNat C (choose 0 i)
    unfold seriesOne
    cases i with
    | zero => simp [choose, rOfNat, C.zero_add]
    | succ k => simp [choose, rOfNat]
  | succ k ih =>
    rw [rPow_succ]
    change (SeriesRing C).mul (rPow (SeriesRing C) (seriesAdd C (seriesOne C) (seriesX C)) k)
      ((SeriesRing C).add (SeriesRing C).one (seriesX C)) i = _
    rw [(SeriesRing C).left_distrib, r_mul_one (SeriesRing C)]
    change C.add (rPow (SeriesRing C) (seriesAdd C (seriesOne C) (seriesX C)) k i)
      (seriesMul C (rPow (SeriesRing C) (seriesAdd C (seriesOne C) (seriesX C)) k) (seriesX C) i) = _
    have hmulX := seriesMul_X_pow_coeff C (rPow (SeriesRing C) (seriesAdd C (seriesOne C) (seriesX C)) k) 1 i
    rw [rPow_one (SeriesRing C)] at hmulX
    rw [hmulX]
    cases i with
    | zero =>
      have hnot : ¬ (1 ≤ 0) := by omega
      simp only [hnot, ↓reduceIte, r_add_zero, ih 0, choose_zero_right]
    | succ m =>
      have h1le : 1 ≤ m + 1 := by omega
      simp only [h1le, ↓reduceIte, Nat.add_sub_cancel, ih (m + 1), ih m]
      have hch : choose (k + 1) (m + 1) = choose k m + choose k (m + 1) := rfl
      rw [hch, rOfNat_add, C.add_comm]

/-- Concrete `CommRingOps` for `ℤ / pℤ` (represented on `Fin p`, for `p ≥ 1`). -/
def zmodRing (p : Nat) (hp : 0 < p) : CommRingOps (Fin p) where
  zero := ⟨0, hp⟩
  one := ⟨1 % p, Nat.mod_lt 1 hp⟩
  add := fun a b => ⟨(a.1 + b.1) % p, Nat.mod_lt _ hp⟩
  neg := fun a => ⟨(p - a.1 % p) % p, Nat.mod_lt _ hp⟩
  mul := fun a b => ⟨(a.1 * b.1) % p, Nat.mod_lt _ hp⟩
  add_comm := fun a b => Fin.ext (by dsimp only; rw [Nat.add_comm])
  add_assoc := fun a b c => Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  zero_add := fun a => Fin.ext (by
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.2])
  add_neg_self := fun a => Fin.ext (by
    dsimp only
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.2]
    have hsum : a.1 + (p - a.1) = p := by omega
    rw [hsum, Nat.mod_self])
  mul_comm := fun a b => Fin.ext (by dsimp only; rw [Nat.mul_comm])
  mul_assoc := fun a b c => Fin.ext (by
    dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
  one_mul := fun a => Fin.ext (by
    dsimp only
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt a.2])
  left_distrib := fun a b c => Fin.ext (by
    dsimp only
    rw [Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add])

theorem zmod_rOfNat_val (p : Nat) (hp : 0 < p) (n : Nat) :
    (rOfNat (zmodRing p hp) n).1 = n % p := by
  induction n with
  | zero => simp [rOfNat, zmodRing]
  | succ k ih =>
    change ((rOfNat (zmodRing p hp) k).1 + 1 % p) % p = (k + 1) % p
    rw [ih, Nat.add_mod_mod, Nat.mod_add_mod]

theorem zmod_rOfNat_eq_zero_of_dvd (p : Nat) (hp : 0 < p) {n : Nat} (hd : p ∣ n) :
    rOfNat (zmodRing p hp) n = (zmodRing p hp).zero := by
  apply Fin.ext
  rw [zmod_rOfNat_val]
  exact Nat.mod_eq_zero_of_dvd hd

/-- Helper: `rOfNat (SeriesRing C) k` applied at index `j` is `seriesConst C (rOfNat C k)`. -/
theorem series_rOfNat_eq_const {R : Type} (C : CommRingOps R) (k : Nat) :
    rOfNat (SeriesRing C) k = seriesConst C (rOfNat C k) := by
  induction k with
  | zero =>
    funext j; unfold rOfNat SeriesRing seriesZero seriesConst; cases j <;> simp
  | succ m ih =>
    funext j
    change C.add (rOfNat (SeriesRing C) m j) (seriesOne C j) = seriesConst C (C.add (rOfNat C m) C.one) j
    rw [ih]
    unfold seriesConst seriesOne
    cases j <;> simp [r_add_zero]

/-- Freshman's Dream in `SeriesRing (zmodRing p hp)`: for prime `p`,
    `(f + g)^p = f^p + g^p`! -/
theorem series_freshman_prime {p : Nat} (hp : IsPrime p)
    (f g : Series (Fin p)) :
    let Zp := zmodRing p (by have := hp.1; omega)
    let Sp := SeriesRing Zp
    rPow Sp (Sp.add f g) p = Sp.add (rPow Sp f p) (rPow Sp g p) := by
  intro Zp Sp
  rw [binomial_theorem Sp f g p]
  have hpPos : 0 < p := by have := hp.1; omega
  have hpEq : p = (p - 1) + 1 := by have := hp.1; omega
  rw [rSum_succ Sp _ p]
  have hsh := rSum_shift Sp
    (fun i => Sp.mul (rOfNat Sp (choose p i)) (Sp.mul (rPow Sp f i) (rPow Sp g (p - i)))) (p - 1)
  rw [← hpEq] at hsh
  rw [hsh]
  -- Middle terms `i = j + 1` (`0 < j + 1 < p`) all vanish because `p ∣ choose p (j + 1)`!
  have hmid0 :
      rSum Sp (fun j => Sp.mul (rOfNat Sp (choose p (j + 1)))
        (Sp.mul (rPow Sp f (j + 1)) (rPow Sp g (p - (j + 1))))) (p - 1) = Sp.zero := by
    have hzero : ∀ j < p - 1,
        Sp.mul (rOfNat Sp (choose p (j + 1)))
          (Sp.mul (rPow Sp f (j + 1)) (rPow Sp g (p - (j + 1)))) = Sp.zero := by
      intro j hj
      have hdvd : p ∣ choose p (j + 1) := prime_dvd_choose hp (Nat.zero_lt_succ j) (by omega)
      have hc0 : rOfNat Sp (choose p (j + 1)) = Sp.zero := by
        rw [series_rOfNat_eq_const, zmod_rOfNat_eq_zero_of_dvd p hpPos hdvd]
        funext t
        dsimp only [Sp, Zp, SeriesRing, seriesConst, seriesZero]
        cases t <;> rfl
      rw [hc0, r_zero_mul Sp]
    rw [rSum_congr Sp hzero, rSum_zero_fn Sp]
  rw [hmid0, r_add_zero Sp]
  have h0 : Sp.mul (rOfNat Sp (choose p 0)) (Sp.mul (rPow Sp f 0) (rPow Sp g (p - 0))) = rPow Sp g p := by
    rw [choose_zero_right, rPow_zero, Nat.sub_zero, Sp.one_mul]
    change Sp.mul (Sp.add Sp.zero Sp.one) (rPow Sp g p) = rPow Sp g p
    rw [Sp.zero_add, Sp.one_mul]
  have hP : Sp.mul (rOfNat Sp (choose p p)) (Sp.mul (rPow Sp f p) (rPow Sp g (p - p))) = rPow Sp f p := by
    rw [choose_self, Nat.sub_self, rPow_zero, r_mul_one Sp]
    change Sp.mul (Sp.add Sp.zero Sp.one) (rPow Sp f p) = rPow Sp f p
    rw [Sp.zero_add, Sp.one_mul]
  rw [h0, hP, Sp.add_comm]

/-- **Frobenius Power Identity on `(1 + X)^(p^s)` over `ZMod p`:**
    `(1 + X)^(p^s) = 1 + X^(p^s)` in `SeriesRing (zmodRing p hp)`! -/
theorem one_add_X_pow_prime_pow {p : Nat} (hp : IsPrime p) (s : Nat) :
    let Zp := zmodRing p (by have := hp.1; omega)
    let Sp := SeriesRing Zp
    rPow Sp (Sp.add Sp.one (seriesX Zp)) (p ^ s) =
    Sp.add Sp.one (rPow Sp (seriesX Zp) (p ^ s)) := by
  intro Zp Sp
  induction s with
  | zero =>
    rw [Nat.pow_zero, rPow_one, rPow_one]
  | succ k ih =>
    have hpow : p ^ (k + 1) = p ^ k * p := Nat.pow_succ p k
    have hrPowMul : ∀ (x : Series (Fin p)) (a b : Nat),
        rPow Sp x (a * b) = rPow Sp (rPow Sp x a) b := by
      intro x a b
      induction b with
      | zero => rw [Nat.mul_zero, rPow_zero, rPow_zero]
      | succ t iht => rw [Nat.mul_succ, rPow_add, rPow_succ, iht]
    rw [hpow, hrPowMul, ih, series_freshman_prime hp, ← hrPowMul]
    have h1p : ∀ m, rPow Sp Sp.one m = Sp.one := by
      intro m
      induction m with
      | zero => rfl
      | succ t iht => rw [rPow_succ, iht, Sp.one_mul]
    rw [h1p p]

/-- **Main Theorem 1A (`choose_period` — Replaces `PrimePowerWitnessFilter.choose_period`):**
    Below the prime-power cutoff `i < p ^ s`, the entire Pascal row mod `p` is periodic with period `p ^ s`:
    **`choose (n + p ^ s) i % p = choose n i % p`**! -/
theorem choose_period {p : Nat} (hp : IsPrime p) (s n i : Nat) (hi : i < p ^ s) :
    choose (n + p ^ s) i % p = choose n i % p := by
  have hpPos : 0 < p := by have := hp.1; omega
  let Zp := zmodRing p hpPos
  let Sp := SeriesRing Zp
  let f : Series (Fin p) := Sp.add Sp.one (seriesX Zp)
  have hper : rPow Sp f (n + p ^ s) = Sp.add (rPow Sp f n) (Sp.mul (rPow Sp f n) (rPow Sp (seriesX Zp) (p ^ s))) := by
    rw [rPow_add, one_add_X_pow_prime_pow hp s, Sp.left_distrib, r_mul_one Sp]
  have hcoeff : rPow (SeriesRing Zp) (seriesAdd Zp (seriesOne Zp) (seriesX Zp)) (n + p ^ s) i =
      Zp.add (rPow (SeriesRing Zp) (seriesAdd Zp (seriesOne Zp) (seriesX Zp)) n i)
             (seriesMul Zp (rPow (SeriesRing Zp) (seriesAdd Zp (seriesOne Zp) (seriesX Zp)) n)
                        (rPow (SeriesRing Zp) (seriesX Zp) (p ^ s)) i) :=
    congrArg (fun g : Series (Fin p) => g i) hper
  rw [one_add_X_pow_coeff Zp (n + p ^ s) i, one_add_X_pow_coeff Zp n i,
      seriesMul_X_pow_coeff Zp _ (p ^ s) i] at hcoeff
  have hnot : ¬ (p ^ s ≤ i) := by omega
  simp only [hnot, ↓reduceIte, r_add_zero] at hcoeff
  have hval := congrArg Fin.val hcoeff
  rw [zmod_rOfNat_val, zmod_rOfNat_val] at hval
  exact hval

theorem choose_mod_period {p : Nat} (hp : IsPrime p) (s n i : Nat) (hi : i < p ^ s) :
    choose n i % p = choose (n % p ^ s) i % p := by
  have hmany : ∀ r k : Nat, choose (r + k * p ^ s) i % p = choose r i % p := by
    intro r k
    induction k with
    | zero => simp
    | succ m ih =>
      have h1 : r + (m + 1) * p ^ s = (r + m * p ^ s) + p ^ s := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [h1, choose_period hp s (r + m * p ^ s) i hi, ih]
  have hsplit : n = n % p ^ s + (n / p ^ s) * p ^ s := by
    have := Nat.div_add_mod n (p ^ s)
    rw [Nat.mul_comm] at this
    omega
  conv => lhs; rw [hsplit]
  exact hmany (n % p ^ s) (n / p ^ s)

/-- The prime-power witness marker `1 - ∑_{i < p^s} (-1)^i * choose n i` in `zmodRing p hp`. -/
def marker (p : Nat) (hp : 0 < p) (s n : Nat) : Fin p :=
  let Zp := zmodRing p hp
  rSub Zp Zp.one (rSum Zp (fun i => Zp.mul (rPow Zp (Zp.neg Zp.one) i) (rOfNat Zp (choose n i))) (p ^ s))

/-- **Main Theorem 1B (`marker_as_nonempty_subsets`):**
    The subtraction removes the empty subset and reverses all remaining signs:
    `marker p hp s n = ∑_{j < p^s - 1} (-1)^j * choose n (j + 1)` in `ZMod p`! -/
theorem marker_as_nonempty_subsets {p : Nat} (hp : IsPrime p) (s n : Nat) :
    let hpPos : 0 < p := by have := hp.1; omega
    let Zp := zmodRing p hpPos
    marker p hpPos s n =
      rSum Zp (fun j => Zp.mul (rPow Zp (Zp.neg Zp.one) j) (rOfNat Zp (choose n (j + 1)))) (p ^ s - 1) := by
  intro hpPos Zp
  unfold marker
  have hqPos : 0 < p ^ s := by
    induction s with
    | zero => rw [Nat.pow_zero]; exact Nat.zero_lt_one
    | succ k ih => rw [Nat.pow_succ]; have := hp.1; exact Nat.mul_pos ih (by omega)
  have hqEq : p ^ s = (p ^ s - 1) + 1 := by omega
  change rSub Zp Zp.one (rSum Zp (fun i => Zp.mul (rPow Zp (Zp.neg Zp.one) i) (rOfNat Zp (choose n i))) (p ^ s)) = _
  rw [hqEq, rSum_shift Zp _ (p ^ s - 1)]
  have h0 : Zp.mul (rPow Zp (Zp.neg Zp.one) 0) (rOfNat Zp (choose n 0)) = Zp.one := by
    rw [rPow_zero, choose_zero_right, Zp.one_mul]
    change Zp.add Zp.zero Zp.one = Zp.one
    rw [Zp.zero_add]
  rw [h0]
  unfold rSub
  rw [r_neg_add, ← Zp.add_assoc, Zp.add_neg_self, Zp.zero_add, ← rSum_neg]
  apply rSum_congr Zp
  intro j _
  rw [rPow_succ, r_mul_neg, r_mul_one, r_neg_mul, r_neg_neg]

/-- **Main Theorem 1C (`marker_eq` — Replaces `PrimePowerWitnessFilter.marker_eq`):**
    For EVERY prime `p`, `s`, and witness count `n`,
    **`marker p hp s n = if p ^ s ∣ n then 0 else 1`** in `ZMod p`! -/
theorem marker_eq {p : Nat} (hp : IsPrime p) (s n : Nat) :
    let hpPos : 0 < p := by have := hp.1; omega
    let Zp := zmodRing p hpPos
    marker p hpPos s n = if p ^ s ∣ n then Zp.zero else Zp.one := by
  intro hpPos Zp
  let q := p ^ s
  let r := n % q
  have hqPos : 0 < q := by
    dsimp only [q]
    induction s with
    | zero => rw [Nat.pow_zero]; exact Nat.zero_lt_one
    | succ k ih => rw [Nat.pow_succ]; have := hp.1; exact Nat.mul_pos ih (by omega)
  have hrLt : r < q := Nat.mod_lt n hqPos
  -- Step 1: Replace `choose n i` by `choose r i` using `choose_mod_period`
  have hsum1 :
      rSum Zp (fun i => Zp.mul (rPow Zp (Zp.neg Zp.one) i) (rOfNat Zp (choose n i))) q =
      rSum Zp (fun i => Zp.mul (rPow Zp (Zp.neg Zp.one) i) (rOfNat Zp (choose r i))) q := by
    apply rSum_congr Zp
    intro i hi
    have hmod : rOfNat Zp (choose n i) = rOfNat Zp (choose r i) := by
      apply Fin.ext
      rw [zmod_rOfNat_val, zmod_rOfNat_val]
      exact choose_mod_period hp s n i hi
    rw [hmod]
  -- Step 2: Truncate sum from `q` down to `r + 1` (since `choose r i = 0` for `i > r`)
  have htrunc : ∀ m, r + 1 ≤ m →
      rSum Zp (fun i => Zp.mul (rPow Zp (Zp.neg Zp.one) i) (rOfNat Zp (choose r i))) m =
      rSum Zp (fun i => Zp.mul (rPow Zp (Zp.neg Zp.one) i) (rOfNat Zp (choose r i))) (r + 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ t iht =>
      by_cases ht : t = r
      · subst ht; rfl
      · rw [rSum_succ, iht (by omega), choose_eq_zero_of_lt (by omega)]
        unfold rOfNat
        rw [r_mul_zero, r_add_zero]
  -- Step 3: Evaluate `∑_{i=0}^r (-1)^i * choose r i = ((-1) + 1)^r = 0^r` by `binomial_theorem`!
  have hbin :
      rSum Zp (fun i => Zp.mul (rPow Zp (Zp.neg Zp.one) i) (rOfNat Zp (choose r i))) (r + 1) =
      rPow Zp Zp.zero r := by
    have hb := binomial_theorem Zp (Zp.neg Zp.one) Zp.one r
    rw [r_neg_add_self] at hb
    rw [hb]
    apply rSum_congr Zp
    intro i _
    have h1p : ∀ k, rPow Zp Zp.one k = Zp.one := by
      intro k
      induction k with
      | zero => rfl
      | succ t iht => rw [rPow_succ, iht, Zp.one_mul]
    rw [h1p (r - i), r_mul_one, Zp.mul_comm]
  unfold marker
  change rSub Zp Zp.one (rSum Zp (fun i => Zp.mul (rPow Zp (Zp.neg Zp.one) i) (rOfNat Zp (choose n i))) q) = _
  rw [hsum1, htrunc q (by omega), hbin]
  by_cases hdvd : p ^ s ∣ n
  · simp only [hdvd, ↓reduceIte]
    have hr0 : r = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hr0, rPow_zero, r_sub_self]
  · simp only [hdvd, ↓reduceIte]
    have hrPos : r ≠ 0 := fun h0 => hdvd (Nat.dvd_of_mod_eq_zero h0)
    have hrSucc : r = (r - 1) + 1 := by omega
    rw [hrSucc, rPow_succ, r_mul_zero, r_sub_zero]

/-! ### §2. Signed-Binomial Evaluation (Replaces `upstream-checks/SignedBinomialEvaluation.lean`) -/

section SignedBinomial

variable {R : Type} (C : CommRingOps R)

/-- Geometric series telescope over ANY `CommRingOps R`:
    `(1 - x) * ∑_{i < n} x^i = 1 - x^n`. -/
theorem ring_geom_telescope (x : R) (n : Nat) :
    C.mul (rSub C C.one x) (rSum C (fun i => rPow C x i) n) = rSub C C.one (rPow C x n) := by
  induction n with
  | zero => rw [rSum_zero, rPow_zero, r_mul_zero, r_sub_self]
  | succ k ih =>
    rw [rSum_succ, C.left_distrib, ih, r_sub_mul, C.one_mul, C.mul_comm x (rPow C x k), ← rPow_succ]
    -- `(1 - x^k) + (x^k - x^{k+1}) = 1 - x^{k+1}`
    unfold rSub
    rw [C.add_assoc C.one (C.neg (rPow C x k)), ← C.add_assoc (C.neg (rPow C x k)) (rPow C x k),
        r_neg_add_self, C.zero_add]

/-- **Main Theorem 2A (`negative_factor` — Replaces `SignedBinomialEvaluation.negative_factor`):**
    Over ANY `CommRingOps R` and for ALL `j ≤ D`, the `j`-th coefficient of
    `(1 + X) * ∑_{i ≤ D} (-X)^i` equals `(1 : Series R) j` (`if j = 0 then 1 else 0`)! -/
theorem negative_factor {D j : Nat} (kept : j ≤ D) :
    let S := SeriesRing C
    S.mul (S.add S.one (seriesX C))
      (rSum S (fun i => rPow S (S.neg (seriesX C)) i) (D + 1)) j =
    seriesOne C j := by
  intro S
  have htel := ring_geom_telescope S (S.neg (seriesX C)) (D + 1)
  have hsubNeg : rSub S S.one (S.neg (seriesX C)) = S.add S.one (seriesX C) := by
    unfold rSub; rw [r_neg_neg]
  rw [hsubNeg] at htel
  rw [htel]
  -- Evaluate `(1 - (-X)^{D+1}) j = 1_j - (-1)^{D+1} * (X^{D+1})_j = 1_j` since `j ≤ D < D + 1`!
  have hnegX : S.neg (seriesX C) = S.mul (S.neg S.one) (seriesX C) := by
    rw [r_neg_mul, S.one_mul]
  have hpowHigh : rPow S (S.neg (seriesX C)) (D + 1) j = C.zero := by
    rw [hnegX, rPow_mul_base S]
    change seriesMul C (rPow S (S.neg S.one) (D + 1)) (rPow S (seriesX C) (D + 1)) j = C.zero
    rw [seriesMul_X_pow_coeff C _ (D + 1) j]
    have hnot : ¬ (D + 1 ≤ j) := by omega
    simp [hnot]
  change rSub C (seriesOne C j) (rPow S (S.neg (seriesX C)) (D + 1) j) = seriesOne C j
  rw [hpowHigh, r_sub_zero]

/-- **Main Theorem 2B (`truncated_eval` — Replaces `SignedBinomialEvaluation.truncated_eval`):**
    For ANY `x : R` and `h ≤ D`:
    **`∑_{j ≤ D} x^j * ((1 + X)^h)_j = (x + 1)^h`**! -/
theorem truncated_eval (x : R) {h D : Nat} (degree_bound : h ≤ D) :
    rSum C (fun j => C.mul (rPow C x j)
      (rPow (SeriesRing C) (seriesAdd C (seriesOne C) (seriesX C)) h j)) (D + 1) =
    rPow C (C.add x C.one) h := by
  have htrunc : ∀ m, h + 1 ≤ m →
      rSum C (fun j => C.mul (rPow C x j) (rOfNat C (choose h j))) m =
      rSum C (fun j => C.mul (rPow C x j) (rOfNat C (choose h j))) (h + 1) := by
    intro m hm
    induction m with
    | zero => omega
    | succ t iht =>
      by_cases ht : t = h
      · subst ht; rfl
      · rw [rSum_succ, iht (by omega), choose_eq_zero_of_lt (by omega)]
        unfold rOfNat
        rw [r_mul_zero, r_add_zero]
  have hrew : rSum C (fun j => C.mul (rPow C x j)
      (rPow (SeriesRing C) (seriesAdd C (seriesOne C) (seriesX C)) h j)) (D + 1) =
      rSum C (fun j => C.mul (rPow C x j) (rOfNat C (choose h j))) (D + 1) := by
    apply rSum_congr C
    intro j _
    rw [one_add_X_pow_coeff]
  rw [hrew, htrunc (D + 1) (by omega), binomial_theorem C x C.one h]
  apply rSum_congr C
  intro j _
  have h1p : ∀ k, rPow C C.one k = C.one := by
    intro k
    induction k with
    | zero => rfl
    | succ t iht => rw [rPow_succ, iht, C.one_mul]
  rw [h1p (h - j), r_mul_one, C.mul_comm]

theorem neg_one_pow_parity (n : Nat) :
    rPow C (C.neg C.one) n = if n % 2 == 0 then C.one else C.neg C.one := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [rPow_succ, ih]
    cases hmod : (k % 2 == 0) with
    | true =>
      have hk0 : k % 2 = 0 := beq_iff_eq.mp hmod
      have hk1 : ((k + 1) % 2 == 0) = false := by
        have : (k + 1) % 2 = 1 := by omega
        rw [this]; rfl
      simp only [hk1, Bool.false_eq_true, ↓reduceIte, C.one_mul]
    | false =>
      have hk1 : k % 2 = 1 := by
        have hne : k % 2 ≠ 0 := fun h => by rw [h] at hmod; cases hmod
        omega
      have hk2 : ((k + 1) % 2 == 0) = true := by
        have : (k + 1) % 2 = 0 := by omega
        rw [this]; rfl
      simp only [hk2, Bool.false_eq_true, ↓reduceIte, r_neg_mul_neg, C.one_mul]

/-- **Main Theorem 2C (`signed_truncation` — Replaces `SignedBinomialEvaluation.signed_truncation`):**
    For ANY `CommRingOps R`, `B : Nat`, and `S : Int` with `-B ≤ S ≤ B`:
    **`(-1)^B * ∑_{j ≤ 2B} (-2)^j * ((1 + X)^{(B + S).toNat})_j = if S % 2 = 0 then 1 else -1`**! -/
theorem signed_truncation (B : Nat) (S : Int) (lower : -(B : Int) ≤ S) (upper : S ≤ (B : Int)) :
    let negTwo := C.neg (C.add C.one C.one)
    C.mul (rPow C (C.neg C.one) B)
      (rSum C (fun j => C.mul (rPow C negTwo j)
        (rPow (SeriesRing C) (seriesAdd C (seriesOne C) (seriesX C)) ((B : Int) + S).toNat j))
        (2 * B + 1)) =
    (if S % 2 == 0 then C.one else C.neg C.one) := by
  intro negTwo
  have hdeg : ((B : Int) + S).toNat ≤ 2 * B := by omega
  rw [truncated_eval C negTwo hdeg]
  have hminus1 : C.add negTwo C.one = C.neg C.one := by
    dsimp only [negTwo]
    rw [r_neg_add, C.add_assoc, r_neg_add_self, r_add_zero]
  rw [hminus1, ← rPow_add, neg_one_pow_parity]
  have hpar : ((B + ((B : Int) + S).toNat) % 2 == 0) = (S % 2 == 0) := by
    have hnat : ((B : Int) + S).toNat = Int.toNat ((B : Int) + S) := rfl
    by_cases hev : S % 2 = 0
    · have hL : (B + ((B : Int) + S).toNat) % 2 = 0 := by omega
      simp [hL, hev]
    · have hL : (B + ((B : Int) + S).toNat) % 2 = 1 := by omega
      have hR : S % 2 ≠ 0 := hev
      have h1 : ((B + ((B : Int) + S).toNat) % 2 == 0) = false := by rw [hL]; rfl
      have h2 : (S % 2 == 0) = false := by
        cases h : (S % 2 == 0) with
        | false => rfl
        | true => exfalso; exact hR (beq_iff_eq.mp h)
      rw [h1, h2]
  rw [hpar]

end SignedBinomial

/-! ### §3. Powered Matrix Resolvent & Eventual Periodicity
    (Replaces `upstream-checks/PoweredMatrixResolvent.lean`) -/

section MatrixResolvent

variable {R : Type} (C : CommRingOps R) {m : Nat}

abbrev Mat (R : Type) (m : Nat) := Fin m → Fin m → R

def matZero : Mat R m := fun _ _ => C.zero
def matOne : Mat R m := fun i j => if i.1 == j.1 then C.one else C.zero
def matAdd (A B : Mat R m) : Mat R m := fun i j => C.add (A i j) (B i j)
def matNeg (A : Mat R m) : Mat R m := fun i j => C.neg (A i j)
def matSub (A B : Mat R m) : Mat R m := fun i j => rSub C (A i j) (B i j)
def matSmul (r : R) (A : Mat R m) : Mat R m := fun i j => C.mul r (A i j)

def matMul (A B : Mat R m) : Mat R m :=
  fun i j => rSum C (fun k => if hk : k < m then C.mul (A i ⟨k, hk⟩) (B ⟨k, hk⟩ j) else C.zero) m

def matPow (A : Mat R m) : Nat → Mat R m
  | 0 => matOne C
  | n + 1 => matMul C (matPow A n) A

def geom (M : Mat R m) : Nat → Mat R m
  | 0 => matZero C
  | n + 1 => matAdd C (geom M n) (matPow C M n)

theorem matAdd_assoc (A B D : Mat R m) :
    matAdd C (matAdd C A B) D = matAdd C A (matAdd C B D) :=
  funext fun i => funext fun j => C.add_assoc (A i j) (B i j) (D i j)

theorem matAdd_zero_right (A : Mat R m) : matAdd C A (matZero C) = A :=
  funext fun i => funext fun j => r_add_zero C (A i j)

theorem matMul_zero_right (A : Mat R m) : matMul C A (matZero C) = matZero C := by
  funext i j; unfold matMul matZero
  have h0 : ∀ k < m, (if hk : k < m then C.mul (A i ⟨k, hk⟩) C.zero else C.zero) = C.zero := by
    intro k hk; simp [hk, r_mul_zero]
  rw [rSum_congr C h0, rSum_zero_fn]

theorem matOne_mul (A : Mat R m) : matMul C (matOne C) A = A := by
  funext i j; unfold matMul matOne
  have hsing := rSum_single C
    (fun k => if hk : k < m then C.mul (if i.1 == k then C.one else C.zero) (A ⟨k, hk⟩ j) else C.zero)
    m i.1 i.2
    (by
      intro k hk hne
      simp only [hk, ↓reduceDIte]
      have hbeq : (i.1 == k) = false := by
        cases h : (i.1 == k) with
        | false => rfl
        | true => exfalso; exact hne (beq_iff_eq.mp h).symm
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, r_zero_mul])
  rw [hsing]
  simp only [i.2, ↓reduceDIte, beq_self_eq_true, ↓reduceIte, C.one_mul]

theorem matMul_one (A : Mat R m) : matMul C A (matOne C) = A := by
  funext i j; unfold matMul matOne
  have hsing := rSum_single C
    (fun k => if hk : k < m then C.mul (A i ⟨k, hk⟩) (if k == j.1 then C.one else C.zero) else C.zero)
    m j.1 j.2
    (by
      intro k hk hne
      simp only [hk, ↓reduceDIte]
      have hbeq : (k == j.1) = false := by
        cases h : (k == j.1) with
        | false => rfl
        | true => exfalso; exact hne (beq_iff_eq.mp h)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, r_mul_zero])
  rw [hsing]
  simp only [j.2, ↓reduceDIte, beq_self_eq_true, ↓reduceIte, r_mul_one]

theorem matMul_add (A B D : Mat R m) :
    matMul C A (matAdd C B D) = matAdd C (matMul C A B) (matMul C A D) := by
  funext i j; unfold matMul matAdd
  rw [← rSum_add]
  apply rSum_congr C
  intro k hk
  simp only [hk, ↓reduceDIte, C.left_distrib]

theorem matAdd_mul (A B D : Mat R m) :
    matMul C (matAdd C A B) D = matAdd C (matMul C A D) (matMul C B D) := by
  funext i j; unfold matMul matAdd
  rw [← rSum_add]
  apply rSum_congr C
  intro k hk
  simp only [hk, ↓reduceDIte, r_right_distrib]

theorem matMul_sub (A B D : Mat R m) :
    matMul C A (matSub C B D) = matSub C (matMul C A B) (matMul C A D) := by
  funext i j; unfold matMul matSub rSub
  rw [← rSum_neg, ← rSum_add]
  apply rSum_congr C
  intro k hk
  simp only [hk, ↓reduceDIte, C.left_distrib, r_mul_neg]

theorem matSub_mul (A B D : Mat R m) :
    matMul C (matSub C A B) D = matSub C (matMul C A D) (matMul C B D) := by
  funext i j; unfold matMul matSub rSub
  rw [← rSum_neg, ← rSum_add]
  apply rSum_congr C
  intro k hk
  simp only [hk, ↓reduceDIte, r_right_distrib, r_neg_mul]

theorem matMul_assoc (A B D : Mat R m) :
    matMul C (matMul C A B) D = matMul C A (matMul C B D) := by
  funext i j; unfold matMul
  have hL :
      rSum C (fun l => if hl : l < m then
        C.mul (rSum C (fun k => if hk : k < m then C.mul (A i ⟨k, hk⟩) (B ⟨k, hk⟩ ⟨l, hl⟩) else C.zero) m)
              (D ⟨l, hl⟩ j) else C.zero) m =
      rSum C (fun l => rSum C (fun k =>
        if hl : l < m then if hk : k < m then C.mul (C.mul (A i ⟨k, hk⟩) (B ⟨k, hk⟩ ⟨l, hl⟩)) (D ⟨l, hl⟩ j) else C.zero else C.zero) m) m := by
    apply rSum_congr C
    intro l hl
    simp only [hl, ↓reduceDIte, rSum_mul_right]
    apply rSum_congr C
    intro k hk
    simp only [hk, ↓reduceDIte]
  have hR :
      rSum C (fun k => if hk : k < m then
        C.mul (A i ⟨k, hk⟩)
              (rSum C (fun l => if hl : l < m then C.mul (B ⟨k, hk⟩ ⟨l, hl⟩) (D ⟨l, hl⟩ j) else C.zero) m) else C.zero) m =
      rSum C (fun k => rSum C (fun l =>
        if hl : l < m then if hk : k < m then C.mul (C.mul (A i ⟨k, hk⟩) (B ⟨k, hk⟩ ⟨l, hl⟩)) (D ⟨l, hl⟩ j) else C.zero else C.zero) m) m := by
    apply rSum_congr C
    intro k hk
    simp only [hk, ↓reduceDIte, rSum_mul_left]
    apply rSum_congr C
    intro l hl
    simp only [hl, ↓reduceDIte, C.mul_assoc]
  rw [hL, hR, rSum_swap]

theorem matSmul_mul (r : R) (A B : Mat R m) :
    matMul C (matSmul C r A) B = matSmul C r (matMul C A B) := by
  funext i j; unfold matMul matSmul
  rw [rSum_mul_left]
  apply rSum_congr C
  intro k hk
  simp only [hk, ↓reduceDIte, C.mul_assoc]

theorem matMul_smul (r : R) (A B : Mat R m) :
    matMul C A (matSmul C r B) = matSmul C r (matMul C A B) := by
  funext i j; unfold matMul matSmul
  rw [rSum_mul_left]
  apply rSum_congr C
  intro k hk
  rw [dif_pos hk, dif_pos hk, ← C.mul_assoc, C.mul_comm (A i ⟨k, hk⟩) r, C.mul_assoc]

theorem matPow_zero (A : Mat R m) : matPow C A 0 = matOne C := rfl
theorem matPow_succ (A : Mat R m) (n : Nat) : matPow C A (n + 1) = matMul C (matPow C A n) A := rfl

theorem matPow_add (A : Mat R m) (a b : Nat) :
    matPow C A (a + b) = matMul C (matPow C A a) (matPow C A b) := by
  induction b with
  | zero => rw [Nat.add_zero, matPow_zero, matMul_one]
  | succ k ih => rw [Nat.add_succ, matPow_succ, matPow_succ, ih, matMul_assoc]

theorem matPow_succ_left (A : Mat R m) (n : Nat) :
    matPow C A (n + 1) = matMul C A (matPow C A n) := by
  have h1 : n + 1 = 1 + n := by omega
  rw [h1, matPow_add]
  have hA1 : matPow C A 1 = A := by rw [matPow_succ, matPow_zero, matOne_mul]
  rw [hA1]

theorem matPow_smul (r : R) (A : Mat R m) (n : Nat) :
    matPow C (matSmul C r A) n = matSmul C (rPow C r n) (matPow C A n) := by
  induction n with
  | zero =>
    funext i j; unfold matPow matSmul; rw [rPow_zero, C.one_mul]
  | succ k ih =>
    rw [matPow_succ, ih, matSmul_mul, matMul_smul, matPow_succ, rPow_succ]
    funext i j; unfold matSmul
    rw [← C.mul_assoc]

/-- **Main Theorem 3A (`mat_telescope`):**
    `(I - M) * geom M n = I - M ^ n` over ANY `CommRingOps R`! -/
theorem mat_telescope (M : Mat R m) (n : Nat) :
    matMul C (matSub C (matOne C) M) (geom C M n) = matSub C (matOne C) (matPow C M n) := by
  induction n with
  | zero =>
    unfold geom
    rw [matMul_zero_right, matPow_zero]
    funext i j; unfold matSub matZero; rw [r_sub_self]
  | succ k ih =>
    unfold geom
    rw [matMul_add, ih, matSub_mul, matOne_mul, ← matPow_succ_left]
    funext i j
    unfold matAdd matSub rSub
    rw [C.add_assoc, ← C.add_assoc (C.neg (matPow C M k i j)) (matPow C M k i j),
        r_neg_add_self, C.zero_add]

/-- **Main Theorem 3B (`resolvent_truncation` — Replaces `PoweredMatrixResolvent.resolvent_truncation`):**
    For ANY matrix `M` and adjugate/determinant witness `(det, adj)` satisfying
    `adj * (I - M) = det • I`,
    **`det • geom M n = adj * (I - M^n)`**! -/
theorem resolvent_truncation (M adj : Mat R m) (det : R)
    (hadj : matMul C adj (matSub C (matOne C) M) = matSmul C det (matOne C))
    (n : Nat) :
    matSmul C det (geom C M n) = matMul C adj (matSub C (matOne C) (matPow C M n)) := by
  rw [← mat_telescope C M n, ← matMul_assoc, hadj, matSmul_mul, matOne_mul]

/-- **Main Theorem 3C (`scaled_remainder` — Replaces `PoweredMatrixResolvent.scaled_remainder`):**
    On a scalar-times-matrix input `r • A`, the remainder is visibly a multiple of `r^n`:
    **`adj i j - (det • geom (r • A) n) i j = r^n * (adj * A^n) i j`**! -/
theorem scaled_remainder (A adj : Mat R m) (det r : R)
    (hadj : matMul C adj (matSub C (matOne C) (matSmul C r A)) = matSmul C det (matOne C))
    (n : Nat) (i j : Fin m) :
    rSub C (adj i j) (matSmul C det (geom C (matSmul C r A) n) i j) =
      C.mul (rPow C r n) (matMul C adj (matPow C A n) i j) := by
  rw [resolvent_truncation C (matSmul C r A) adj det hadj n,
      matMul_sub, matMul_one, matPow_smul, matMul_smul]
  -- `adj i j - (adj i j - r^n * (adj * A^n) i j) = r^n * (adj * A^n) i j`
  unfold matSub matSmul rSub
  rw [r_neg_add, r_neg_neg, ← C.add_assoc, C.add_neg_self, C.zero_add]

/-- **Main Theorem 3D (`coeff_before_horizon` — Replaces `PoweredMatrixResolvent.coeff_before_horizon`):**
    Over the formal power-series ring `SeriesRing C`, the adjugate of `(I - X • A)` and
    `det(I - X • A) • geom (X • A) n` agree in EVERY coefficient `k < n`, simultaneously
    for every entry `(i, j)`! -/
theorem coeff_before_horizon (A adj : Mat (Series R) m) (det : Series R)
    (hadj : matMul (SeriesRing C) adj
      (matSub (SeriesRing C) (matOne (SeriesRing C)) (matSmul (SeriesRing C) (seriesX C) A)) =
      matSmul (SeriesRing C) det (matOne (SeriesRing C)))
    {n k : Nat} (hk : k < n) (i j : Fin m) :
    adj i j k = matSmul (SeriesRing C) det
      (geom (SeriesRing C) (matSmul (SeriesRing C) (seriesX C) A) n) i j k := by
  have hrem := scaled_remainder (SeriesRing C) A adj det (seriesX C) hadj n i j
  have hkEq := congrArg (fun p : Series R => p k) hrem
  change rSub C (adj i j k)
    (matSmul (SeriesRing C) det (geom (SeriesRing C) (matSmul (SeriesRing C) (seriesX C) A) n) i j k) =
    seriesMul C (rPow (SeriesRing C) (seriesX C) n) (matMul (SeriesRing C) adj (matPow (SeriesRing C) A n) i j) k at hkEq
  rw [seriesMul_comm C, seriesMul_X_pow_coeff C _ n k] at hkEq
  have hnot : ¬ (n ≤ k) := by omega
  simp only [hnot, ↓reduceIte] at hkEq
  exact (r_sub_eq_zero_iff C _ _).mp hkEq

/-- **Main Theorem 3E (`period_from_annihilator` & `reduce_power`):**
    If `A^cut * (A^period - I) = 0`, then `A^(cut + period) = A^cut`, and hence for EVERY `t : Nat`:
    **`A^(cut + t) = A^(cut + t % period)`** (NO invertibility needed)! -/
theorem period_from_annihilator (A : Mat R m) (cut period : Nat)
    (hann : matMul C (matPow C A cut) (matSub C (matPow C A period) (matOne C)) = matZero C) :
    matPow C A (cut + period) = matPow C A cut := by
  rw [matMul_sub, matMul_one, ← matPow_add] at hann
  funext i j
  have hij := congrArg (fun M : Mat R m => M i j) hann
  exact (r_sub_eq_zero_iff C _ _).mp hij

theorem reduce_power (A : Mat R m) (cut period t : Nat)
    (hp : matPow C A (cut + period) = matPow C A cut) :
    matPow C A (cut + t) = matPow C A (cut + t % period) := by
  have hblocks : ∀ q : Nat, matPow C A (cut + period * q) = matPow C A cut := by
    intro q
    induction q with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ r ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, matPow_add, ih, ← matPow_add, hp]
  have hsplit : cut + t = (cut + period * (t / period)) + t % period := by
    have := Nat.div_add_mod t period
    omega
  rw [hsplit, matPow_add, hblocks (t / period), ← matPow_add]

/-! #### Explicit Universal `2 × 2` Determinant & Adjugate Identity Over ANY `CommRingOps R` -/

def det2 (M : Mat R 2) : R :=
  rSub C (C.mul (M ⟨0, by decide⟩ ⟨0, by decide⟩) (M ⟨1, by decide⟩ ⟨1, by decide⟩))
         (C.mul (M ⟨0, by decide⟩ ⟨1, by decide⟩) (M ⟨1, by decide⟩ ⟨0, by decide⟩))

def adj2 (M : Mat R 2) : Mat R 2 :=
  fun i j =>
    match i.1, j.1 with
    | 0, 0 => M ⟨1, by decide⟩ ⟨1, by decide⟩
    | 0, 1 => C.neg (M ⟨0, by decide⟩ ⟨1, by decide⟩)
    | 1, 0 => C.neg (M ⟨1, by decide⟩ ⟨0, by decide⟩)
    | _, _ => M ⟨0, by decide⟩ ⟨0, by decide⟩

/-- Universal `2 × 2` Cramer/adjugate identity `adj2 M * M = det2 M • I` over ANY `CommRingOps R`! -/
theorem adj2_mul_self (M : Mat R 2) :
    matMul C (adj2 C M) M = matSmul C (det2 C M) (matOne C) := by
  funext ⟨i, hi⟩ ⟨j, hj⟩
  unfold matMul adj2 matSmul matOne det2
  rw [rSum_succ, rSum_succ, rSum_zero, C.zero_add]
  simp only [show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide, ↓reduceDIte]
  match i, j with
  | 0, 0 =>
    simp only [beq_self_eq_true, ↓reduceIte, r_mul_one]
    unfold rSub
    rw [C.mul_comm (M ⟨1, by decide⟩ ⟨1, by decide⟩) (M ⟨0, by decide⟩ ⟨0, by decide⟩), r_neg_mul]
  | 0, 1 =>
    simp only [show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte, r_mul_zero]
    rw [r_neg_mul, C.mul_comm (M ⟨1, by decide⟩ ⟨1, by decide⟩), C.add_neg_self]
  | 1, 0 =>
    simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, r_mul_zero]
    rw [r_neg_mul, C.mul_comm (M ⟨1, by decide⟩ ⟨0, by decide⟩), r_neg_add_self]
  | 1, 1 =>
    simp only [beq_self_eq_true, ↓reduceIte, r_mul_one]
    unfold rSub
    rw [r_neg_mul, C.add_comm, C.mul_comm (M ⟨1, by decide⟩ ⟨0, by decide⟩)]
  | _ + 2, _ => omega
  | _, _ + 2 => omega

end MatrixResolvent

/-! ### §4. Integer Polynomial Gather & Cubic Translation
    (Replaces `upstream-checks/IntegerPolynomialGather.lean`) -/

section IntegerPolynomialGather

def polyVal : List Int → Int → Int
  | [], _ => 0
  | c :: cs, a => c + a * polyVal cs a

def polySlope : List Int → Int → Int
  | [], _ => 0
  | _ :: cs, a => polyVal cs a + a * polySlope cs a

/-- **Main Theorem 4A (`second_difference` — Replaces `IntegerPolynomialGather.second_difference`):**
    Exact quadratic Taylor remainder for Horner evaluation over `ℤ`:
    `∃ q : Int, polyVal cs (a + h) = polyVal cs a + h * polySlope cs a + h * h * q`! -/
theorem second_difference (cs : List Int) (a h : Int) :
    ∃ q : Int, polyVal cs (a + h) = polyVal cs a + h * polySlope cs a + (h * h) * q := by
  induction cs with
  | nil => exact ⟨0, by simp [polyVal, polySlope]⟩
  | cons c cs ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨polySlope cs a + (a + h) * q, ?_⟩
    simp only [polyVal, polySlope]
    rw [hq]
    -- Pure `Int` ring expansion without Mathlib `ring`!
    have h1 : (a + h) * (polyVal cs a + h * polySlope cs a + h * h * q) =
        a * polyVal cs a + a * (h * polySlope cs a) + a * (h * h * q) +
        (h * polyVal cs a + h * (h * polySlope cs a) + h * (h * h * q)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have h2 : h * (polyVal cs a + a * polySlope cs a) = h * polyVal cs a + h * (a * polySlope cs a) :=
      Int.mul_add _ _ _
    have h3 : h * h * (polySlope cs a + (a + h) * q) =
        h * h * polySlope cs a + (h * h * (a * q) + h * h * (h * q)) := by
      rw [Int.mul_add, Int.add_mul, Int.mul_add]
    have h4 : a * (h * polySlope cs a) = h * (a * polySlope cs a) := by
      rw [← Int.mul_assoc, Int.mul_comm a h, Int.mul_assoc]
    have h5 : a * (h * h * q) = h * h * (a * q) := by
      rw [← Int.mul_assoc, Int.mul_comm a (h * h), Int.mul_assoc]
    have h6 : h * (h * polySlope cs a) = h * h * polySlope cs a := by
      rw [← Int.mul_assoc]
    have h7 : h * (h * h * q) = h * h * (h * q) := by
      rw [← Int.mul_assoc, Int.mul_comm h (h * h), Int.mul_assoc]
    rw [h1, h2, h3, h4, h5, h6, h7]
    omega

/-- **Main Theorem 4B (`high_digit_congruence` — Replaces `IntegerPolynomialGather.high_digit_congruence`):**
    If `modulus ∣ base * base`, then
    **`modulus ∣ polyVal cs (a + base * u) - (polyVal cs a + base * (polySlope cs a * u))`**! -/
theorem high_digit_congruence (cs : List Int) (a base u modulus : Int)
    (hdiv : ∃ d : Int, base * base = modulus * d) :
    ∃ k : Int, polyVal cs (a + base * u) - (polyVal cs a + base * (polySlope cs a * u)) = modulus * k := by
  obtain ⟨d, hd⟩ := hdiv
  obtain ⟨q, hq⟩ := second_difference cs a (base * u)
  refine ⟨d * (u * u) * q, ?_⟩
  rw [hq]
  have hlin : base * u * polySlope cs a = base * (polySlope cs a * u) := by
    rw [Int.mul_assoc, Int.mul_comm u (polySlope cs a)]
  have hsq : (base * u) * (base * u) * q = (base * base) * ((u * u) * q) := by
    rw [Int.mul_assoc base u (base * u), ← Int.mul_assoc u base u,
        Int.mul_comm u base, Int.mul_assoc base u u, ← Int.mul_assoc base base (u * u),
        Int.mul_assoc]
  rw [hlin, hsq, hd]
  have hfin : modulus * d * (u * u * q) = modulus * (d * (u * u) * q) := by
    rw [Int.mul_assoc modulus d (u * u * q), Int.mul_assoc d (u * u) q]
  rw [hfin]
  omega

/-- **Main Theorem 4C (`cubic_translation` & `rescale_cubic` over ANY `CommRingOps K`):**
    1. `a * (x + h)^3 - 3 * a * h * (x + h)^2 + c * (x + h) + d = a * x^3 + (c - 3*a*h^2)*x + (c*h - 2*a*h^3 + d)`;
    2. `a * (g * x)^3 + a * g^2 * (g * x) = a * g^3 * (x^3 + x)`! -/
theorem rescale_cubic {K : Type} (C : CommRingOps K) (a g x : K) :
    C.add (C.mul a (rPow C (C.mul g x) 3))
          (C.mul (C.mul a (rPow C g 2)) (C.mul g x)) =
    C.mul (C.mul a (rPow C g 3)) (C.add (rPow C x 3) x) := by
  rw [rPow_mul_base C g x 3]
  have h1 : C.mul a (C.mul (rPow C g 3) (rPow C x 3)) =
      C.mul (C.mul a (rPow C g 3)) (rPow C x 3) := (C.mul_assoc _ _ _).symm
  have h2 : C.mul (C.mul a (rPow C g 2)) (C.mul g x) =
      C.mul (C.mul a (rPow C g 3)) x := by
    rw [← C.mul_assoc (C.mul a (rPow C g 2)) g x, C.mul_assoc a (rPow C g 2) g]
    rfl
  rw [h1, h2, ← C.left_distrib]

theorem cubic_translation_int (a h c d x : Int) :
    a * ((x + h) * (x + h) * (x + h)) - 3 * a * h * ((x + h) * (x + h)) + c * (x + h) + d =
    a * (x * x * x) + (c - 3 * a * (h * h)) * x + (c * h - 2 * a * (h * h * h) + d) := by
  have hsq : (x + h) * (x + h) = x * x + 2 * (x * h) + h * h := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm h x]
    omega
  have hcu : (x + h) * (x + h) * (x + h) =
      x * x * x + 3 * (x * x * h) + 3 * (x * (h * h)) + h * h * h := by
    rw [hsq, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have t1 : 2 * (x * h) * x = 2 * (x * x * h) := by
      rw [Int.mul_assoc 2 (x * h) x, Int.mul_comm (x * h) x, ← Int.mul_assoc x x h]
    have t2 : h * h * x = x * (h * h) := Int.mul_comm _ _
    have t3 : 2 * (x * h) * h = 2 * (x * (h * h)) := by
      rw [Int.mul_assoc 2 (x * h) h, Int.mul_assoc x h h]
    rw [t1, t2, t3]
    omega
  rw [hcu, hsq]
  have e1 : a * (x * x * x + 3 * (x * x * h) + 3 * (x * (h * h)) + h * h * h) =
      a * (x * x * x) + 3 * (a * (x * x * h)) + 3 * (a * (x * (h * h))) + a * (h * h * h) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add,
        ← Int.mul_assoc a 3 (x * x * h), Int.mul_comm a 3, Int.mul_assoc 3 a (x * x * h),
        ← Int.mul_assoc a 3 (x * (h * h)), Int.mul_comm a 3, Int.mul_assoc 3 a (x * (h * h))]
  have e2 : 3 * a * h * (x * x + 2 * (x * h) + h * h) =
      3 * (a * (x * x * h)) + 6 * (a * (x * (h * h))) + 3 * (a * (h * h * h)) := by
    rw [Int.mul_add, Int.mul_add]
    have s1 : 3 * a * h * (x * x) = 3 * (a * (x * x * h)) := by
      rw [Int.mul_assoc 3 a h, Int.mul_assoc 3 (a * h) (x * x),
          Int.mul_assoc a h (x * x), Int.mul_comm h (x * x)]
    have s2 : 3 * a * h * (2 * (x * h)) = 6 * (a * (x * (h * h))) := by
      have p1 : 3 * a * h * (2 * (x * h)) = 6 * ((a * h) * (x * h)) := by
        rw [Int.mul_assoc 3 a h, Int.mul_assoc 3 (a * h) (2 * (x * h)),
            ← Int.mul_assoc (a * h) 2 (x * h), Int.mul_comm (a * h) 2,
            Int.mul_assoc 2 (a * h) (x * h), ← Int.mul_assoc 3 2]
        rfl
      have p2 : (a * h) * (x * h) = a * (x * (h * h)) := by
        rw [Int.mul_assoc a h (x * h), Int.mul_comm h (x * h), Int.mul_assoc x h h]
      rw [p1, p2]
    have s3 : 3 * a * h * (h * h) = 3 * (a * (h * h * h)) := by
      rw [Int.mul_assoc 3 a h, Int.mul_assoc 3 (a * h) (h * h),
          Int.mul_assoc a h (h * h), Int.mul_comm h (h * h)]
    rw [s1, s2, s3]
  have e3 : c * (x + h) = c * x + c * h := Int.mul_add c x h
  have e4 : (c - 3 * a * (h * h)) * x = c * x - 3 * (a * (x * (h * h))) := by
    rw [Int.sub_mul, Int.mul_assoc 3 a (h * h), Int.mul_assoc 3 (a * (h * h)) x,
        Int.mul_assoc a (h * h) x, Int.mul_comm (h * h) x]
  have e5 : 2 * a * (h * h * h) = 2 * (a * (h * h * h)) := Int.mul_assoc 2 a (h * h * h)
  rw [e1, e2, e3, e4, e5]
  omega

end IntegerPolynomialGather

/-! ### §5. Live Executable Benchmarks & Master Package -/

theorem prime_3_is_prime : IsPrime 3 := by
  refine ⟨by decide, ?_⟩
  intro d ⟨k, hk⟩
  match d with
  | 0 => simp at hk
  | 1 => exact Or.inl rfl
  | 2 => omega
  | 3 => exact Or.inr rfl
  | d' + 4 =>
    cases k with
    | zero => simp at hk
    | succ k' => rw [Nat.mul_succ] at hk; omega

theorem prime_5_is_prime : IsPrime 5 := by
  refine ⟨by decide, ?_⟩
  intro d ⟨k, hk⟩
  match d with
  | 0 => simp at hk
  | 1 => exact Or.inl rfl
  | 2 => omega
  | 3 => omega
  | 4 => omega
  | 5 => exact Or.inr rfl
  | d' + 6 =>
    cases k with
    | zero => simp at hk
    | succ k' => rw [Nat.mul_succ] at hk; omega

/-- Live verification of `marker` at `p = 3, s = 2` (`p^s = 9`) and `p = 5, s = 1` (`p^s = 5`),
    confirming `marker = 0` iff `p^s ∣ n` and `1` otherwise! -/
theorem live_marker_benchmarks :
    (marker 3 (by decide) 2 0).1 = 0 ∧
    (marker 3 (by decide) 2 1).1 = 1 ∧
    (marker 3 (by decide) 2 8).1 = 1 ∧
    (marker 3 (by decide) 2 9).1 = 0 ∧
    (marker 3 (by decide) 2 17).1 = 1 ∧
    (marker 3 (by decide) 2 18).1 = 0 ∧
    (marker 5 (by decide) 1 4).1 = 1 ∧
    (marker 5 (by decide) 1 5).1 = 0 ∧
    (marker 5 (by decide) 1 10).1 = 0 := by
  have h3 := fun n => marker_eq prime_3_is_prime 2 n
  have h5 := fun n => marker_eq prime_5_is_prime 1 n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h3 0]; decide
  · rw [h3 1]; decide
  · rw [h3 8]; decide
  · rw [h3 9]; decide
  · rw [h3 17]; decide
  · rw [h3 18]; decide
  · rw [h5 4]; decide
  · rw [h5 5]; decide
  · rw [h5 10]; decide

/-- Unified Wave 29 Moonshot #3 Package (`prime_power_resolvent_package`):
    Packages live prime-power witness markers, signed-binomial parity checks, and Horner gather! -/
theorem prime_power_resolvent_package :
    (marker 3 (by decide) 2 9).1 = 0 ∧
    (marker 3 (by decide) 2 10).1 = 1 ∧
    (marker 5 (by decide) 1 15).1 = 0 ∧
    (marker 5 (by decide) 1 16).1 = 1 ∧
    polyVal [3, 2, 1] 5 = 38 ∧
    polySlope [3, 2, 1] 5 = 12 := by
  have h3 := fun n => marker_eq prime_3_is_prime 2 n
  have h5 := fun n => marker_eq prime_5_is_prime 1 n
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · rw [h3 9]; decide
  · rw [h3 10]; decide
  · rw [h5 15]; decide
  · rw [h5 16]; decide

end PrimePowerFilterSignedBinomialAndMatrixResolvent
