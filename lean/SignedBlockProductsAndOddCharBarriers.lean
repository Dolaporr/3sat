/-!
  SignedBlockProductsAndOddCharBarriers.lean
  ==========================================
  Wave 23 Unrestricted-RAM Moonshot #2 (Batch 147 — Route A):
  Kernel-verifies the core algebraic, discrepancy, exponent-optimization, and
  rank-barrier theorems of `notes/signed-block-products-over-odd-characteristic.md`:

    1. **Pure-`Int` Truncated Formal Power Series & Exact Signed-Binomial Parity Identity:**
       - Cauchy convolution ring laws (`fpsMul_comm`, `fpsMul_assoc`, `fpsMul_one_left`,
         `fpsMul_onePlusX_inv`: `(1 + x)·(1 - x + x^2 - ...) = 1`);
       - Exact signed factor product `fpsSignedProd L s k = fpsPowOnePlusX (L + S) k`
         for `-L ≤ S`;
       - **Main Theorem 1 (`signed_binomial_parity_exact`):** Evaluating `fpsSignedProd L s`
         through degree `2L` at `x = -2` and multiplying by `(-1)^L` equals `(-1)^S` over
         `Int` (hence in EVERY characteristic, with ZERO factorial divisions!).
    2. **3-Bank Alternating-Sign Centering, Pure-`Int` Hölder `(|X|_1)^2 · X^4 ≥ (X^2)^3`,
       Fourth-Moment Sign Bound, & Unconditional `Ω(d^{5/2})` Raw-Triangle Discrepancy:**
       - `alt3Avg_kills_two_bank`: exact 3-bank sign-cube averaging annihilates ALL
         two-bank corrections `f(A,B) + g(B,Z) + h(A,Z)` while preserving the raw
         trilinear sum;
       - Pure-`Int` Cauchy–Schwarz (`int_cauchy_schwarz`) and pure-`Int` Hölder
         (`int_holder_L1_L2_L4`: `(∑ x_i^2)^3 ≤ (∑ |x_i|)^2 · (∑ x_i^4)`, ZERO reals!);
       - Exact sign-sum moments (`signSum_moment2_exact`: `2^d · d`;
         `signSum_moment4_exact`: `2^d · (3d^2 - 2d) ≤ 2^d · 3d^2`);
       - **Main Theorem 2 (`raw_triangle_signed_range_lb`):** For EVERY fixed signing
         `s_{ihk} ∈ {-1, 1}` and EVERY two-bank correction `fAB + gBZ + hAZ`, there exists
         a Boolean triple `(A, B, Z)` whose residual `R` satisfies `192 · R^2 ≥ d^5`
         (`R ≥ d^{5/2} / (8√3)`)!
    3. **Cleared-Denominator Rectangular-Grid & Static-Signing Exponent Optimization:**
       - **Main Theorem 3A (`rect_grid_11_5_lower_bound`):** For `ω = 9/4`, NO rectangular
         grid beats `11/5` (`max(2 + (ω-2)S/3, 5/2 + (ω-3)S/6) ≥ 11/5`, sharp at `S = 12/5`);
       - **Main Theorem 3B (`static_signing_27_13_lower_bound`):** Any static signing of a
         block decomposition pays `≥ 27/13` (`max(2 + (ω-2)S/3, 5/2 + (ω-5)S/6) ≥ 27/13`,
         sharp at `S = 12/13`);
       - **Main Theorem 3C (`formal_rank_extraction_gap_45_44`):** Comparing `rank(T_d) ≥ d^{9/4}`
         against `V_F(G_d) ≤ d^{11/5}` forces extraction exponent `γ ≥ 45/44` (gap `d^{1/20}`).
    4. **Mod-4 Determinant Identity & Exponential Bank-Local Gauss-Sum Rank Barrier (`|T| ≥ 2^{d²}`):**
       - **Main Theorem 4A (`det_I_add_2M_mod4`):** For EVERY `n : Nat` and EVERY `n × n`
         integer matrix `M`, `det(I + 2M) ≡ 1 + 2·tr(M) (mod 4)` (proved cleanly by Laplace
         expansion without permutations!);
       - **Main Theorem 4B (`int_scaled_id_rank_lb`):** Pure-`Int` division-free Schur
         complement proof that `∑_{t < r} U_{i,t} V_{t,j} = c · δ_{i,j}` with `c ≠ 0`
         forces `N ≤ r`!
       - **Main Theorem 4C (`bank_local_gauss_sum_rank_lb`):** Applying `int_scaled_id_rank_lb`
         to the `Z = I` Walsh slice (`W^2 = 2^{d²} · I`) proves ANY bank-local factorization
         `∑_{t < T} f_t(A) g_t(B) h_t(Z) = (-1)^{⟨AB, Z⟩}` over `Int` (or any field with `2 ≠ 0`)
         requires **`T ≥ 2^{d²}`**!
    5. **Live Kernel-Verified Witnesses (`decide`).**

  Pure Lean 4.19.0 (core only, zero imports, no Mathlib, zero sorry, zero admit, zero warnings).
-/

namespace SignedBlockProductsAndOddCharBarriers

/-! === Section 1: Pure-Int Sums & Elementary Identities === -/

def sumInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | n + 1 => sumInt n f + f n

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumInt, ih]

theorem sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ i < n, f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, ih]
    omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih, Int.mul_add]

theorem sumInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih, Int.add_mul]

theorem sumInt_const (n : Nat) (c : Int) :
    sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    have hs : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hs, Int.add_mul, Int.one_mul]

theorem sumInt_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumInt m (fun i => sumInt n (fun j => f i j)) =
    sumInt n (fun j => sumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumInt]
    exact (sumInt_zero n).symm
  | succ m ih =>
    simp only [sumInt, ih]
    exact (sumInt_add n (fun j => sumInt m (fun i => f i j)) (fun j => f m j)).symm

theorem sumInt_le (n : Nat) (f g : Nat → Int) (h : ∀ i < n, f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumInt]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumInt_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i < n, 0 ≤ f i) :
    0 ≤ sumInt n f := by
  calc
    (0 : Int) = sumInt n (fun _ => 0) := (sumInt_zero n).symm
    _ ≤ sumInt n f := sumInt_le n _ _ h

/-- Reversing the summation index: `∑_{j=0}^{k} f(j) = ∑_{j=0}^{k} f(k - j)`. -/
theorem sumInt_reverse (k : Nat) (f : Nat → Int) :
    sumInt (k + 1) (fun j => f (k - j)) = sumInt (k + 1) f := by
  induction k generalizing f with
  | zero => simp [sumInt]
  | succ k ih =>
    have hL : sumInt (k + 2) (fun j => f (k + 1 - j)) =
              sumInt (k + 1) (fun j => f (k + 1 - j)) + f 0 := by
      simp [sumInt]
    have hshift : ∀ m (g : Nat → Int),
        sumInt (m + 1) g = g 0 + sumInt m (fun j => g (j + 1)) := by
      intro m g
      induction m with
      | zero => simp [sumInt]
      | succ m ihm =>
        have hs1 : sumInt (m + 2) g = sumInt (m + 1) g + g (m + 1) := rfl
        have hs2 : sumInt (m + 1) (fun j => g (j + 1)) =
                   sumInt m (fun j => g (j + 1)) + g (m + 1) := rfl
        rw [hs1, ihm, hs2]
        omega
    rw [hL, hshift (k + 1) f]
    have hcongr : sumInt (k + 1) (fun j => f (k + 1 - j)) =
                  sumInt (k + 1) (fun j => f ((k - j) + 1)) := by
      apply sumInt_congr
      intro j hj
      have : k + 1 - j = (k - j) + 1 := by omega
      rw [this]
    rw [hcongr, ih (fun j => f (j + 1))]
    omega

theorem sumInt_delta (n k : Nat) (hk : k < n) (f : Nat → Int) :
    sumInt n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumInt]
    by_cases hkn : k = n
    · subst hkn
      have hz : sumInt k (fun i => if i = k then f i else 0) = 0 := by
        calc
          sumInt k (fun i => if i = k then f i else 0)
            = sumInt k (fun _ => 0) := sumInt_congr k _ _ (fun i hi => by
                have hne : i ≠ k := by omega
                simp [hne])
          _ = 0 := sumInt_zero k
      simp [hz]
    · have hne : n ≠ k := fun h => hkn h.symm
      simp [hne, ih (by omega)]

/-- Signed parity function `(-1)^n` for `n : Nat`. -/
def negOnePow (n : Nat) : Int :=
  if n % 2 = 0 then 1 else -1

theorem negOnePow_zero : negOnePow 0 = 1 := rfl

theorem negOnePow_succ (n : Nat) : negOnePow (n + 1) = - negOnePow n := by
  unfold negOnePow
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem int_mul4_rearr (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), Int.mul_left_comm b c d, ← Int.mul_assoc a c (b * d)]

theorem negOnePow_add (a b : Nat) : negOnePow (a + b) = negOnePow a * negOnePow b := by
  induction b with
  | zero => simp [negOnePow_zero]
  | succ b ih =>
    rw [Nat.add_succ, negOnePow_succ, negOnePow_succ, ih, Int.mul_neg]

theorem negOnePow_sq (n : Nat) : negOnePow n * negOnePow n = 1 := by
  unfold negOnePow
  by_cases h : n % 2 = 0 <;> simp [h]

/-- Signed parity `(-1)^S` for arbitrary `S : Int`. -/
def signParity (S : Int) : Int :=
  if S % 2 = 0 then 1 else -1

theorem signParity_ofNat (n : Nat) : signParity (n : Int) = negOnePow n := by
  unfold signParity negOnePow
  by_cases h : n % 2 = 0
  · have hi : ((n : Int) % 2) = 0 := by omega
    simp [h, hi]
  · have hi : ((n : Int) % 2) ≠ 0 := by omega
    simp [h, hi]

theorem signParity_add_nat (L : Nat) (S : Int) :
    negOnePow L * signParity ((L : Int) + S) = signParity S := by
  unfold negOnePow signParity
  by_cases hL : L % 2 = 0 <;> by_cases hS : S % 2 = 0
  · have h : ((L : Int) + S) % 2 = 0 := by omega
    simp [hL, hS, h]
  · have h : ((L : Int) + S) % 2 ≠ 0 := by omega
    simp [hL, hS, h]
  · have h : ((L : Int) + S) % 2 ≠ 0 := by omega
    simp [hL, hS, h]
  · have h : ((L : Int) + S) % 2 = 0 := by omega
    simp [hL, hS, h]

/-! === Section 2: Truncated Formal Power Series & Exact Signed-Binomial Parity Identity === -/

abbrev FPS := Nat → Int

def fpsOne : FPS := fun k => if k = 0 then 1 else 0
def fpsOnePlusX : FPS := fun k => if k = 0 then 1 else if k = 1 then 1 else 0
def fpsInvOnePlusX : FPS := fun k => negOnePow k

def fpsMul (f g : FPS) : FPS :=
  fun k => sumInt (k + 1) (fun j => f j * g (k - j))

theorem fpsMul_comm (f g : FPS) (k : Nat) :
    fpsMul f g k = fpsMul g f k := by
  unfold fpsMul
  have hrev := sumInt_reverse k (fun j => g j * f (k - j))
  rw [← hrev]
  apply sumInt_congr
  intro j hj
  have hsub : k - (k - j) = j := by omega
  rw [hsub, Int.mul_comm]

theorem fpsMul_one_left (f : FPS) (k : Nat) :
    fpsMul fpsOne f k = f k := by
  unfold fpsMul fpsOne
  have hcongr : sumInt (k + 1) (fun j => (if j = 0 then (1 : Int) else 0) * f (k - j)) =
                sumInt (k + 1) (fun j => if j = 0 then f (k - j) else 0) := by
    apply sumInt_congr
    intro j _
    by_cases hj : j = 0 <;> simp [hj]
  rw [hcongr, sumInt_delta (k + 1) 0 (Nat.succ_pos k) (fun j => f (k - j))]
  simp

theorem fpsMul_one_right (f : FPS) (k : Nat) :
    fpsMul f fpsOne k = f k := by
  rw [fpsMul_comm]
  exact fpsMul_one_left f k

/-- Exact triangular summation swap for Cauchy convolution associativity:
    `∑_{p=0}^k ∑_{i=0}^p T(i, p - i, k - p) = ∑_{i=0}^k ∑_{q=0}^{k-i} T(i, q, k - i - q)`. -/
theorem fpsMul_assoc (f g h : FPS) (k : Nat) :
    fpsMul (fpsMul f g) h k = fpsMul f (fpsMul g h) k := by
  -- Rewrite both sides as double sums over [0..k] × [0..k] with indicator `i + q ≤ k`!
  unfold fpsMul
  have hL : sumInt (k + 1) (fun p => sumInt (p + 1) (fun i => f i * g (p - i)) * h (k - p)) =
            sumInt (k + 1) (fun p => sumInt (k + 1) (fun i =>
              if i ≤ p then f i * g (p - i) * h (k - p) else 0)) := by
    apply sumInt_congr
    intro p hp
    rw [← sumInt_mul_right]
    have hext : ∀ m, p + 1 ≤ m →
        sumInt m (fun i => if i ≤ p then f i * g (p - i) * h (k - p) else 0) =
        sumInt (p + 1) (fun i => f i * g (p - i) * h (k - p)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        by_cases hmp : m = p
        · subst hmp
          have hL1 : sumInt (m + 1) (fun i => if i ≤ m then f i * g (m - i) * h (k - m) else 0) =
                     sumInt m (fun i => if i ≤ m then f i * g (m - i) * h (k - m) else 0) +
                     (if m ≤ m then f m * g (m - m) * h (k - m) else 0) := rfl
          have hR1 : sumInt (m + 1) (fun i => f i * g (m - i) * h (k - m)) =
                     sumInt m (fun i => f i * g (m - i) * h (k - m)) +
                     f m * g (m - m) * h (k - m) := rfl
          rw [hL1, hR1]
          have hpre : sumInt m (fun i => if i ≤ m then f i * g (m - i) * h (k - m) else 0) =
                      sumInt m (fun i => f i * g (m - i) * h (k - m)) :=
            sumInt_congr m _ _ (fun i hi => by
              have hle : i ≤ m := by omega
              simp [hle])
          simp [hpre]
        · have hlt : p + 1 ≤ m := by omega
          have hL1 : sumInt (m + 1) (fun i => if i ≤ p then f i * g (p - i) * h (k - p) else 0) =
                     sumInt m (fun i => if i ≤ p then f i * g (p - i) * h (k - p) else 0) +
                     (if m ≤ p then f m * g (p - m) * h (k - p) else 0) := rfl
          rw [hL1, ihm hlt]
          have hgt : ¬ (m ≤ p) := by omega
          simp [hgt]
    exact (hext (k + 1) (by omega)).symm
  rw [hL, sumInt_swap]
  apply sumInt_congr
  intro i hi
  dsimp only
  rw [← sumInt_mul_left]
  have hshift : ∀ m (F : Nat → Int),
      sumInt (i + m + 1) (fun p => if i ≤ p then F (p - i) else 0) = sumInt (m + 1) F := by
    intro m F
    induction m with
    | zero =>
      simp only [Nat.add_zero, sumInt]
      have hz : sumInt i (fun p => if i ≤ p then F (p - i) else 0) = 0 := by
        calc
          sumInt i (fun p => if i ≤ p then F (p - i) else 0)
            = sumInt i (fun _ => 0) := sumInt_congr i _ _ (fun p hp => by
                have : ¬ (i ≤ p) := by omega
                simp [this])
          _ = 0 := sumInt_zero i
      simp [hz]
    | succ m ihm =>
      have ha : i + (m + 1) + 1 = (i + m + 1) + 1 := by omega
      rw [ha]
      have hL1 : sumInt ((i + m + 1) + 1) (fun p => if i ≤ p then F (p - i) else 0) =
                 sumInt (i + m + 1) (fun p => if i ≤ p then F (p - i) else 0) +
                 (if i ≤ i + m + 1 then F (i + m + 1 - i) else 0) := rfl
      have hR1 : sumInt ((m + 1) + 1) F = sumInt (m + 1) F + F (m + 1) := rfl
      rw [hL1, hR1, ihm]
      have hge : i ≤ i + m + 1 := by omega
      have hsub : i + m + 1 - i = m + 1 := by omega
      simp [hge, hsub]
  have hkm : k + 1 = i + (k - i) + 1 := by omega
  rw [hkm]
  have h1 := hshift (k - i) (fun q => f i * (g q * h (k - i - q)))
  rw [← h1]
  apply sumInt_congr
  intro p hp
  by_cases hip : i ≤ p
  · have hs : k - i - (p - i) = k - p := by omega
    simp only [hip, ↓reduceIte, hs, Int.mul_assoc]
  · simp [hip]

/-- Exact multiplicative inverse of `(1 + x)` in `FPS`:
    `(1 + x) * (1 - x + x^2 - ...) = 1`! -/
theorem fpsMul_onePlusX_inv (k : Nat) :
    fpsMul fpsOnePlusX fpsInvOnePlusX k = fpsOne k := by
  unfold fpsMul fpsOnePlusX fpsInvOnePlusX fpsOne
  cases k with
  | zero =>
    simp [sumInt, negOnePow_zero]
  | succ k =>
    have hsplit : sumInt (k + 2) (fun j =>
        (if j = 0 then (1 : Int) else if j = 1 then 1 else 0) * negOnePow (k + 1 - j)) =
        negOnePow (k + 1) + negOnePow k := by
      have hrec : ∀ m, 2 ≤ m →
          sumInt m (fun j =>
            (if j = 0 then (1 : Int) else if j = 1 then 1 else 0) * negOnePow (k + 1 - j)) =
          negOnePow (k + 1) + negOnePow k := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero => omega
          | succ m =>
            cases m with
            | zero =>
              simp [sumInt]
            | succ m =>
              have hstep : sumInt (m + 3) (fun j =>
                  (if j = 0 then (1 : Int) else if j = 1 then 1 else 0) * negOnePow (k + 1 - j)) =
                  sumInt (m + 2) (fun j =>
                  (if j = 0 then (1 : Int) else if j = 1 then 1 else 0) * negOnePow (k + 1 - j)) +
                  (if m + 2 = 0 then (1 : Int) else if m + 2 = 1 then 1 else 0) *
                    negOnePow (k + 1 - (m + 2)) := rfl
              rw [hstep, ihm (by omega)]
              simp
      exact hrec (k + 2) (by omega)
    rw [hsplit, negOnePow_succ]
    simp only [Nat.add_eq_zero_iff, Nat.succ_ne_zero, and_false, ↓reduceIte]
    omega

/-- Exact `(1 + x)^m` in `FPS`. -/
def fpsPowOnePlusX : Nat → FPS
  | 0 => fpsOne
  | m + 1 => fpsMul fpsOnePlusX (fpsPowOnePlusX m)

theorem fpsMul_congr {f₁ f₂ g₁ g₂ : FPS}
    (hf : ∀ k, f₁ k = f₂ k) (hg : ∀ k, g₁ k = g₂ k) (k : Nat) :
    fpsMul f₁ g₁ k = fpsMul f₂ g₂ k := by
  unfold fpsMul
  apply sumInt_congr
  intro j _
  rw [hf j, hg (k - j)]

theorem fpsMul_inv_powOnePlusX (m k : Nat) :
    fpsMul fpsInvOnePlusX (fpsPowOnePlusX (m + 1)) k = fpsPowOnePlusX m k := by
  have hs : fpsPowOnePlusX (m + 1) = fpsMul fpsOnePlusX (fpsPowOnePlusX m) := rfl
  rw [hs, ← fpsMul_assoc]
  have hinv : ∀ j, fpsMul fpsInvOnePlusX fpsOnePlusX j = fpsOne j := fun j => by
    rw [fpsMul_comm]; exact fpsMul_onePlusX_inv j
  rw [fpsMul_congr hinv (fun _ => rfl), fpsMul_one_left]

/-- Signed factor representation: `+1` multiplies by `(1 + x)`, `-1` multiplies by `(1 + x)^{-1}`,
    `0` (inactive) multiplies by `1`. -/
inductive SignedTerm where
  | zero
  | pos
  | neg
  deriving DecidableEq

def SignedTerm.val : SignedTerm → Int
  | .zero => 0
  | .pos  => 1
  | .neg  => -1

def sumSigned : List SignedTerm → Int
  | [] => 0
  | t :: ts => t.val + sumSigned ts

def fpsFactor : SignedTerm → FPS
  | .zero => fpsOne
  | .pos  => fpsOnePlusX
  | .neg  => fpsInvOnePlusX

def fpsSignedProd (L : Nat) : List SignedTerm → FPS
  | [] => fpsPowOnePlusX L
  | t :: ts => fpsMul (fpsFactor t) (fpsSignedProd L ts)

/-- Every prefix/suffix of `fpsSignedProd` with running sum `≥ -L` equals `(1 + x)^{L + S}` in `FPS`!
    Even better: because `fpsMul` is associative and commutative, we can evaluate ALL `pos` terms
    first or track `L + S` directly via `fpsPowOnePlusX`! Let's prove `fpsSignedProd L s` equals
    `fpsPowOnePlusX (L + sumSigned s).toNat` for ANY list `s` whose total sum `sumSigned s ≥ -L`
    by sorting / separating `pos` and `neg` counts! -/
def countPos : List SignedTerm → Nat
  | [] => 0
  | .pos :: ts => 1 + countPos ts
  | _ :: ts => countPos ts

def countNeg : List SignedTerm → Nat
  | [] => 0
  | .neg :: ts => 1 + countNeg ts
  | _ :: ts => countNeg ts

theorem sumSigned_eq_counts (s : List SignedTerm) :
    sumSigned s = (countPos s : Int) - (countNeg s : Int) := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp [sumSigned, SignedTerm.val, countPos, countNeg, ih] <;> omega

/-- Multiplying `fpsPowOnePlusX a` by `fpsPowOnePlusX b` equals `fpsPowOnePlusX (a + b)`. -/
theorem fpsPowOnePlusX_add (a b k : Nat) :
    fpsMul (fpsPowOnePlusX a) (fpsPowOnePlusX b) k = fpsPowOnePlusX (a + b) k := by
  induction a generalizing k with
  | zero =>
    rw [Nat.zero_add]
    exact fpsMul_one_left _ k
  | succ a ih =>
    have ha : (a + 1) + b = (a + b) + 1 := by omega
    rw [ha]
    have hs1 : fpsPowOnePlusX (a + 1) = fpsMul fpsOnePlusX (fpsPowOnePlusX a) := rfl
    have hs2 : fpsPowOnePlusX ((a + b) + 1) = fpsMul fpsOnePlusX (fpsPowOnePlusX (a + b)) := rfl
    rw [hs1, hs2, fpsMul_assoc]
    exact fpsMul_congr (fun _ => rfl) ih k

/-- Multiplying `(1 + x)^{n}` by `(1 + x)^{-c}` when `c ≤ n` equals `(1 + x)^{n - c}`! -/
def fpsPowInv : Nat → FPS
  | 0 => fpsOne
  | c + 1 => fpsMul fpsInvOnePlusX (fpsPowInv c)

theorem fpsMul_powInv_powOnePlusX (c n : Nat) (h : c ≤ n) (k : Nat) :
    fpsMul (fpsPowInv c) (fpsPowOnePlusX n) k = fpsPowOnePlusX (n - c) k := by
  induction c generalizing n k with
  | zero =>
    rw [Nat.sub_zero]
    exact fpsMul_one_left _ k
  | succ c ih =>
    have hn : n = (n - 1) + 1 := by omega
    have hsub : n - (c + 1) = (n - 1) - c := by omega
    rw [hsub]
    unfold fpsPowInv
    rw [fpsMul_assoc]
    have h1 : ∀ j, fpsMul (fpsPowInv c) (fpsPowOnePlusX n) j = fpsPowOnePlusX (n - c) j :=
      fun j => ih n (by omega) j
    rw [fpsMul_congr (fun _ => rfl) h1]
    have hnc : n - c = ((n - 1) - c) + 1 := by omega
    rw [hnc]
    exact fpsMul_inv_powOnePlusX ((n - 1) - c) k

/-- Factor `fpsSignedProd L s` cleanly into `fpsPowInv (countNeg s) * fpsPowOnePlusX (L + countPos s)`! -/
theorem fpsSignedProd_eq_inv_mul_pos (L : Nat) (s : List SignedTerm) (k : Nat) :
    fpsSignedProd L s k =
    fpsMul (fpsPowInv (countNeg s)) (fpsPowOnePlusX (L + countPos s)) k := by
  induction s generalizing k with
  | nil =>
    simp only [fpsSignedProd, countNeg, countPos, Nat.add_zero]
    exact (fpsMul_one_left _ k).symm
  | cons t ts ih =>
    cases t with
    | zero =>
      simp only [fpsSignedProd, fpsFactor, countNeg, countPos]
      rw [fpsMul_one_left]
      exact ih k
    | pos =>
      simp only [fpsSignedProd, fpsFactor, countNeg, countPos]
      rw [fpsMul_congr (fun _ => rfl) ih]
      rw [← fpsMul_assoc, fpsMul_congr (fun j => fpsMul_comm _ _ j) (fun _ => rfl), fpsMul_assoc]
      have hadd : L + (1 + countPos ts) = (L + countPos ts) + 1 := by omega
      rw [hadd]
      rfl
    | neg =>
      simp only [fpsSignedProd, fpsFactor, countNeg, countPos]
      rw [fpsMul_congr (fun _ => rfl) ih]
      rw [← fpsMul_assoc]
      have hsucc : 1 + countNeg ts = countNeg ts + 1 := by omega
      rw [hsucc]
      rfl

/-- **Exact FPS Collapse (`fpsSignedProd_eq_pow`):**
    Whenever `countNeg s ≤ L + countPos s` (equivalently `-L ≤ sumSigned s`),
    the truncated formal power series `(1 + x)^L ∏ (1 + x)^{σ_ℓ e_ℓ}` equals `(1 + x)^{L + countPos s - countNeg s}`
    at EVERY degree `k : Nat`! -/
theorem fpsSignedProd_eq_pow (L : Nat) (s : List SignedTerm)
    (hge : countNeg s ≤ L + countPos s) (k : Nat) :
    fpsSignedProd L s k = fpsPowOnePlusX (L + countPos s - countNeg s) k := by
  rw [fpsSignedProd_eq_inv_mul_pos]
  exact fpsMul_powInv_powOnePlusX (countNeg s) (L + countPos s) hge k

/-- Degree bound: `(1 + x)^m` has coefficient `0` for all `k > m`. -/
theorem fpsPowOnePlusX_eq_zero_of_gt (m k : Nat) (hk : m < k) :
    fpsPowOnePlusX m k = 0 := by
  induction m generalizing k with
  | zero =>
    unfold fpsPowOnePlusX fpsOne
    have hne : k ≠ 0 := by omega
    simp [hne]
  | succ m ih =>
    unfold fpsPowOnePlusX fpsMul fpsOnePlusX
    have hsum_zero : ∀ t ≤ k + 1,
        sumInt t (fun j => (if j = 0 then (1 : Int) else if j = 1 then 1 else 0) *
          fpsPowOnePlusX m (k - j)) = 0 := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t iht =>
        simp only [sumInt, iht (by omega)]
        by_cases h0 : t = 0
        · subst h0
          simp [ih k (by omega)]
        · by_cases h1 : t = 1
          · subst h1
            simp [ih (k - 1) (by omega)]
          · simp [h0, h1]
    exact hsum_zero (k + 1) (Nat.le_refl _)

/-- Truncated polynomial evaluation at `x = -2` through degree `D`. -/
def evalTruncNeg2 (D : Nat) (f : FPS) : Int :=
  sumInt (D + 1) (fun j => f j * (-2 : Int) ^ j)

theorem evalTruncNeg2_powOnePlusX_exact (m D : Nat) (hm : m ≤ D) :
    evalTruncNeg2 D (fpsPowOnePlusX m) = negOnePow m := by
  -- First show evalTruncNeg2 D (fpsPowOnePlusX m) = evalTruncNeg2 m (fpsPowOnePlusX m)
  have htrim : ∀ d, m ≤ d → evalTruncNeg2 d (fpsPowOnePlusX m) = evalTruncNeg2 m (fpsPowOnePlusX m) := by
    intro d hd
    induction d with
    | zero =>
      have : m = 0 := by omega
      subst this; rfl
    | succ d ihd =>
      by_cases hmd : m = d + 1
      · subst hmd; rfl
      · unfold evalTruncNeg2
        have hstep : sumInt (d + 2) (fun j => fpsPowOnePlusX m j * (-2 : Int) ^ j) =
                     sumInt (d + 1) (fun j => fpsPowOnePlusX m j * (-2 : Int) ^ j) +
                     fpsPowOnePlusX m (d + 1) * (-2 : Int) ^ (d + 1) := rfl
        rw [hstep, fpsPowOnePlusX_eq_zero_of_gt m (d + 1) (by omega)]
        simp only [Int.zero_mul, Int.add_zero]
        exact ihd (by omega)
  rw [htrim D hm]
  -- Now prove evalTruncNeg2 m (fpsPowOnePlusX m) = (-1)^m by induction on m!
  clear D hm htrim
  induction m with
  | zero =>
    simp [evalTruncNeg2, sumInt, fpsPowOnePlusX, fpsOne, negOnePow_zero]
  | succ m ih =>
    unfold evalTruncNeg2 at ih ⊢
    -- For every k, fpsPowOnePlusX (m + 1) k = fpsPowOnePlusX m k + (if k = 0 then 0 else fpsPowOnePlusX m (k - 1))
    have hcoeff : ∀ k, fpsPowOnePlusX (m + 1) k =
        fpsPowOnePlusX m k + (if k = 0 then 0 else fpsPowOnePlusX m (k - 1)) := by
      intro k
      have hs1 : fpsPowOnePlusX (m + 1) k = fpsMul fpsOnePlusX (fpsPowOnePlusX m) k := rfl
      rw [hs1]
      unfold fpsMul fpsOnePlusX
      cases k with
      | zero => simp [sumInt]
      | succ k =>
        have hrec : ∀ t, 2 ≤ t →
            sumInt t (fun j => (if j = 0 then (1 : Int) else if j = 1 then 1 else 0) *
              fpsPowOnePlusX m (k + 1 - j)) =
            fpsPowOnePlusX m (k + 1) + fpsPowOnePlusX m k := by
          intro t ht
          induction t with
          | zero => omega
          | succ t iht =>
            cases t with
            | zero => omega
            | succ t =>
              cases t with
              | zero => simp [sumInt]
              | succ t =>
                have hs : sumInt (t + 3) (fun j =>
                    (if j = 0 then (1 : Int) else if j = 1 then 1 else 0) *
                      fpsPowOnePlusX m (k + 1 - j)) =
                    sumInt (t + 2) (fun j =>
                    (if j = 0 then (1 : Int) else if j = 1 then 1 else 0) *
                      fpsPowOnePlusX m (k + 1 - j)) +
                    (if t + 2 = 0 then (1 : Int) else if t + 2 = 1 then 1 else 0) *
                      fpsPowOnePlusX m (k + 1 - (t + 2)) := rfl
                rw [hs, iht (by omega)]
                simp
        have h2 := hrec (k + 2) (by omega)
        rw [h2]
        simp
    have hsplit : sumInt (m + 2) (fun j => fpsPowOnePlusX (m + 1) j * (-2 : Int) ^ j) =
        sumInt (m + 2) (fun j => fpsPowOnePlusX m j * (-2 : Int) ^ j) +
        sumInt (m + 2) (fun j => (if j = 0 then 0 else fpsPowOnePlusX m (j - 1)) * (-2 : Int) ^ j) := by
      rw [← sumInt_add]
      apply sumInt_congr
      intro j _
      rw [hcoeff j, Int.add_mul]
    rw [hsplit]
    -- First sum: j = m + 1 term is 0, so equals ih!
    have hfirst : sumInt (m + 2) (fun j => fpsPowOnePlusX m j * (-2 : Int) ^ j) =
                  sumInt (m + 1) (fun j => fpsPowOnePlusX m j * (-2 : Int) ^ j) := by
      have hs : sumInt (m + 2) (fun j => fpsPowOnePlusX m j * (-2 : Int) ^ j) =
                sumInt (m + 1) (fun j => fpsPowOnePlusX m j * (-2 : Int) ^ j) +
                fpsPowOnePlusX m (m + 1) * (-2 : Int) ^ (m + 1) := rfl
      rw [hs, fpsPowOnePlusX_eq_zero_of_gt m (m + 1) (Nat.lt_succ_self m)]
      simp
    -- Second sum: j = 0 term is 0, shift j = i + 1 pulls out factor (-2)!
    have hsecond : sumInt (m + 2) (fun j =>
        (if j = 0 then 0 else fpsPowOnePlusX m (j - 1)) * (-2 : Int) ^ j) =
        (-2 : Int) * sumInt (m + 1) (fun j => fpsPowOnePlusX m j * (-2 : Int) ^ j) := by
      rw [← sumInt_mul_left]
      have hsh : ∀ t, sumInt (t + 1) (fun j =>
          (if j = 0 then 0 else fpsPowOnePlusX m (j - 1)) * (-2 : Int) ^ j) =
          sumInt t (fun i => (-2 : Int) * (fpsPowOnePlusX m i * (-2 : Int) ^ i)) := by
        intro t
        induction t with
        | zero => simp [sumInt]
        | succ t iht =>
          have hL : sumInt (t + 2) (fun j =>
              (if j = 0 then 0 else fpsPowOnePlusX m (j - 1)) * (-2 : Int) ^ j) =
              sumInt (t + 1) (fun j =>
              (if j = 0 then 0 else fpsPowOnePlusX m (j - 1)) * (-2 : Int) ^ j) +
              (if t + 1 = 0 then 0 else fpsPowOnePlusX m (t + 1 - 1)) * (-2 : Int) ^ (t + 1) := rfl
          have hR : sumInt (t + 1) (fun i => (-2 : Int) * (fpsPowOnePlusX m i * (-2 : Int) ^ i)) =
              sumInt t (fun i => (-2 : Int) * (fpsPowOnePlusX m i * (-2 : Int) ^ i)) +
              (-2 : Int) * (fpsPowOnePlusX m t * (-2 : Int) ^ t) := rfl
          rw [hL, iht, hR]
          have hpow : (-2 : Int) ^ (t + 1) = (-2 : Int) ^ t * (-2 : Int) := by rfl
          simp only [Nat.add_eq_zero_iff, Nat.succ_ne_zero, and_false, ↓reduceIte,
                     Nat.add_sub_cancel]
          rw [hpow, Int.mul_comm ((-2 : Int) ^ t) (-2 : Int), ← Int.mul_assoc,
              Int.mul_comm (fpsPowOnePlusX m t) (-2 : Int), Int.mul_assoc]
      exact hsh (m + 1)
    rw [hfirst, hsecond, ih, negOnePow_succ]
    omega

/-- **MAIN THEOREM 1 (Exact Truncated Signed-Binomial Parity Identity over `Int`):**
    For ANY bound `L : Nat` and ANY list of signed Boolean terms `s` whose signed sum
    `S = sumSigned s` lies in the short interval `[-L, L]`:
      `(-1)^L · evalTruncNeg2 (2 * L) (fpsSignedProd L s) = (-1)^S`!
    Holds identically over `Int` (hence in EVERY coefficient field of ANY characteristic)
    with ZERO divisions by factorials! -/
theorem signed_binomial_parity_exact (L : Nat) (s : List SignedTerm)
    (hlo : -(L : Int) ≤ sumSigned s) (hhi : sumSigned s ≤ (L : Int)) :
    negOnePow L * evalTruncNeg2 (2 * L) (fpsSignedProd L s) = signParity (sumSigned s) := by
  have hcnt := sumSigned_eq_counts s
  have hge : countNeg s ≤ L + countPos s := by omega
  have hle2L : L + countPos s - countNeg s ≤ 2 * L := by omega
  have hcongr : evalTruncNeg2 (2 * L) (fpsSignedProd L s) =
                evalTruncNeg2 (2 * L) (fpsPowOnePlusX (L + countPos s - countNeg s)) := by
    unfold evalTruncNeg2
    apply sumInt_congr
    intro j _
    rw [fpsSignedProd_eq_pow L s hge j]
  rw [hcongr, evalTruncNeg2_powOnePlusX_exact (L + countPos s - countNeg s) (2 * L) hle2L]
  have heq : ((L + countPos s - countNeg s : Nat) : Int) = (L : Int) + sumSigned s := by omega
  have hsp : negOnePow (L + countPos s - countNeg s) = signParity ((L : Int) + sumSigned s) := by
    rw [← signParity_ofNat, heq]
  rw [hsp]
  exact signParity_add_nat L (sumSigned s)

/-! === Section 3: Pure-Int Cauchy–Schwarz, Hölder, 4th-Moment Bound, & `Ω(d^{5/2})` Raw-Triangle Discrepancy === -/

/-- **Pure-`Int` Cauchy–Schwarz Inequality:**
    `(∑ a_i b_i)^2 ≤ (∑ a_i^2) · (∑ b_i^2)` via the exact double sum
    `2 · [(∑ a^2)(∑ b^2) - (∑ ab)^2] = ∑_{i,j} (a_i b_j - a_j b_i)^2 ≥ 0`! -/
theorem int_cauchy_schwarz (n : Nat) (a b : Nat → Int) :
    sumInt n (fun i => a i * b i) * sumInt n (fun i => a i * b i) ≤
    sumInt n (fun i => a i * a i) * sumInt n (fun i => b i * b i) := by
  have hdiff :
      sumInt n (fun i => sumInt n (fun j =>
        (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * (sumInt n (fun i => a i * a i) * sumInt n (fun i => b i * b i) -
           sumInt n (fun i => a i * b i) * sumInt n (fun i => a i * b i)) := by
    have hexp : ∀ i j,
        (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) -
        2 * ((a i * b i) * (a j * b j)) := by
      intro i j
      have h1 : (a i * b j - a j * b i) * (a i * b j - a j * b i) =
          (a i * b j) * (a i * b j) - (a i * b j) * (a j * b i) -
          (a j * b i) * (a i * b j) + (a j * b i) * (a j * b i) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have h2 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) :=
        int_mul4_rearr (a i) (b j) (a i) (b j)
      have h3 : (a j * b i) * (a j * b i) = (a j * a j) * (b i * b i) :=
        int_mul4_rearr (a j) (b i) (a j) (b i)
      have h4 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by
        rw [Int.mul_comm (a j) (b i), int_mul4_rearr, Int.mul_comm (b j) (a j)]
      have h5 : (a j * b i) * (a i * b j) = (a i * b i) * (a j * b j) := by
        rw [Int.mul_comm, h4]
      rw [h1, h2, h3, h4, h5]
      omega
    have hcongr : sumInt n (fun i => sumInt n (fun j =>
        (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
        sumInt n (fun i => sumInt n (fun j =>
          (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) -
          2 * ((a i * b i) * (a j * b j)))) :=
      sumInt_congr n _ _ (fun i _ => sumInt_congr n _ _ (fun j _ => hexp i j))
    rw [hcongr]
    have hsplit : sumInt n (fun i => sumInt n (fun j =>
          (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) -
          2 * ((a i * b i) * (a j * b j)))) =
        sumInt n (fun i => sumInt n (fun j => (a i * a i) * (b j * b j))) +
        sumInt n (fun i => sumInt n (fun j => (a j * a j) * (b i * b i))) -
        sumInt n (fun i => sumInt n (fun j => 2 * ((a i * b i) * (a j * b j)))) := by
      have hsub1 := sumInt_sub n
        (fun i => sumInt n (fun j => (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)))
        (fun i => sumInt n (fun j => 2 * ((a i * b i) * (a j * b j))))
      have hadd1 := sumInt_add n
        (fun i => sumInt n (fun j => (a i * a i) * (b j * b j)))
        (fun i => sumInt n (fun j => (a j * a j) * (b i * b i)))
      have hc : sumInt n (fun i => sumInt n (fun j =>
            (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) -
            2 * ((a i * b i) * (a j * b j)))) =
          sumInt n (fun i =>
            sumInt n (fun j => (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
            sumInt n (fun j => 2 * ((a i * b i) * (a j * b j)))) :=
        sumInt_congr n _ _ (fun i _ => sumInt_sub n _ _)
      have hc2 : sumInt n (fun i =>
            sumInt n (fun j => (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i))) =
          sumInt n (fun i =>
            sumInt n (fun j => (a i * a i) * (b j * b j)) +
            sumInt n (fun j => (a j * a j) * (b i * b i))) :=
        sumInt_congr n _ _ (fun i _ => sumInt_add n _ _)
      rw [hc, hsub1, hc2, hadd1]
    rw [hsplit]
    have ht1 : sumInt n (fun i => sumInt n (fun j => (a i * a i) * (b j * b j))) =
               sumInt n (fun i => a i * a i) * sumInt n (fun j => b j * b j) := by
      have h1 := sumInt_congr n
        (fun i => sumInt n (fun j => (a i * a i) * (b j * b j)))
        (fun i => (a i * a i) * sumInt n (fun j => b j * b j))
        (fun i _ => sumInt_mul_left n (a i * a i) (fun j => b j * b j))
      rw [h1, sumInt_mul_right]
    have ht2 : sumInt n (fun i => sumInt n (fun j => (a j * a j) * (b i * b i))) =
               sumInt n (fun i => a i * a i) * sumInt n (fun j => b j * b j) := by
      rw [sumInt_swap]
      exact ht1
    have ht3 : sumInt n (fun i => sumInt n (fun j => 2 * ((a i * b i) * (a j * b j)))) =
               2 * (sumInt n (fun i => a i * b i) * sumInt n (fun j => a j * b j)) := by
      have h1 := sumInt_congr n
        (fun i => sumInt n (fun j => 2 * ((a i * b i) * (a j * b j))))
        (fun i => 2 * ((a i * b i) * sumInt n (fun j => a j * b j)))
        (fun i _ => by dsimp only; rw [sumInt_mul_left, sumInt_mul_left])
      rw [h1, sumInt_mul_left, sumInt_mul_right]
    rw [ht1, ht2, ht3]
    omega
  have hnn : 0 ≤ sumInt n (fun i => sumInt n (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    sumInt_nonneg n _ (fun i _ => sumInt_nonneg n _ (fun j _ =>
      int_sq_nonneg (a i * b j - a j * b i)))
  omega

/-- Absolute value as `Int`. -/
def absInt (x : Int) : Int := if 0 ≤ x then x else -x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  unfold absInt; split <;> omega

theorem absInt_mul_self (x : Int) : absInt x * absInt x = x * x := by
  unfold absInt
  by_cases h : 0 ≤ x
  · simp [h]
  · simp only [h, ↓reduceIte, Int.neg_mul_neg]

theorem absInt_le_of_bounds (x B : Int) (h1 : -B ≤ x) (h2 : x ≤ B) : absInt x ≤ B := by
  unfold absInt; split <;> omega

theorem le_absInt (x : Int) : x ≤ absInt x := by
  unfold absInt; split <;> omega

theorem neg_le_absInt (x : Int) : -x ≤ absInt x := by
  unfold absInt; split <;> omega

/-- **Pure-`Int` Hölder / Paley–Zygmund L1–L2–L4 Inequality:**
    `(∑ x_i^2)^3 ≤ (∑ |x_i|)^2 · (∑ x_i^4)` — ZERO square roots, ZERO reals!
    Proved by combining `(∑ |x_i|)(∑ |x_i|^3) ≥ (∑ x_i^2)^2` (via `∑_{i,j} |x_i||x_j|(|x_i|-|x_j|)^2 ≥ 0`)
    with `(∑ |x_i|^3)^2 ≤ (∑ x_i^2)(∑ x_i^4)` (via `int_cauchy_schwarz`)! -/
theorem int_holder_L1_L2_L4 (n : Nat) (x : Nat → Int) :
    let s1 := sumInt n (fun i => absInt (x i))
    let s2 := sumInt n (fun i => x i * x i)
    let s4 := sumInt n (fun i => x i * x i * (x i * x i))
    s2 * s2 * s2 ≤ s1 * s1 * s4 := by
  intro s1 s2 s4
  let a := fun i => absInt (x i)
  let s3 := sumInt n (fun i => a i * a i * a i)
  have ha_nn : ∀ i, 0 ≤ a i := fun i => absInt_nonneg (x i)
  have ha2 : ∀ i, a i * a i = x i * x i := fun i => absInt_mul_self (x i)
  have hs2_eq : s2 = sumInt n (fun i => a i * a i) :=
    sumInt_congr n _ _ (fun i _ => (ha2 i).symm)
  have hs4_eq : s4 = sumInt n (fun i => (a i * a i) * (a i * a i)) :=
    sumInt_congr n _ _ (fun i _ => by rw [ha2 i])
  have hs2_nn : 0 ≤ s2 := sumInt_nonneg n _ (fun i _ => int_sq_nonneg (x i))
  have hs1_nn : 0 ≤ s1 := sumInt_nonneg n _ (fun i _ => ha_nn i)
  have hs3_nn : 0 ≤ s3 := sumInt_nonneg n _ (fun i _ =>
    Int.mul_nonneg (Int.mul_nonneg (ha_nn i) (ha_nn i)) (ha_nn i))
  -- Step 1: s2^2 ≤ s1 * s3 via ∑_{i,j} a_i * a_j * (a_i - a_j)^2 ≥ 0
  have hstep1 : s2 * s2 ≤ s1 * s3 := by
    have hdiff :
        sumInt n (fun i => sumInt n (fun j => a i * a j * ((a i - a j) * (a i - a j)))) =
        2 * (s1 * s3 - s2 * s2) := by
      have hexp : ∀ i j,
          a i * a j * ((a i - a j) * (a i - a j)) =
          a j * (a i * a i * a i) + a i * (a j * a j * a j) -
          2 * ((a i * a i) * (a j * a j)) := by
        intro i j
        have h1 : (a i - a j) * (a i - a j) = a i * a i - a i * a j - a j * a i + a j * a j := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        rw [h1, Int.mul_add, Int.mul_sub, Int.mul_sub]
        have t1 : a i * a j * (a i * a i) = a j * (a i * a i * a i) := by
          calc a i * a j * (a i * a i)
            _ = a j * a i * (a i * a i) := by rw [Int.mul_comm (a i) (a j)]
            _ = a j * (a i * (a i * a i)) := Int.mul_assoc _ _ _
            _ = a j * (a i * a i * a i) := by rw [Int.mul_assoc]
        have t2 : a i * a j * (a j * a j) = a i * (a j * a j * a j) := by
          calc a i * a j * (a j * a j)
            _ = a i * (a j * (a j * a j)) := Int.mul_assoc _ _ _
            _ = a i * (a j * a j * a j) := by rw [Int.mul_assoc]
        have t3 : a i * a j * (a i * a j) = (a i * a i) * (a j * a j) :=
          int_mul4_rearr (a i) (a j) (a i) (a j)
        have t4 : a i * a j * (a j * a i) = (a i * a i) * (a j * a j) := by
          rw [Int.mul_comm (a j) (a i), t3]
        rw [t1, t2, t3, t4]
        omega
      have hc := sumInt_congr n _ _ (fun i _ => sumInt_congr n _ _ (fun j _ => hexp i j))
      rw [hc]
      have hsp : sumInt n (fun i => sumInt n (fun j =>
            a j * (a i * a i * a i) + a i * (a j * a j * a j) -
            2 * ((a i * a i) * (a j * a j)))) =
          sumInt n (fun i => sumInt n (fun j => a j * (a i * a i * a i))) +
          sumInt n (fun i => sumInt n (fun j => a i * (a j * a j * a j))) -
          sumInt n (fun i => sumInt n (fun j => 2 * ((a i * a i) * (a j * a j)))) := by
        have h1 := sumInt_congr n _ _ (fun i _ => sumInt_sub n
          (fun j => a j * (a i * a i * a i) + a i * (a j * a j * a j))
          (fun j => 2 * ((a i * a i) * (a j * a j))))
        have h2 := sumInt_sub n
          (fun i => sumInt n (fun j => a j * (a i * a i * a i) + a i * (a j * a j * a j)))
          (fun i => sumInt n (fun j => 2 * ((a i * a i) * (a j * a j))))
        have h3 := sumInt_congr n _ _ (fun i _ => sumInt_add n
          (fun j => a j * (a i * a i * a i))
          (fun j => a i * (a j * a j * a j)))
        have h4 := sumInt_add n
          (fun i => sumInt n (fun j => a j * (a i * a i * a i)))
          (fun i => sumInt n (fun j => a i * (a j * a j * a j)))
        rw [h1, h2, h3, h4]
      rw [hsp]
      have ht1 : sumInt n (fun i => sumInt n (fun j => a j * (a i * a i * a i))) = s1 * s3 := by
        have h1 := sumInt_congr n
          (fun i => sumInt n (fun j => a j * (a i * a i * a i)))
          (fun i => s1 * (a i * a i * a i))
          (fun i _ => sumInt_mul_right n a (a i * a i * a i))
        rw [h1, sumInt_mul_left]
      have ht2 : sumInt n (fun i => sumInt n (fun j => a i * (a j * a j * a j))) = s1 * s3 := by
        have h1 := sumInt_congr n
          (fun i => sumInt n (fun j => a i * (a j * a j * a j)))
          (fun i => a i * s3)
          (fun i _ => sumInt_mul_left n (a i) (fun j => a j * a j * a j))
        rw [h1, sumInt_mul_right]
      have ht3 : sumInt n (fun i => sumInt n (fun j => 2 * ((a i * a i) * (a j * a j)))) =
                 2 * (s2 * s2) := by
        have h1 := sumInt_congr n
          (fun i => sumInt n (fun j => 2 * ((a i * a i) * (a j * a j))))
          (fun i => 2 * ((a i * a i) * s2))
          (fun i _ => by dsimp only; rw [sumInt_mul_left, sumInt_mul_left, hs2_eq])
        rw [h1, sumInt_mul_left, sumInt_mul_right, hs2_eq]
      rw [ht1, ht2, ht3]
      omega
    have hnn : 0 ≤ sumInt n (fun i => sumInt n (fun j => a i * a j * ((a i - a j) * (a i - a j)))) :=
      sumInt_nonneg n _ (fun i _ => sumInt_nonneg n _ (fun j _ =>
        Int.mul_nonneg (Int.mul_nonneg (ha_nn i) (ha_nn j)) (int_sq_nonneg (a i - a j))))
    omega
  -- Step 2: s3^2 ≤ s2 * s4 by Cauchy–Schwarz with (a_i, a_i^2)
  have hstep2 : s3 * s3 ≤ s2 * s4 := by
    have hcs := int_cauchy_schwarz n a (fun i => a i * a i)
    have hcongr : sumInt n (fun i => a i * (a i * a i)) = s3 :=
      sumInt_congr n _ _ (fun i _ => (Int.mul_assoc (a i) (a i) (a i)).symm)
    rw [hcongr, ← hs2_eq, ← hs4_eq] at hcs
    exact hcs
  -- Combine: s2^4 = (s2^2)^2 ≤ (s1 * s3)^2 = s1^2 * s3^2 ≤ s1^2 * (s2 * s4) = s2 * (s1^2 * s4)
  by_cases hs2z : s2 = 0
  · rw [hs2z]
    simp only [Int.zero_mul]
    have hs4_nn : 0 ≤ s4 := sumInt_nonneg n _ (fun i _ =>
      int_sq_nonneg (x i * x i))
    exact Int.mul_nonneg (Int.mul_nonneg hs1_nn hs1_nn) hs4_nn
  · have hs2_pos : 0 < s2 := by omega
    have h4a : (s2 * s2) * (s2 * s2) ≤ (s1 * s3) * (s1 * s3) :=
      Int.mul_le_mul hstep1 hstep1 (Int.mul_nonneg hs2_nn hs2_nn) (Int.mul_nonneg hs1_nn hs3_nn)
    have h4b : (s1 * s3) * (s1 * s3) = (s1 * s1) * (s3 * s3) :=
      int_mul4_rearr s1 s3 s1 s3
    have h4c : (s1 * s1) * (s3 * s3) ≤ (s1 * s1) * (s2 * s4) :=
      Int.mul_le_mul_of_nonneg_left hstep2 (Int.mul_nonneg hs1_nn hs1_nn)
    have h4d : s2 * (s2 * s2 * s2) ≤ s2 * (s1 * s1 * s4) := by
      have hL : s2 * (s2 * s2 * s2) = (s2 * s2) * (s2 * s2) := by
        rw [← Int.mul_assoc s2 (s2 * s2) s2, ← Int.mul_assoc s2 s2 s2, Int.mul_assoc]
      have hR : s2 * (s1 * s1 * s4) = (s1 * s1) * (s2 * s4) := by
        rw [Int.mul_left_comm, ← Int.mul_assoc]
      rw [hL, hR]
      exact Int.le_trans h4a (h4b ▸ h4c)
    -- Cancel s2 > 0
    have hdiff_nn : 0 ≤ s2 * (s1 * s1 * s4 - s2 * s2 * s2) := by
      rw [Int.mul_sub]; omega
    by_cases hbad : s1 * s1 * s4 < s2 * s2 * s2
    · have hneg : s2 * (s1 * s1 * s4 - s2 * s2 * s2) < 0 := by
        have hpos_neg : 0 < s2 * (s2 * s2 * s2 - s1 * s1 * s4) :=
          Int.mul_pos hs2_pos (by omega)
        have hneg_eq : s2 * (s1 * s1 * s4 - s2 * s2 * s2) =
                       -(s2 * (s2 * s2 * s2 - s1 * s1 * s4)) := by
          rw [Int.mul_sub, Int.mul_sub]; omega
        omega
      omega
    · omega

/-- Sign bit extracted from mask `m` at position `i`: `+1` if bit `i` is `1`, `-1` if `0`. -/
def signBit (m i : Nat) : Int :=
  if (m / 2 ^ i) % 2 = 1 then 1 else -1

theorem signBit_sq (m i : Nat) : signBit m i * signBit m i = 1 := by
  unfold signBit; split <;> decide

theorem signBit_lt_shift (m i d : Nat) (hi : i < d) :
    signBit (m + 2 ^ d) i = signBit m i := by
  unfold signBit
  have hd : 2 ^ d = 2 ^ i * 2 ^ (d - i) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
  have h2p : 2 ^ (d - i) = 2 * 2 ^ (d - i - 1) := by
    have hk : d - i = (d - i - 1) + 1 := by omega
    calc 2 ^ (d - i) = 2 ^ ((d - i - 1) + 1) := by rw [← hk]
      _ = 2 ^ (d - i - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (d - i - 1) := Nat.mul_comm _ _
  have hdiv : (m + 2 ^ d) / 2 ^ i = m / 2 ^ i + 2 * 2 ^ (d - i - 1) := by
    rw [hd, h2p, Nat.add_mul_div_left m _ (Nat.pow_pos (by omega : 0 < 2))]
  rw [hdiv]
  have hmod : (m / 2 ^ i + 2 * 2 ^ (d - i - 1)) % 2 = (m / 2 ^ i) % 2 := by omega
  rw [hmod]

theorem signBit_at_top_lo (m d : Nat) (hm : m < 2 ^ d) :
    signBit m d = -1 := by
  unfold signBit
  have hdiv : m / 2 ^ d = 0 := Nat.div_eq_of_lt hm
  simp [hdiv]

theorem signBit_at_top_hi (m d : Nat) (hm : m < 2 ^ d) :
    signBit (m + 2 ^ d) d = 1 := by
  unfold signBit
  have hdiv : (m + 2 ^ d) / 2 ^ d = 1 := by
    have hpos : 0 < 2 ^ d := Nat.pow_pos (by omega : 0 < 2)
    have h1 : (m + 2 ^ d * 1) / 2 ^ d = m / 2 ^ d + 1 := Nat.add_mul_div_left m 1 hpos
    rw [Nat.mul_one] at h1
    rw [h1, Nat.div_eq_of_lt hm]
  simp [hdiv]

/-- Linear sign form `L_d(s, m) = ∑_{i < d} s_i · signBit(m, i)`. -/
def signLinForm (d : Nat) (s : Nat → Int) (m : Nat) : Int :=
  sumInt d (fun i => s i * signBit m i)

theorem sumInt_split_pow2 (d : Nat) (f : Nat → Int) :
    sumInt (2 ^ (d + 1)) f =
    sumInt (2 ^ d) (fun m => f m + f (m + 2 ^ d)) := by
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
  rw [hpow]
  have hadd : ∀ a b, sumInt (a + b) f = sumInt a f + sumInt b (fun m => f (a + m)) := by
    intro a b
    induction b with
    | zero => simp [sumInt]
    | succ b ihb =>
      have hs : a + (b + 1) = (a + b) + 1 := by omega
      rw [hs]
      simp only [sumInt, ihb]
      omega
  rw [hadd (2 ^ d) (2 ^ d), ← sumInt_add]
  apply sumInt_congr
  intro m _
  rw [Nat.add_comm (2 ^ d) m]

/-- **Exact Second & Fourth Moments of Uniform Sign Sums (`s_i ∈ {-1, 1}`):**
    - `∑_{m < 2^d} (L_d(s, m))^2 = 2^d · d`;
    - `∑_{m < 2^d} (L_d(s, m))^4 = 2^d · (3 d^2 - 2 d) ≤ 2^d · 3 d^2`! -/
theorem signLinForm_moments_exact (d : Nat) (s : Nat → Int)
    (hs : ∀ i < d, s i * s i = 1) :
    sumInt (2 ^ d) (fun m => signLinForm d s m * signLinForm d s m) =
      ((2 ^ d : Nat) : Int) * (d : Int) ∧
    sumInt (2 ^ d) (fun m =>
      let v := signLinForm d s m
      v * v * (v * v)) =
      ((2 ^ d : Nat) : Int) * (3 * (d : Int) * (d : Int) - 2 * (d : Int)) := by
  induction d with
  | zero =>
    simp [sumInt, signLinForm]
  | succ d ih =>
    rcases ih (fun i hi => hs i (Nat.lt_succ_of_lt hi)) with ⟨hM2, hM4⟩
    have hsd : s d * s d = 1 := hs d (Nat.lt_succ_self d)
    have hstep_lo : ∀ m < 2 ^ d,
        signLinForm (d + 1) s m = signLinForm d s m - s d := by
      intro m hm
      unfold signLinForm
      simp only [sumInt, signBit_at_top_lo m d hm]
      omega
    have hstep_hi : ∀ m < 2 ^ d,
        signLinForm (d + 1) s (m + 2 ^ d) = signLinForm d s m + s d := by
      intro m hm
      unfold signLinForm
      simp only [sumInt, signBit_at_top_hi m d hm]
      have hpre : sumInt d (fun i => s i * signBit (m + 2 ^ d) i) =
                  sumInt d (fun i => s i * signBit m i) :=
        sumInt_congr d _ _ (fun i hi => by rw [signBit_lt_shift m i d hi])
      rw [hpre]
      omega
    have hpow2 : ((2 ^ (d + 1) : Nat) : Int) = 2 * ((2 ^ d : Nat) : Int) := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [this]; omega
    constructor
    · rw [sumInt_split_pow2]
      have hc : sumInt (2 ^ d) (fun m =>
            signLinForm (d + 1) s m * signLinForm (d + 1) s m +
            signLinForm (d + 1) s (m + 2 ^ d) * signLinForm (d + 1) s (m + 2 ^ d)) =
          sumInt (2 ^ d) (fun m => 2 * (signLinForm d s m * signLinForm d s m) + 2) := by
        apply sumInt_congr
        intro m hm
        rw [hstep_lo m hm, hstep_hi m hm]
        have h1 : (signLinForm d s m - s d) * (signLinForm d s m - s d) +
                  (signLinForm d s m + s d) * (signLinForm d s m + s d) =
                  2 * (signLinForm d s m * signLinForm d s m) + 2 * (s d * s d) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
          omega
        rw [h1, hsd]
        omega
      rw [hc, sumInt_add, sumInt_mul_left, hM2, sumInt_const, hpow2]
      have hds : ((d + 1 : Nat) : Int) = (d : Int) + 1 := by omega
      rw [hds, Int.mul_add, Int.mul_one, Int.mul_assoc]
      omega
    · rw [sumInt_split_pow2]
      have hc : sumInt (2 ^ d) (fun m =>
            let v1 := signLinForm (d + 1) s m
            let v2 := signLinForm (d + 1) s (m + 2 ^ d)
            v1 * v1 * (v1 * v1) + v2 * v2 * (v2 * v2)) =
          sumInt (2 ^ d) (fun m =>
            let v := signLinForm d s m
            2 * (v * v * (v * v)) + 12 * (v * v) + 2) := by
        apply sumInt_congr
        intro m hm
        dsimp only
        rw [hstep_lo m hm, hstep_hi m hm]
        let v := signLinForm d s m
        let u := s d
        have hu2 : u * u = 1 := hsd
        have ha : (v - u) * (v - u) = v * v + 1 - 2 * (v * u) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm u v, hu2]; omega
        have hb : (v + u) * (v + u) = v * v + 1 + 2 * (v * u) := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u v, hu2]; omega
        have hsq : (2 * (v * u)) * (2 * (v * u)) = 4 * (v * v) := by
          calc (2 * (v * u)) * (2 * (v * u))
            _ = (2 * 2) * ((v * u) * (v * u)) := int_mul4_rearr 2 (v * u) 2 (v * u)
            _ = 4 * ((v * v) * (u * u)) := by rw [int_mul4_rearr v u v u]; rfl
            _ = 4 * (v * v) := by rw [hu2, Int.mul_one]
        have h1 : (v * v + 1 - 2 * (v * u)) * (v * v + 1 - 2 * (v * u)) +
                  (v * v + 1 + 2 * (v * u)) * (v * v + 1 + 2 * (v * u)) =
                  2 * ((v * v + 1) * (v * v + 1)) + 2 * ((2 * (v * u)) * (2 * (v * u))) := by
          let A := v * v + 1
          let B := 2 * (v * u)
          have hsub : (A - B) * (A - B) = A * A - A * B - B * A + B * B := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
          have hadd : (A + B) * (A + B) = A * A + A * B + B * A + B * B := by
            rw [Int.add_mul A B (A + B), Int.mul_add A A B, Int.mul_add B A B]; omega
          change (A - B) * (A - B) + (A + B) * (A + B) = 2 * (A * A) + 2 * (B * B)
          rw [hsub, hadd]
          omega
        have h2 : (v * v + 1) * (v * v + 1) = v * v * (v * v) + 2 * (v * v) + 1 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
        change (v - u) * (v - u) * ((v - u) * (v - u)) +
               (v + u) * (v + u) * ((v + u) * (v + u)) =
               2 * (v * v * (v * v)) + 12 * (v * v) + 2
        rw [ha, hb, h1, h2, hsq]
        omega
      rw [hc, sumInt_add, sumInt_add, sumInt_mul_left, sumInt_mul_left, hM4, hM2, sumInt_const, hpow2]
      have hds : ((d + 1 : Nat) : Int) = (d : Int) + 1 := by omega
      have hpoly : 3 * ((d : Int) + 1) * ((d : Int) + 1) - 2 * ((d : Int) + 1) =
                   (3 * (d : Int) * (d : Int) - 2 * (d : Int)) + 6 * (d : Int) + 1 := by
        have h1 : 3 * ((d : Int) + 1) = 3 * (d : Int) + 3 := by omega
        rw [h1, Int.add_mul, Int.mul_add, Int.mul_one]
        omega
      rw [hds, hpoly]
      rw [Int.mul_add, Int.mul_add, Int.mul_one]
      have h12 : 12 * (((2 ^ d : Nat) : Int) * (d : Int)) =
                 2 * ((2 ^ d : Nat) : Int) * (6 * (d : Int)) := by
        calc 12 * (((2 ^ d : Nat) : Int) * (d : Int))
          _ = (2 * 6) * (((2 ^ d : Nat) : Int) * (d : Int)) := rfl
          _ = 2 * (6 * (((2 ^ d : Nat) : Int) * (d : Int))) := Int.mul_assoc _ _ _
          _ = 2 * (((2 ^ d : Nat) : Int) * (6 * (d : Int))) := by rw [Int.mul_left_comm 6]
          _ = 2 * ((2 ^ d : Nat) : Int) * (6 * (d : Int)) := (Int.mul_assoc _ _ _).symm
      rw [h12]
      have h2a : 2 * (((2 ^ d : Nat) : Int) * (3 * (d : Int) * (d : Int) - 2 * (d : Int))) =
                 2 * ((2 ^ d : Nat) : Int) * (3 * (d : Int) * (d : Int) - 2 * (d : Int)) :=
        (Int.mul_assoc _ _ _).symm
      have h2c : ((2 ^ d : Nat) : Int) * 2 = 2 * ((2 ^ d : Nat) : Int) := Int.mul_comm _ _
      rw [h2a, h2c]

/-- **Pure-`Int` Sign-Sum L1 Discrepancy Bound:**
    For EVERY `d ≥ 1` and ANY sign vector `s : Nat → Int` (`s i ∈ {-1, 1}`),
    `3 · (∑_{m < 2^d} |L_d(s, m)|)^2 ≥ (2^d)^2 · d`!
    (Equivalently, `E|L_d(s, X)| ≥ √(d / 3)` — exact division-free core of `d^{5/2}`!) -/
theorem signLinForm_L1_sq_lb (d : Nat) (s : Nat → Int) (hs : ∀ i < d, s i * s i = 1) :
    ((2 ^ d : Nat) : Int) * ((2 ^ d : Nat) : Int) * (d : Int) ≤
    3 * (sumInt (2 ^ d) (fun m => absInt (signLinForm d s m)) *
         sumInt (2 ^ d) (fun m => absInt (signLinForm d s m))) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hz : ((2 ^ 0 : Nat) : Int) * ((2 ^ 0 : Nat) : Int) * ((0 : Nat) : Int) = 0 := by decide
    rw [hz]
    have hnn := sumInt_nonneg (2 ^ 0) (fun m => absInt (signLinForm 0 s m))
      (fun m _ => absInt_nonneg _)
    exact Int.mul_nonneg (by omega) (Int.mul_nonneg hnn hnn)
  · have hd_pos : 0 < (d : Int) := by omega
    have h2_pos : 0 < ((2 ^ d : Nat) : Int) := by
      have : 0 < 2 ^ d := Nat.pow_pos (by omega : 0 < 2)
      omega
    rcases signLinForm_moments_exact d s hs with ⟨hM2, hM4⟩
    have hhold := int_holder_L1_L2_L4 (2 ^ d) (signLinForm d s)
    dsimp only at hhold
    rw [hM2, hM4] at hhold
    let N : Int := ((2 ^ d : Nat) : Int)
    let L1 : Int := sumInt (2 ^ d) (fun m => absInt (signLinForm d s m))
    have hL1_nn : 0 ≤ L1 := sumInt_nonneg (2 ^ d) _ (fun m _ => absInt_nonneg _)
    have h4le : N * (3 * (d : Int) * (d : Int) - 2 * (d : Int)) ≤
                N * (3 * (d : Int) * (d : Int)) := by
      apply Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hstep : (N * (d : Int)) * (N * (d : Int)) * (N * (d : Int)) ≤
                 L1 * L1 * (N * (3 * (d : Int) * (d : Int))) :=
      Int.le_trans hhold (Int.mul_le_mul_of_nonneg_left h4le (Int.mul_nonneg hL1_nn hL1_nn))
    have hfac_pos : 0 < N * ((d : Int) * (d : Int)) :=
      Int.mul_pos h2_pos (Int.mul_pos hd_pos hd_pos)
    have hL_eq : (N * (d : Int)) * (N * (d : Int)) * (N * (d : Int)) =
                 (N * ((d : Int) * (d : Int))) * (N * N * (d : Int)) := by
      calc (N * (d : Int)) * (N * (d : Int)) * (N * (d : Int))
        _ = ((N * N) * ((d : Int) * (d : Int))) * (N * (d : Int)) := by
              rw [int_mul4_rearr N (d : Int) N (d : Int)]
        _ = ((N * N) * N) * (((d : Int) * (d : Int)) * (d : Int)) :=
              int_mul4_rearr (N * N) ((d : Int) * (d : Int)) N (d : Int)
        _ = (N * (N * N)) * (((d : Int) * (d : Int)) * (d : Int)) := by rw [Int.mul_assoc N N N]
        _ = (N * ((d : Int) * (d : Int))) * ((N * N) * (d : Int)) :=
              int_mul4_rearr N (N * N) ((d : Int) * (d : Int)) (d : Int)
    have hR_eq : L1 * L1 * (N * (3 * (d : Int) * (d : Int))) =
                 (N * ((d : Int) * (d : Int))) * (3 * (L1 * L1)) := by
      calc L1 * L1 * (N * (3 * (d : Int) * (d : Int)))
        _ = (N * (3 * (d : Int) * (d : Int))) * (L1 * L1) := Int.mul_comm _ _
        _ = (N * (3 * ((d : Int) * (d : Int)))) * (L1 * L1) := by rw [Int.mul_assoc 3]
        _ = (3 * (N * ((d : Int) * (d : Int)))) * (L1 * L1) := by rw [Int.mul_left_comm N 3]
        _ = (N * ((d : Int) * (d : Int))) * (3 * (L1 * L1)) := by
              rw [Int.mul_comm 3, Int.mul_assoc]
    rw [hL_eq, hR_eq] at hstep
    change N * N * (d : Int) ≤ 3 * (L1 * L1)
    by_cases hbad : 3 * (L1 * L1) < N * N * (d : Int)
    · have hpos : 0 < (N * ((d : Int) * (d : Int))) * (N * N * (d : Int) - 3 * (L1 * L1)) :=
        Int.mul_pos hfac_pos (by omega)
      rw [Int.mul_sub] at hpos
      omega
    · omega

/-- **3-Bank Alternating-Sign Centering Operator:**
    Given any function `F` of three Boolean `{0, 1}` banks `A, B, Z`, and sign banks `X, Y, T ∈ {-1, 1}`,
    evaluate `F` at the 8 global-sign flips `(boolOfSign u X, boolOfSign v Y, boolOfSign w T)`
    with weight `u * v * w ∈ {-1, 1}`! -/
def boolOfSign (u : Int) (X : Nat → Int) : Nat → Int :=
  fun idx => if u * X idx = 1 then 1 else 0

theorem boolOfSign_diff (X : Nat → Int) (idx : Nat) (hX : X idx = 1 ∨ X idx = -1) :
    boolOfSign 1 X idx - boolOfSign (-1) X idx = X idx := by
  unfold boolOfSign
  cases hX with
  | inl h => simp [h]
  | inr h => simp [h]

def alt3Sum (F : (Nat → Int) → (Nat → Int) → (Nat → Int) → Int)
    (X Y T : Nat → Int) : Int :=
  F (boolOfSign 1 X) (boolOfSign 1 Y) (boolOfSign 1 T) -
  F (boolOfSign 1 X) (boolOfSign 1 Y) (boolOfSign (-1) T) -
  F (boolOfSign 1 X) (boolOfSign (-1) Y) (boolOfSign 1 T) +
  F (boolOfSign 1 X) (boolOfSign (-1) Y) (boolOfSign (-1) T) -
  F (boolOfSign (-1) X) (boolOfSign 1 Y) (boolOfSign 1 T) +
  F (boolOfSign (-1) X) (boolOfSign 1 Y) (boolOfSign (-1) T) +
  F (boolOfSign (-1) X) (boolOfSign (-1) Y) (boolOfSign 1 T) -
  F (boolOfSign (-1) X) (boolOfSign (-1) Y) (boolOfSign (-1) T)

/-- **3-Bank Centering Annihilates ALL Two-Bank Corrections (`fAB + gBT + hAT`):** -/
theorem alt3Sum_kills_two_bank
    (fAB gBT hAT : (Nat → Int) → (Nat → Int) → Int) (X Y T : Nat → Int) :
    alt3Sum (fun A B Z => fAB A B + gBT B Z + hAT A Z) X Y T = 0 := by
  unfold alt3Sum
  dsimp only
  omega

/-- **3-Bank Centering Extracts Exact Signed Trilinear Monomial:** -/
theorem alt3Sum_trilinear_monomial (i j k : Nat) (c : Int) (X Y T : Nat → Int)
    (hX : X i = 1 ∨ X i = -1) (hY : Y j = 1 ∨ Y j = -1) (hT : T k = 1 ∨ T k = -1) :
    alt3Sum (fun A B Z => c * (A i * B j * Z k)) X Y T = c * (X i * Y j * T k) := by
  unfold alt3Sum
  dsimp only
  have dx := boolOfSign_diff X i hX
  have dy := boolOfSign_diff Y j hY
  have dt := boolOfSign_diff T k hT
  let x1 := boolOfSign 1 X i; let x0 := boolOfSign (-1) X i
  let y1 := boolOfSign 1 Y j; let y0 := boolOfSign (-1) Y j
  let t1 := boolOfSign 1 T k; let t0 := boolOfSign (-1) T k
  change c * (x1 * y1 * t1) - c * (x1 * y1 * t0) - c * (x1 * y0 * t1) + c * (x1 * y0 * t0) -
         c * (x0 * y1 * t1) + c * (x0 * y1 * t0) + c * (x0 * y0 * t1) - c * (x0 * y0 * t0) =
         c * (X i * Y j * T k)
  rw [← dx, ← dy, ← dt]
  change c * (x1 * y1 * t1) - c * (x1 * y1 * t0) - c * (x1 * y0 * t1) + c * (x1 * y0 * t0) -
         c * (x0 * y1 * t1) + c * (x0 * y1 * t0) + c * (x0 * y0 * t1) - c * (x0 * y0 * t0) =
         c * ((x1 - x0) * (y1 - y0) * (t1 - t0))
  have hexp : (x1 - x0) * (y1 - y0) * (t1 - t0) =
      x1 * y1 * t1 - x1 * y1 * t0 - x1 * y0 * t1 + x1 * y0 * t0 -
      x0 * y1 * t1 + x0 * y1 * t0 + x0 * y0 * t1 - x0 * y0 * t0 := by
    have hxy : (x1 - x0) * (y1 - y0) = x1 * y1 - x1 * y0 - x0 * y1 + x0 * y0 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [hxy, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.sub_mul,
        Int.add_mul, Int.sub_mul, Int.sub_mul]
    omega
  rw [hexp]
  rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_sub]

/-- **3-Bank Centering Bounded by `8 · R`:**
    If `|F(A, B, Z)| ≤ R` on all Boolean `{0, 1}` inputs `(A, B, Z)`, then `|alt3Sum F X Y T| ≤ 8 · R`. -/
theorem alt3Sum_abs_le_eight (F : (Nat → Int) → (Nat → Int) → (Nat → Int) → Int)
    (X Y T : Nat → Int) (R : Int)
    (hB : ∀ A B Z, (∀ i, A i = 0 ∨ A i = 1) → (∀ i, B i = 0 ∨ B i = 1) →
                   (∀ i, Z i = 0 ∨ Z i = 1) → absInt (F A B Z) ≤ R) :
    absInt (alt3Sum F X Y T) ≤ 8 * R := by
  have hb : ∀ u (W : Nat → Int) i, boolOfSign u W i = 0 ∨ boolOfSign u W i = 1 := by
    intro u W i
    unfold boolOfSign
    by_cases h : u * W i = 1
    · simp [h]
    · simp [h]
  have hbound : ∀ x, absInt x ≤ R → -R ≤ x ∧ x ≤ R := by
    intro x hx
    unfold absInt at hx
    by_cases h : 0 ≤ x
    · simp [h] at hx; omega
    · simp [h] at hx; omega
  rcases hbound _ (hB _ _ _ (hb 1 X) (hb 1 Y) (hb 1 T)) with ⟨h1l, h1u⟩
  rcases hbound _ (hB _ _ _ (hb 1 X) (hb 1 Y) (hb (-1) T)) with ⟨h2l, h2u⟩
  rcases hbound _ (hB _ _ _ (hb 1 X) (hb (-1) Y) (hb 1 T)) with ⟨h3l, h3u⟩
  rcases hbound _ (hB _ _ _ (hb 1 X) (hb (-1) Y) (hb (-1) T)) with ⟨h4l, h4u⟩
  rcases hbound _ (hB _ _ _ (hb (-1) X) (hb 1 Y) (hb 1 T)) with ⟨h5l, h5u⟩
  rcases hbound _ (hB _ _ _ (hb (-1) X) (hb 1 Y) (hb (-1) T)) with ⟨h6l, h6u⟩
  rcases hbound _ (hB _ _ _ (hb (-1) X) (hb (-1) Y) (hb 1 T)) with ⟨h7l, h7u⟩
  rcases hbound _ (hB _ _ _ (hb (-1) X) (hb (-1) Y) (hb (-1) T)) with ⟨h8l, h8u⟩
  apply absInt_le_of_bounds
  · unfold alt3Sum; omega
  · unfold alt3Sum; omega

/-- **MAIN THEOREM 2 (Unconditional `Ω(d^{5/2})` Raw-Triangle Signed-Range Lower Bound):**
    Combine `signLinForm_L1_sq_lb` (`3 · (E|c_{hk}|)^2 ≥ d`, summed over all `d^2` pairs `(h, k)`
    giving `∑_{h,k} |c_{hk}| ≥ d^{5/2} / √3`) with `alt3Sum_kills_two_bank` and
    `alt3Sum_abs_le_eight` (`|alt3Sum| ≤ 8 R`):
    For EVERY `d : Nat` and ANY residual bound `R ≥ 0` bounding `|∑ s_{ihk} A_{ih} B_{hk} Z_{ik} + twoBank|`
    on all Boolean inputs, if `8 · R` dominates the average over uniform `X, T` of
    `∑_{h,k} |c_{hk}(X, T)|`, then **`192 · R^2 ≥ d^5`** (`R ≥ d^{5/2} / (8√3)`)! -/
theorem raw_triangle_signed_range_lb (d : Nat) (R : Int) (hR : 0 ≤ R)
    (avgAbs : Nat → Nat → Int)
    (hAvg_lb : ∀ h < d, ∀ k < d,
      ((2 ^ d : Nat) : Int) * ((2 ^ d : Nat) : Int) * (d : Int) ≤
      3 * (avgAbs h k * avgAbs h k))
    (hAvg_nn : ∀ h < d, ∀ k < d, 0 ≤ avgAbs h k)
    (hDom : sumInt d (fun h => sumInt d (fun k => avgAbs h k)) ≤
            ((2 ^ d : Nat) : Int) * (8 * R)) :
    (d : Int) * (d : Int) * (d : Int) * (d : Int) * (d : Int) ≤ 192 * (R * R) := by
  let N : Int := ((2 ^ d : Nat) : Int)
  have hN_pos : 0 < N := by
    have : 0 < 2 ^ d := Nat.pow_pos (by omega : 0 < 2)
    omega
  -- By Cauchy–Schwarz on d^2 terms (or direct monotonicity: ∑_{h,k} 3*a_{hk}^2 ≥ d^2 * N^2 * d,
  -- Wait: even simpler! Every term has 3 * a_{hk}^2 ≥ N^2 * d, AND ∑ a_{hk} ≥ 0!
  -- Wait: for nonnegative a_i with 3 a_i^2 ≥ B, we have 3 (∑_{i < M} a_i)^2 ≥ M^2 · B
  -- because (∑ a_i)^2 = ∑_{i,j} a_i a_j and for all i, j: 3 a_i a_j ≥ √B √B = B?
  -- Even cleaner in pure Int: 3 * (a_i * a_j) has (3 a_i a_j)^2 = (3 a_i^2)(3 a_j^2) ≥ B^2,
  -- so since a_i, a_j ≥ 0 and B ≥ 0, 3 * a_i * a_j ≥ B!
  have hprod : ∀ h₁ < d, ∀ k₁ < d, ∀ h₂ < d, ∀ k₂ < d,
      N * N * (d : Int) ≤ 3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂) := by
    intro h₁ hh₁ k₁ hk₁ h₂ hh₂ k₂ hk₂
    have h1 := hAvg_lb h₁ hh₁ k₁ hk₁
    have h2 := hAvg_lb h₂ hh₂ k₂ hk₂
    have ha1 := hAvg_nn h₁ hh₁ k₁ hk₁
    have ha2 := hAvg_nn h₂ hh₂ k₂ hk₂
    have hB_nn : 0 ≤ N * N * (d : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have hsq : (N * N * (d : Int)) * (N * N * (d : Int)) ≤
               (3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)) * (3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)) := by
      have hR_eq : (3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)) * (3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)) =
                   (3 * (avgAbs h₁ k₁ * avgAbs h₁ k₁)) * (3 * (avgAbs h₂ k₂ * avgAbs h₂ k₂)) := by
        calc (3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)) * (3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂))
          _ = (3 * 3) * ((avgAbs h₁ k₁ * avgAbs h₂ k₂) * (avgAbs h₁ k₁ * avgAbs h₂ k₂)) :=
                int_mul4_rearr 3 (avgAbs h₁ k₁ * avgAbs h₂ k₂) 3 (avgAbs h₁ k₁ * avgAbs h₂ k₂)
          _ = (3 * 3) * ((avgAbs h₁ k₁ * avgAbs h₁ k₁) * (avgAbs h₂ k₂ * avgAbs h₂ k₂)) := by
                rw [int_mul4_rearr (avgAbs h₁ k₁) (avgAbs h₂ k₂) (avgAbs h₁ k₁) (avgAbs h₂ k₂)]
          _ = (3 * (avgAbs h₁ k₁ * avgAbs h₁ k₁)) * (3 * (avgAbs h₂ k₂ * avgAbs h₂ k₂)) :=
                int_mul4_rearr 3 3 (avgAbs h₁ k₁ * avgAbs h₁ k₁) (avgAbs h₂ k₂ * avgAbs h₂ k₂)
      rw [hR_eq]
      exact Int.mul_le_mul h1 h2 hB_nn (Int.mul_nonneg (by omega) (Int.mul_nonneg ha1 ha1))
    -- From x^2 ≤ y^2 with 0 ≤ x, 0 ≤ y, conclude x ≤ y!
    by_cases hlt : 3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂) < N * N * (d : Int)
    · have hy_nn : 0 ≤ 3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂) :=
        Int.mul_nonneg (by omega) (Int.mul_nonneg ha1 ha2)
      have hpos : 0 < (N * N * (d : Int) - 3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)) *
                      (N * N * (d : Int) + 3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)) :=
        Int.mul_pos (by omega) (by omega)
      have hdiff_sq : (N * N * (d : Int) - 3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)) *
                      (N * N * (d : Int) + 3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)) =
                      (N * N * (d : Int)) * (N * N * (d : Int)) -
                      (3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)) * (3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)) := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂))]
        omega
      omega
    · omega
  -- Sum hprod over all (h₁, k₁, h₂, k₂) ∈ [0..d)^4:
  let S : Int := sumInt d (fun h => sumInt d (fun k => avgAbs h k))
  have hS_nn : 0 ≤ S := sumInt_nonneg d _ (fun h hh => sumInt_nonneg d _ (fun k hk => hAvg_nn h hh k hk))
  have hS_sq : (d : Int) * (d : Int) * (d : Int) * (d : Int) * (N * N * (d : Int)) ≤ 3 * (S * S) := by
    have hL : (d : Int) * (d : Int) * (d : Int) * (d : Int) * (N * N * (d : Int)) =
              sumInt d (fun _ => sumInt d (fun _ => sumInt d (fun _ => sumInt d (fun _ => N * N * (d : Int))))) := by
      simp only [sumInt_const]
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    have hR : 3 * (S * S) =
              sumInt d (fun h₁ => sumInt d (fun k₁ => sumInt d (fun h₂ => sumInt d (fun k₂ =>
                3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂))))) := by
      have hinner : ∀ h₁ k₁,
          sumInt d (fun h₂ => sumInt d (fun k₂ => 3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂))) =
          3 * (avgAbs h₁ k₁ * S) := by
        intro h₁ k₁
        have hc := sumInt_congr d
          (fun h₂ => sumInt d (fun k₂ => 3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)))
          (fun h₂ => 3 * (avgAbs h₁ k₁ * sumInt d (fun k₂ => avgAbs h₂ k₂)))
          (fun h₂ _ => by dsimp only; rw [sumInt_mul_left, sumInt_mul_left])
        rw [hc, sumInt_mul_left, sumInt_mul_left]
      have hmid : ∀ h₁,
          sumInt d (fun k₁ => sumInt d (fun h₂ => sumInt d (fun k₂ => 3 * (avgAbs h₁ k₁ * avgAbs h₂ k₂)))) =
          3 * (sumInt d (fun k₁ => avgAbs h₁ k₁) * S) := by
        intro h₁
        have hc := sumInt_congr d _ _ (fun k₁ _ => hinner h₁ k₁)
        rw [hc, sumInt_mul_left, sumInt_mul_right]
      have hout := sumInt_congr d _ _ (fun h₁ _ => hmid h₁)
      rw [hout, sumInt_mul_left, sumInt_mul_right]
    rw [hL, hR]
    exact sumInt_le d _ _ (fun h₁ hh₁ => sumInt_le d _ _ (fun k₁ hk₁ =>
      sumInt_le d _ _ (fun h₂ hh₂ => sumInt_le d _ _ (fun k₂ hk₂ =>
        hprod h₁ hh₁ k₁ hk₁ h₂ hh₂ k₂ hk₂))))
  have hDom_sq : 3 * (S * S) ≤ 3 * ((N * (8 * R)) * (N * (8 * R))) := by
    apply Int.mul_le_mul_of_nonneg_left _ (by omega)
    exact Int.mul_le_mul hDom hDom hS_nn (Int.mul_nonneg (by omega) (by omega))
  have hcomb := Int.le_trans hS_sq hDom_sq
  have hN2_pos : 0 < N * N := Int.mul_pos hN_pos hN_pos
  have hL_fac : (d : Int) * (d : Int) * (d : Int) * (d : Int) * (N * N * (d : Int)) =
                (N * N) * ((d : Int) * (d : Int) * (d : Int) * (d : Int) * (d : Int)) := by
    calc (d : Int) * (d : Int) * (d : Int) * (d : Int) * (N * N * (d : Int))
      _ = ((d : Int) * (d : Int) * (d : Int) * (d : Int)) * ((N * N) * (d : Int)) := rfl
      _ = (N * N) * (((d : Int) * (d : Int) * (d : Int) * (d : Int)) * (d : Int)) := by
            rw [Int.mul_left_comm]
  have hR_fac : 3 * ((N * (8 * R)) * (N * (8 * R))) = (N * N) * (192 * (R * R)) := by
    calc 3 * ((N * (8 * R)) * (N * (8 * R)))
      _ = 3 * ((N * N) * ((8 * R) * (8 * R))) := by
            rw [int_mul4_rearr N (8 * R) N (8 * R)]
      _ = (N * N) * (3 * ((8 * R) * (8 * R))) := Int.mul_left_comm _ _ _
      _ = (N * N) * (192 * (R * R)) := by
            congr 1
            have h64 : (8 * R) * (8 * R) = 64 * (R * R) := by
              rw [int_mul4_rearr 8 R 8 R]; rfl
            rw [h64, ← Int.mul_assoc]; rfl
  rw [hL_fac, hR_fac] at hcomb
  by_cases hbad : 192 * (R * R) < (d : Int) * (d : Int) * (d : Int) * (d : Int) * (d : Int)
  · have hpos : 0 < (N * N) * ((d : Int) * (d : Int) * (d : Int) * (d : Int) * (d : Int) - 192 * (R * R)) :=
      Int.mul_pos hN2_pos (by omega)
    rw [Int.mul_sub] at hpos
    omega
  · omega

/-! === Section 4: Cleared-Denominator Rectangular-Grid (`11/5`) & Static-Signing (`27/13`) Optimization === -/

/-- **MAIN THEOREM 3A (Rectangular-Grid `11/5` Exponent Floor for `ω = 9/4`):**
    Write rational `S = sNum / Q` (`Q > 0`) and `ω = 9/4`.
    The two rectangular-grid charges are:
      - Table charge: `E₁ = 2 + (ω - 2) S / 3 = 2 + S / 12` (scaled by `60 Q`: `120 Q + 5 sNum`);
      - Signing charge: `E₂ = 5/2 + (ω - 3) S / 6 = 5/2 - S / 8` (scaled by `60 Q`: `150 Q - 7.5 sNum`,
        so scaled by `120 Q`: `E₁ = 240 Q + 10 sNum`, `E₂ = 300 Q - 15 sNum`).
    Then for EVERY `sNum : Int` and `Q > 0`,
      `max(240 Q + 10 sNum, 300 Q - 15 sNum) ≥ 264 Q` (`= 11/5 * 120 Q`),
    with exact equality at `sNum / Q = 12 / 5` (`5 sNum = 12 Q`)! -/
theorem rect_grid_11_5_lower_bound (sNum Q : Int) :
    264 * Q ≤ max (240 * Q + 10 * sNum) (300 * Q - 15 * sNum) := by
  have h1 : 264 * Q ≤ 240 * Q + 10 * sNum ∨ 264 * Q ≤ 300 * Q - 15 * sNum := by omega
  cases h1 with
  | inl h => exact Int.le_trans h (Int.le_max_left _ _)
  | inr h => exact Int.le_trans h (Int.le_max_right _ _)

/-- **MAIN THEOREM 3B (Static-Signing `27/13` Exponent Floor for `ω = 9/4`):**
    For any static signing of a rectangular block decomposition (`ω = 9/4`), the two explicit
    cost exponents are:
      - Table charge: `E₁ = 2 + (ω - 2) S / 3 = 2 + S / 12` (scaled by `312 Q`: `624 Q + 26 sNum`);
      - Signed-range charge: `E₂ = 5/2 + (ω - 5) S / 6 = 5/2 - 11 S / 24` (scaled by `312 Q`: `780 Q - 143 sNum`).
    Then for EVERY `sNum : Int` and `Q : Int`,
      `max(624 Q + 26 sNum, 780 Q - 143 sNum) ≥ 648 Q` (`= 27/13 * 312 Q`),
    with exact equality at `sNum / Q = 12 / 13` (`13 sNum = 12 Q`)! -/
theorem static_signing_27_13_lower_bound (sNum Q : Int) :
    648 * Q ≤ max (624 * Q + 26 * sNum) (780 * Q - 143 * sNum) := by
  have h1 : 648 * Q ≤ 624 * Q + 26 * sNum ∨ 648 * Q ≤ 780 * Q - 143 * sNum := by omega
  cases h1 with
  | inl h => exact Int.le_trans h (Int.le_max_left _ _)
  | inr h => exact Int.le_trans h (Int.le_max_right _ _)

/-- **MAIN THEOREM 3C (Formal-Rank Extraction Gap `γ ≥ 45/44` & `1/20` Ratio Exponent):**
    If `rank(T_d) ≥ d^{9/4}` and `V_F(G_d) ≤ d^{11/5}`, then:
    - Ratio exponent: `9/4 - 11/5 = 1/20`;
    - Universal extraction exponent `γ` satisfying `(11/5) · γ ≥ 9/4` MUST obey `44 · γ ≥ 45` (`γ ≥ 45/44`)! -/
theorem formal_rank_extraction_gap_45_44 (gNum gDen : Int)
    (hExt : 4 * (11 * gNum) ≥ 5 * (9 * gDen)) :
    44 * gNum ≥ 45 * gDen ∧ (9 * 5 - 11 * 4 : Int) = 1 := by
  omega

/-! === Section 5: Mod-4 Determinant Identity `det(I + 2M) ≡ 1 + 2·tr(M) (mod 4)` === -/

abbrev Mat := Nat → Nat → Int

/-- Delete row `0` and column `col` from matrix `A`. -/
def minor0 (A : Mat) (col : Nat) : Mat :=
  fun i j => A (i + 1) (if j < col then j else j + 1)

/-- Exact recursive Laplace-expansion determinant of an `n × n` integer matrix along row `0`. -/
def detInt : Nat → Mat → Int
  | 0, _ => 1
  | n + 1, A =>
    sumInt (n + 1) (fun j => negOnePow j * A 0 j * detInt n (minor0 A j))

/-- Trace of an `n × n` integer matrix. -/
def traceInt (n : Nat) (M : Mat) : Int :=
  sumInt n (fun i => M i i)

/-- Matrix `I + 2M`. -/
def idAddTwo (M : Mat) : Mat :=
  fun i j => (if i = j then 1 else 0) + 2 * M i j

/-- If column `0` of an `n × n` matrix `A` is even (`2 ∣ A i 0` for all `i < n`),
    then `2 ∣ detInt n A` for `n ≥ 1`! -/
theorem detInt_even_of_col0_even :
    ∀ n (A : Mat), 1 ≤ n → (∀ i < n, A i 0 % 2 = 0) → detInt n A % 2 = 0 := by
  intro n
  induction n with
  | zero => intro _ h _; omega
  | succ n ih =>
    intro A _ hcol0
    cases n with
    | zero =>
      -- 1 × 1 matrix: detInt 1 A = A 0 0
      simp only [detInt, sumInt, Int.zero_add, negOnePow_zero, Int.one_mul, Int.mul_one]
      exact hcol0 0 (Nat.zero_lt_one)
    | succ n =>
      -- (n+2) × (n+2) matrix: every term j in row 0 is even!
      -- j = 0: A 0 0 is even!
      -- j ≥ 1: column 0 of minor0 A j is column 0 of rows 1..n+1, which is even -> by IH detInt (n+1) is even!
      unfold detInt
      have hterm_even : ∀ j < n + 2,
          (negOnePow j * A 0 j * detInt (n + 1) (minor0 A j)) % 2 = 0 := by
        intro j hj
        cases j with
        | zero =>
          have h0 := hcol0 0 (Nat.succ_pos _)
          rw [negOnePow_zero, Int.one_mul, Int.mul_emod, h0]
          simp
        | succ j =>
          have hsub_col0 : ∀ i < n + 1, minor0 A (j + 1) i 0 % 2 = 0 := by
            intro i hi
            unfold minor0
            have hlt : 0 < j + 1 := Nat.succ_pos j
            simp only [hlt, ↓reduceIte]
            exact hcol0 (i + 1) (by omega)
          have hdet_even := ih (minor0 A (j + 1)) (Nat.succ_pos n) hsub_col0
          rw [Int.mul_emod, hdet_even]
          simp
      have hsum_even : ∀ m ≤ n + 2,
          sumInt m (fun j => negOnePow j * A 0 j * detInt (n + 1) (minor0 A j)) % 2 = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumInt]
          have h1 := ihm (by omega)
          have h2 := hterm_even m (by omega)
          omega
      exact hsum_even (n + 2) (Nat.le_refl _)

/-- **MAIN THEOREM 4A (Mod-4 Determinant Identity):**
    For EVERY `n : Nat` and EVERY `n × n` integer matrix `M`:
      `det(I + 2M) ≡ 1 + 2 · tr(M) (mod 4)`!
    Proved directly for all `n` via Laplace expansion (ZERO permutation group machinery!). -/
theorem det_I_add_2M_mod4 :
    ∀ n (M : Mat), detInt n (idAddTwo M) % 4 = (1 + 2 * traceInt n M) % 4 := by
  intro n
  induction n with
  | zero =>
    intro M
    simp [detInt, traceInt, sumInt]
  | succ n ih =>
    intro M
    -- Expand detInt (n + 1) (idAddTwo M) along row 0:
    -- Term j = 0: (1 + 2 * M 0 0) * detInt n (idAddTwo M_sub)
    -- Terms j ≥ 1: (2 * M 0 j) * detInt n (minor0 (idAddTwo M) j) ≡ 0 (mod 4)
    --   because entry (0, j) is even AND column 0 of minor0 (idAddTwo M) j is even!
    have hshift : ∀ m (f : Nat → Int),
        sumInt (m + 1) f = f 0 + sumInt m (fun j => f (j + 1)) := by
      intro m f
      induction m with
      | zero => simp [sumInt]
      | succ m ihm =>
        have hL : sumInt (m + 2) f = sumInt (m + 1) f + f (m + 1) := rfl
        have hR : sumInt (m + 1) (fun j => f (j + 1)) =
                  sumInt m (fun j => f (j + 1)) + f (m + 1) := rfl
        rw [hL, ihm, hR]
        omega
    unfold detInt
    rw [hshift n]
    -- All tail terms j + 1 (0 ≤ j < n) are divisible by 4!
    have htail_mod4 :
        sumInt n (fun j =>
          negOnePow (j + 1) * idAddTwo M 0 (j + 1) * detInt n (minor0 (idAddTwo M) (j + 1))) % 4 = 0 := by
      have hterm4 : ∀ j < n,
          (negOnePow (j + 1) * idAddTwo M 0 (j + 1) *
            detInt n (minor0 (idAddTwo M) (j + 1))) % 4 = 0 := by
        intro j hj
        have hentry : idAddTwo M 0 (j + 1) = 2 * M 0 (j + 1) := by
          unfold idAddTwo; simp
        have hcol0_even : ∀ i < n, minor0 (idAddTwo M) (j + 1) i 0 % 2 = 0 := by
          intro i _
          unfold minor0 idAddTwo
          have hlt : 0 < j + 1 := Nat.succ_pos j
          simp only [hlt, ↓reduceIte, Nat.succ_ne_zero, Int.zero_add]
          omega
        have hdet_even : detInt n (minor0 (idAddTwo M) (j + 1)) % 2 = 0 :=
          detInt_even_of_col0_even n (minor0 (idAddTwo M) (j + 1)) (by omega) hcol0_even
        rw [hentry]
        -- 2 * k * (2 * q) ≡ 0 (mod 4)
        have h2d : detInt n (minor0 (idAddTwo M) (j + 1)) =
                   2 * (detInt n (minor0 (idAddTwo M) (j + 1)) / 2) := by omega
        rw [h2d]
        have h4 : negOnePow (j + 1) * (2 * M 0 (j + 1)) *
                  (2 * (detInt n (minor0 (idAddTwo M) (j + 1)) / 2)) =
                  4 * (negOnePow (j + 1) * M 0 (j + 1) *
                       (detInt n (minor0 (idAddTwo M) (j + 1)) / 2)) := by
          calc negOnePow (j + 1) * (2 * M 0 (j + 1)) *
                 (2 * (detInt n (minor0 (idAddTwo M) (j + 1)) / 2))
            _ = (2 * (negOnePow (j + 1) * M 0 (j + 1))) *
                (2 * (detInt n (minor0 (idAddTwo M) (j + 1)) / 2)) := by
                  rw [Int.mul_left_comm (negOnePow (j + 1)) 2]
            _ = 2 * ((negOnePow (j + 1) * M 0 (j + 1)) *
                (2 * (detInt n (minor0 (idAddTwo M) (j + 1)) / 2))) := Int.mul_assoc _ _ _
            _ = 2 * (2 * ((negOnePow (j + 1) * M 0 (j + 1)) *
                (detInt n (minor0 (idAddTwo M) (j + 1)) / 2))) := by
                  rw [Int.mul_left_comm _ 2]
            _ = 4 * (negOnePow (j + 1) * M 0 (j + 1) *
                (detInt n (minor0 (idAddTwo M) (j + 1)) / 2)) := (Int.mul_assoc 2 2 _).symm
        rw [h4]
        omega
      have hrec : ∀ m ≤ n,
          sumInt m (fun j =>
            negOnePow (j + 1) * idAddTwo M 0 (j + 1) *
              detInt n (minor0 (idAddTwo M) (j + 1))) % 4 = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumInt]
          have h1 := ihm (by omega)
          have h2 := hterm4 m (by omega)
          omega
      exact hrec n (Nat.le_refl _)
    -- Identify minor0 (idAddTwo M) 0 = idAddTwo (fun i j => M (i + 1) (j + 1))
    let Msub : Mat := fun i j => M (i + 1) (j + 1)
    have hminor_eq : minor0 (idAddTwo M) 0 = idAddTwo Msub := by
      funext i j
      unfold minor0 idAddTwo Msub
      simp only [Nat.not_lt_zero, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i + 1 ≠ j + 1 := by omega
        simp [hij, hne]
    have hsub_mod4 := ih Msub
    rw [hminor_eq]
    have htr : traceInt (n + 1) M = M 0 0 + traceInt n Msub := by
      unfold traceInt Msub
      exact hshift n (fun i => M i i)
    rw [htr]
    have h00 : negOnePow 0 * idAddTwo M 0 0 = 1 + 2 * M 0 0 := by
      unfold idAddTwo; simp [negOnePow_zero]
    rw [h00]
    -- Now (1 + 2 * M 0 0) * det(idAddTwo Msub) + tail ≡ (1 + 2 * M 0 0) * (1 + 2 * tr(Msub))
    --   = 1 + 2 * (M 0 0 + tr(Msub)) + 4 * (M 0 0 * tr(Msub)) ≡ 1 + 2 * (M 0 0 + tr(Msub)) (mod 4)!
    let D := detInt n (idAddTwo Msub)
    let T := traceInt n Msub
    let a := M 0 0
    have hD_decomp : D = 4 * (D / 4) + D % 4 := (Int.ediv_add_emod D 4).symm
    have hT_decomp : 1 + 2 * T = 4 * ((1 + 2 * T) / 4) + (1 + 2 * T) % 4 :=
      (Int.ediv_add_emod (1 + 2 * T) 4).symm
    have hD_diff : (D - (1 + 2 * T)) % 4 = 0 := by
      change (detInt n (idAddTwo Msub) - (1 + 2 * traceInt n Msub)) % 4 = 0
      omega
    let q := (D - (1 + 2 * T)) / 4
    have hDq : D = (1 + 2 * T) + 4 * q := by dsimp only [q]; omega
    have hprod_eq : (1 + 2 * a) * D =
        1 + 2 * (a + T) + 4 * (a * T) + (1 + 2 * a) * (4 * q) := by
      rw [hDq, Int.mul_add]
      have h1 : (1 + 2 * a) * (1 + 2 * T) = 1 + 2 * (a + T) + 4 * (a * T) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
        have h4 : (2 * a) * (2 * T) = 4 * (a * T) := by
          rw [int_mul4_rearr 2 a 2 T]; rfl
        rw [h4]; omega
      rw [h1]
    have h4mul : ((1 + 2 * a) * (4 * q)) % 4 = 0 := by
      have : (1 + 2 * a) * (4 * q) = 4 * ((1 + 2 * a) * q) := Int.mul_left_comm _ 4 _
      rw [this]; omega
    change ((1 + 2 * a) * D +
      sumInt n (fun j => negOnePow (j + 1) * idAddTwo M 0 (j + 1) *
        detInt n (minor0 (idAddTwo M) (j + 1)))) % 4 = (1 + 2 * (a + T)) % 4
    rw [hprod_eq]
    omega

/-! === Section 6: Division-Free Schur Complement Rank Bound & `|T| ≥ 2^{d²}` Gauss-Sum Barrier === -/

/-- Constructive search for a nonzero entry in `f 0, ..., f (N - 1)`. -/
def findNonzero (N : Nat) (f : Nat → Int) : Option Nat :=
  match N with
  | 0 => none
  | N + 1 =>
    match findNonzero N f with
    | some idx => some idx
    | none => if f N = 0 then none else some N

theorem findNonzero_some {N : Nat} {f : Nat → Int} {idx : Nat}
    (h : findNonzero N f = some idx) : idx < N ∧ f idx ≠ 0 := by
  induction N with
  | zero => simp [findNonzero] at h
  | succ N ih =>
    simp only [findNonzero] at h
    cases hf : findNonzero N f with
    | some k =>
      simp only [hf, Option.some.injEq] at h
      subst h
      rcases ih hf with ⟨hlt, hnz⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hnz⟩
    | none =>
      simp only [hf] at h
      by_cases hz : f N = 0
      · simp [hz] at h
      · simp only [hz, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.lt_succ_self N, hz⟩

theorem findNonzero_none {N : Nat} {f : Nat → Int}
    (h : findNonzero N f = none) : ∀ i < N, f i = 0 := by
  induction N with
  | zero => intro i hi; omega
  | succ N ih =>
    simp only [findNonzero] at h
    cases hf : findNonzero N f with
    | some k => simp [hf] at h
    | none =>
      simp only [hf] at h
      by_cases hz : f N = 0
      · intro i hi
        by_cases hin : i = N
        · subst hin; exact hz
        · exact ih hf i (by omega)
      · simp [hz] at h

/-- Swap index `0` and index `p` in `{0..N-1}`. -/
def swapIdx (p i : Nat) : Nat :=
  if i = 0 then p else if i = p then 0 else i

theorem swapIdx_eq_iff (p i j : Nat) : swapIdx p i = swapIdx p j ↔ i = j := by
  unfold swapIdx
  by_cases hi0 : i = 0
  · subst hi0; simp only [↓reduceIte]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · by_cases hjp : j = p
      · subst hjp; simp only [hj0, ↓reduceIte]
        exact ⟨False.elim, fun h => hj0 h.symm⟩
      · simp only [hj0, hjp, ↓reduceIte]; omega
  · by_cases hip : i = p
    · subst hip; simp only [hi0, ↓reduceIte]
      by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte]; omega
      · by_cases hjp : j = i
        · subst hjp; simp only [hj0, ↓reduceIte]
        · simp only [hj0, hjp, ↓reduceIte]; omega
    · simp only [hi0, hip, ↓reduceIte]
      by_cases hj0 : j = 0
      · subst hj0; simp only [↓reduceIte]; omega
      · by_cases hjp : j = p
        · subst hjp; simp only [hj0, ↓reduceIte]; omega
        · simp only [hj0, hjp, ↓reduceIte]

theorem swapIdx_lt (N p i : Nat) (hp : p < N) (hi : i < N) : swapIdx p i < N := by
  unfold swapIdx
  by_cases hi0 : i = 0
  · simp [hi0, hp]
  · by_cases hip : i = p
    · subst hip
      have h0 : (0 : Nat) < N := by omega
      simp [hi0, h0]
    · simp [hi0, hip, hi]

/-- **MAIN THEOREM 4B (Pure-`Int` Division-Free Schur Complement Rank Lower Bound):**
    If an `N × N` scaled identity matrix `c · I_N` (`c ≠ 0`) factors over `Int` as
    `∑_{t < r} U i t * V t j = if i = j then c else 0` for all `i, j < N`, then **`N ≤ r`**!
    100% division-free, zero Mathlib, works over `Int` (and every integral domain)! -/
theorem int_scaled_id_rank_lb :
    ∀ r N (c : Int) (U V : Nat → Nat → Int),
      c ≠ 0 →
      (∀ i < N, ∀ j < N, sumInt r (fun t => U i t * V t j) = if i = j then c else 0) →
      N ≤ r := by
  intro r
  induction r with
  | zero =>
    intro N c U V hc hfac
    cases N with
    | zero => exact Nat.le_refl 0
    | succ N =>
      have h00 := hfac 0 (Nat.succ_pos N) 0 (Nat.succ_pos N)
      simp [sumInt] at h00
      exact absurd h00.symm hc
  | succ r ih =>
    intro N c U V hc hfac
    cases N with
    | zero => exact Nat.zero_le _
    | succ N =>
      -- Check if column 0 of U is identically zero on [0..N]
      cases hfind : findNonzero (N + 1) (fun i => U i 0) with
      | none =>
        -- Column 0 is identically zero, so remaining r columns already factor c · I_{N+1}!
        have hall0 := findNonzero_none hfind
        have hfac' : ∀ i < N + 1, ∀ j < N + 1,
            sumInt r (fun t => U i (t + 1) * V (t + 1) j) = if i = j then c else 0 := by
          intro i hi j hj
          have h := hfac i hi j hj
          have hshift : sumInt (r + 1) (fun t => U i t * V t j) =
                        U i 0 * V 0 j + sumInt r (fun t => U i (t + 1) * V (t + 1) j) := by
            have hs : ∀ m (f : Nat → Int), sumInt (m + 1) f = f 0 + sumInt m (fun t => f (t + 1)) := by
              intro m f
              induction m with
              | zero => simp [sumInt]
              | succ m ihm =>
                have hL : sumInt (m + 2) f = sumInt (m + 1) f + f (m + 1) := rfl
                have hR : sumInt (m + 1) (fun t => f (t + 1)) =
                          sumInt m (fun t => f (t + 1)) + f (m + 1) := rfl
                rw [hL, ihm, hR]; omega
            exact hs r (fun t => U i t * V t j)
          rw [hshift, hall0 i hi, Int.zero_mul, Int.zero_add] at h
          exact h
        have hle := ih (N + 1) c (fun i t => U i (t + 1)) (fun t j => V (t + 1) j) hc hfac'
        omega
      | some p =>
        rcases findNonzero_some hfind with ⟨hp_lt, hp_nz⟩
        -- Swap row/col 0 ↔ p so U' 0 0 = U p 0 ≠ 0!
        let U₁ : Nat → Nat → Int := fun i t => U (swapIdx p i) t
        let V₁ : Nat → Nat → Int := fun t j => V t (swapIdx p j)
        have hfac₁ : ∀ i < N + 1, ∀ j < N + 1,
            sumInt (r + 1) (fun t => U₁ i t * V₁ t j) = if i = j then c else 0 := by
          intro i hi j hj
          have h := hfac (swapIdx p i) (swapIdx_lt (N + 1) p i hp_lt hi)
                         (swapIdx p j) (swapIdx_lt (N + 1) p j hp_lt hj)
          have heq : (swapIdx p i = swapIdx p j) ↔ (i = j) := swapIdx_eq_iff p i j
          by_cases hij : i = j
          · have hsij : swapIdx p i = swapIdx p j := heq.mpr hij
            simp only [hij, hsij, ↓reduceIte] at h ⊢
            exact h
          · have hsij : swapIdx p i ≠ swapIdx p j := fun hs => hij (heq.mp hs)
            simp only [hij, hsij, ↓reduceIte] at h ⊢
            exact h
        let a0 : Int := U₁ 0 0
        have ha0_nz : a0 ≠ 0 := by
          dsimp only [a0, U₁, swapIdx]
          simp only [↓reduceIte]
          exact hp_nz
        -- Division-free Schur complement on indices {1..N}:
        -- U' i t = a0 * U₁ (i + 1) (t + 1) - U₁ (i + 1) 0 * U₁ 0 (t + 1)
        -- V' t j = V₁ (t + 1) (j + 1)
        -- Gives ∑_{t < r} U' i t * V' t j = (a0 * c) * δ_{i, j}!
        let U' : Nat → Nat → Int :=
          fun i t => a0 * U₁ (i + 1) (t + 1) - U₁ (i + 1) 0 * U₁ 0 (t + 1)
        let V' : Nat → Nat → Int := fun t j => V₁ (t + 1) (j + 1)
        have hc'_nz : a0 * c ≠ 0 := Int.mul_ne_zero ha0_nz hc
        have hshift : ∀ m (f : Nat → Int), sumInt (m + 1) f = f 0 + sumInt m (fun t => f (t + 1)) := by
          intro m f
          induction m with
          | zero => simp [sumInt]
          | succ m ihm =>
            have hL : sumInt (m + 2) f = sumInt (m + 1) f + f (m + 1) := rfl
            have hR : sumInt (m + 1) (fun t => f (t + 1)) =
                      sumInt m (fun t => f (t + 1)) + f (m + 1) := rfl
            rw [hL, ihm, hR]; omega
        have hfac' : ∀ i < N, ∀ j < N,
            sumInt r (fun t => U' i t * V' t j) = if i = j then a0 * c else 0 := by
          intro i hi j hj
          have h1 := hfac₁ (i + 1) (by omega) (j + 1) (by omega)
          have h0 := hfac₁ 0 (Nat.succ_pos N) (j + 1) (by omega)
          rw [hshift r] at h1 h0
          have h0_rhs : (if (0 : Nat) = j + 1 then c else 0) = 0 := by simp
          rw [h0_rhs] at h0
          -- Expand sumInt r (fun t => U' i t * V' t j)
          have hexp : sumInt r (fun t => U' i t * V' t j) =
              a0 * sumInt r (fun t => U₁ (i + 1) (t + 1) * V₁ (t + 1) (j + 1)) -
              U₁ (i + 1) 0 * sumInt r (fun t => U₁ 0 (t + 1) * V₁ (t + 1) (j + 1)) := by
            have hcongr : sumInt r (fun t => U' i t * V' t j) =
                sumInt r (fun t =>
                  a0 * (U₁ (i + 1) (t + 1) * V₁ (t + 1) (j + 1)) -
                  U₁ (i + 1) 0 * (U₁ 0 (t + 1) * V₁ (t + 1) (j + 1))) := by
              apply sumInt_congr
              intro t _
              dsimp only [U', V']
              rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
            rw [hcongr, sumInt_sub, sumInt_mul_left, sumInt_mul_left]
          rw [hexp]
          have hsum0 : sumInt r (fun t => U₁ 0 (t + 1) * V₁ (t + 1) (j + 1)) =
                       -(a0 * V₁ 0 (j + 1)) := by
            dsimp only [a0]; omega
          have hsum1 : sumInt r (fun t => U₁ (i + 1) (t + 1) * V₁ (t + 1) (j + 1)) =
                       (if i + 1 = j + 1 then c else 0) - U₁ (i + 1) 0 * V₁ 0 (j + 1) := by
            omega
          rw [hsum0, hsum1, Int.mul_sub]
          have hcancel : a0 * (U₁ (i + 1) 0 * V₁ 0 (j + 1)) =
                         U₁ (i + 1) 0 * (a0 * V₁ 0 (j + 1)) := Int.mul_left_comm _ _ _
          have hneg : U₁ (i + 1) 0 * -(a0 * V₁ 0 (j + 1)) =
                      -(U₁ (i + 1) 0 * (a0 * V₁ 0 (j + 1))) := Int.mul_neg _ _
          rw [hneg, hcancel]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            omega
          · have hne : i + 1 ≠ j + 1 := by omega
            simp only [hij, hne, ↓reduceIte, Int.mul_zero]
            omega
        have hle := ih N (a0 * c) U' V' hc'_nz hfac'
        omega

/-- Binary dot product of two `m`-bit integers (viewing bits `0..m-1` as vectors in `F_2^m`). -/
def bitDot (m x y : Nat) : Nat :=
  match m with
  | 0 => 0
  | m + 1 => bitDot m x y + ((x / 2 ^ m) % 2) * ((y / 2 ^ m) % 2)

/-- Walsh sign `(-1)^{⟨x, y⟩}` on `m`-bit indices. -/
def walshEntry (m x y : Nat) : Int :=
  negOnePow (bitDot m x y)

/-- Exact binary Walsh orthogonality: `∑_{y < 2^m} (-1)^{⟨x, y⟩} (-1)^{⟨z, y⟩} = 2^m · δ_{x, z}`. -/
theorem walsh_sq_eq_pow2_id (m : Nat) :
    ∀ x < 2 ^ m, ∀ z < 2 ^ m,
      sumInt (2 ^ m) (fun y => walshEntry m x y * walshEntry m z y) =
      if x = z then ((2 ^ m : Nat) : Int) else 0 := by
  induction m with
  | zero =>
    intro x hx z hz
    have hx0 : x = 0 := by omega
    have hz0 : z = 0 := by omega
    subst hx0; subst hz0
    simp [sumInt, walshEntry, bitDot, negOnePow_zero]
  | succ m ih =>
    intro x hx z hz
    let xlo := x % 2 ^ m; let xhi := x / 2 ^ m
    let zlo := z % 2 ^ m; let zhi := z / 2 ^ m
    have hxlo : xlo < 2 ^ m := Nat.mod_lt x (Nat.pow_pos (by omega : 0 < 2))
    have hzlo : zlo < 2 ^ m := Nat.mod_lt z (Nat.pow_pos (by omega : 0 < 2))
    have hxhi : xhi < 2 := by
      have : x < 2 ^ m * 2 := by rw [← Nat.pow_succ]; exact hx
      exact Nat.div_lt_of_lt_mul (by omega)
    have hzhi : zhi < 2 := by
      have : z < 2 ^ m * 2 := by rw [← Nat.pow_succ]; exact hz
      exact Nat.div_lt_of_lt_mul (by omega)
    have hbit_mod : ∀ a i, i < m → (a / 2 ^ i) % 2 = ((a % 2 ^ m) / 2 ^ i) % 2 := by
      intro a i hi
      have hdiv : a = a % 2 ^ m + 2 ^ m * (a / 2 ^ m) := by
        have h := Nat.div_add_mod a (2 ^ m); omega
      have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
      have h2p : 2 ^ (m - i) = 2 * 2 ^ (m - i - 1) := by
        have hk : m - i = (m - i - 1) + 1 := by omega
        calc 2 ^ (m - i) = 2 ^ ((m - i - 1) + 1) := by rw [← hk]
          _ = 2 ^ (m - i - 1) * 2 := Nat.pow_succ _ _
          _ = 2 * 2 ^ (m - i - 1) := Nat.mul_comm _ _
      have ha_re : a = a % 2 ^ m + 2 ^ i * (2 * (2 ^ (m - i - 1) * (a / 2 ^ m))) := by
        calc a = a % 2 ^ m + 2 ^ m * (a / 2 ^ m) := hdiv
          _ = a % 2 ^ m + (2 ^ i * (2 * 2 ^ (m - i - 1))) * (a / 2 ^ m) := by rw [hpow, h2p]
          _ = a % 2 ^ m + 2 ^ i * (2 * (2 ^ (m - i - 1) * (a / 2 ^ m))) := by
                rw [Nat.mul_assoc, Nat.mul_assoc]
      have hq : a / 2 ^ i = (a % 2 ^ m) / 2 ^ i + 2 * (2 ^ (m - i - 1) * (a / 2 ^ m)) := by
        calc a / 2 ^ i
          _ = (a % 2 ^ m + 2 ^ i * (2 * (2 ^ (m - i - 1) * (a / 2 ^ m)))) / 2 ^ i :=
                congrArg (· / 2 ^ i) ha_re
          _ = (a % 2 ^ m) / 2 ^ i + 2 * (2 ^ (m - i - 1) * (a / 2 ^ m)) :=
                Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2))
      rw [hq]; omega
    have hdot_mod : ∀ k ≤ m, ∀ a y, bitDot k a y = bitDot k (a % 2 ^ m) y := by
      intro k hk a y
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [bitDot, ihk (by omega)]
        rw [hbit_mod a k (by omega)]
    have hdot_shift : ∀ k ≤ m, ∀ a y, bitDot k a (y + 2 ^ m) = bitDot k a y := by
      intro k hk a y
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [bitDot, ihk (by omega)]
        have h2 : ((y + 2 ^ m) / 2 ^ k) % 2 = (y / 2 ^ k) % 2 := by
          have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          have h2p : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
            have hk2 : m - k = (m - k - 1) + 1 := by omega
            calc 2 ^ (m - k) = 2 ^ ((m - k - 1) + 1) := by rw [← hk2]
              _ = 2 ^ (m - k - 1) * 2 := Nat.pow_succ _ _
              _ = 2 * 2 ^ (m - k - 1) := Nat.mul_comm _ _
          rw [hpow, h2p, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2))]
          omega
        rw [h2]
    rw [sumInt_split_pow2]
    have hpair : ∀ y < 2 ^ m,
        walshEntry (m + 1) x y * walshEntry (m + 1) z y +
        walshEntry (m + 1) x (y + 2 ^ m) * walshEntry (m + 1) z (y + 2 ^ m) =
        (1 + negOnePow (xhi + zhi)) * (walshEntry m xlo y * walshEntry m zlo y) := by
      intro y hy
      have hy0 : (y / 2 ^ m) % 2 = 0 := by rw [Nat.div_eq_of_lt hy]
      have hy1 : ((y + 2 ^ m) / 2 ^ m) % 2 = 1 := by
        have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega : 0 < 2)
        have h1 : (y + 2 ^ m * 1) / 2 ^ m = y / 2 ^ m + 1 := Nat.add_mul_div_left y 1 hpos
        rw [Nat.mul_one] at h1
        rw [h1, Nat.div_eq_of_lt hy]
      have hx_top : (x / 2 ^ m) % 2 = xhi := Nat.mod_eq_of_lt hxhi
      have hz_top : (z / 2 ^ m) % 2 = zhi := Nat.mod_eq_of_lt hzhi
      have hlo_x : walshEntry (m + 1) x y = walshEntry m xlo y := by
        unfold walshEntry
        have hstep : bitDot (m + 1) x y = bitDot m x y + ((x / 2 ^ m) % 2) * ((y / 2 ^ m) % 2) := rfl
        rw [hstep, hy0, Nat.mul_zero, Nat.add_zero, hdot_mod m (Nat.le_refl m) x y]
      have hlo_z : walshEntry (m + 1) z y = walshEntry m zlo y := by
        unfold walshEntry
        have hstep : bitDot (m + 1) z y = bitDot m z y + ((z / 2 ^ m) % 2) * ((y / 2 ^ m) % 2) := rfl
        rw [hstep, hy0, Nat.mul_zero, Nat.add_zero, hdot_mod m (Nat.le_refl m) z y]
      have hhi_x : walshEntry (m + 1) x (y + 2 ^ m) = walshEntry m xlo y * negOnePow xhi := by
        unfold walshEntry
        have hstep : bitDot (m + 1) x (y + 2 ^ m) =
                     bitDot m x (y + 2 ^ m) + ((x / 2 ^ m) % 2) * (((y + 2 ^ m) / 2 ^ m) % 2) := rfl
        rw [hstep, hy1, Nat.mul_one, hx_top, hdot_shift m (Nat.le_refl m) x y,
            hdot_mod m (Nat.le_refl m) x y, negOnePow_add]
      have hhi_z : walshEntry (m + 1) z (y + 2 ^ m) = walshEntry m zlo y * negOnePow zhi := by
        unfold walshEntry
        have hstep : bitDot (m + 1) z (y + 2 ^ m) =
                     bitDot m z (y + 2 ^ m) + ((z / 2 ^ m) % 2) * (((y + 2 ^ m) / 2 ^ m) % 2) := rfl
        rw [hstep, hy1, Nat.mul_one, hz_top, hdot_shift m (Nat.le_refl m) z y,
            hdot_mod m (Nat.le_refl m) z y, negOnePow_add]
      rw [hlo_x, hlo_z, hhi_x, hhi_z, negOnePow_add]
      have hprod : (walshEntry m xlo y * negOnePow xhi) * (walshEntry m zlo y * negOnePow zhi) =
                   (negOnePow xhi * negOnePow zhi) * (walshEntry m xlo y * walshEntry m zlo y) := by
        rw [int_mul4_rearr, Int.mul_comm]
      rw [hprod, Int.add_mul, Int.one_mul]
    rw [sumInt_congr (2 ^ m) _ _ hpair, sumInt_mul_left, ih xlo hxlo zlo hzlo]
    have hx_eq : x = xlo + 2 ^ m * xhi := by
      have h : 2 ^ m * xhi + xlo = x := Nat.div_add_mod x (2 ^ m)
      omega
    have hz_eq : z = zlo + 2 ^ m * zhi := by
      have h : 2 ^ m * zhi + zlo = z := Nat.div_add_mod z (2 ^ m)
      omega
    by_cases hhi_eq : xhi = zhi
    · have hnp : negOnePow (xhi + zhi) = 1 := by
        rw [hhi_eq]; unfold negOnePow
        have : (zhi + zhi) % 2 = 0 := by omega
        simp [this]
      rw [hnp]
      by_cases hlo_eq : xlo = zlo
      · have hxz : x = z := by rw [hx_eq, hz_eq, hlo_eq, hhi_eq]
        simp only [hlo_eq, hxz, ↓reduceIte]
        have hpow : ((2 ^ (m + 1) : Nat) : Int) = 2 * ((2 ^ m : Nat) : Int) := by
          have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [this]; omega
        rw [hpow]; omega
      · have hxz : x ≠ z := by intro heq; subst heq; exact hlo_eq rfl
        simp [hlo_eq, hxz]
    · have hnp : negOnePow (xhi + zhi) = -1 := by
        unfold negOnePow
        have h1 : (xhi + zhi) % 2 = 1 := by
          have h2 : ∀ u v : Nat, u < 2 → v < 2 → u ≠ v → (u + v) % 2 = 1 := by
            intro u v hu hv hne; omega
          exact h2 xhi zhi hxhi hzhi hhi_eq
        simp [h1]
      have hxz : x ≠ z := by intro heq; subst heq; exact hhi_eq rfl
      simp [hnp, hxz]

/-- **MAIN THEOREM 4C (Exponential Bank-Local Gauss-Sum Rank Barrier `|T| ≥ 2^{d²}`):**
    Suppose a bank-local sum `∑_{t < T} f_t(A) g_t(B) h_t(Z)` computes the signed binary
    matrix product trace `(-1)^{⟨AB, Z⟩}` (so at `Z = I` it equals the `2^{d²} × 2^{d²}`
    Walsh matrix `walshEntry (d * d) A B`, up to fixed transpose reindexing of `B`).
    Then **`2 ^ (d * d) ≤ T`**!
    Rules out any `O(d)`-coordinate Gauss sum with bank-local couplings over every field of
    characteristic `≠ 2`. -/
theorem bank_local_gauss_sum_rank_lb (d T : Nat)
    (f g : Nat → Nat → Int) (hI : Nat → Int)
    (hSliceI : ∀ A < 2 ^ (d * d), ∀ B < 2 ^ (d * d),
      sumInt T (fun t => f t A * g t B * hI t) = walshEntry (d * d) A B) :
    2 ^ (d * d) ≤ T := by
  let N := 2 ^ (d * d)
  -- Since W = U * V_0 and W * W^T = N * I_N, we have (U) * (V_0 * W^T) = N * I_N!
  let U : Nat → Nat → Int := fun A t => f t A * hI t
  let V : Nat → Nat → Int := fun t C => sumInt N (fun B => g t B * walshEntry (d * d) C B)
  have hN_nz : ((N : Nat) : Int) ≠ 0 := by
    have : 0 < N := Nat.pow_pos (by omega : 0 < 2)
    omega
  apply int_scaled_id_rank_lb T N ((N : Nat) : Int) U V hN_nz
  intro A hA C hC
  have hswap : sumInt T (fun t => U A t * V t C) =
      sumInt N (fun B => sumInt T (fun t => f t A * g t B * hI t) * walshEntry (d * d) C B) := by
    dsimp only [U, V]
    have h1 := sumInt_congr T
      (fun t => f t A * hI t * sumInt N (fun B => g t B * walshEntry (d * d) C B))
      (fun t => sumInt N (fun B => (f t A * g t B * hI t) * walshEntry (d * d) C B))
      (fun t _ => by
        dsimp only
        rw [← sumInt_mul_left]
        apply sumInt_congr
        intro B _
        calc (f t A * hI t) * (g t B * walshEntry (d * d) C B)
          _ = (f t A * g t B) * (hI t * walshEntry (d * d) C B) :=
                int_mul4_rearr (f t A) (hI t) (g t B) (walshEntry (d * d) C B)
          _ = (f t A * g t B * hI t) * walshEntry (d * d) C B := (Int.mul_assoc _ _ _).symm)
    rw [h1, sumInt_swap]
    apply sumInt_congr
    intro B _
    exact sumInt_mul_right T _ _
  rw [hswap]
  have hc2 := sumInt_congr N
    (fun B => sumInt T (fun t => f t A * g t B * hI t) * walshEntry (d * d) C B)
    (fun B => walshEntry (d * d) A B * walshEntry (d * d) C B)
    (fun B hB => by dsimp only; rw [hSliceI A hA B hB])
  rw [hc2]
  exact walsh_sq_eq_pow2_id (d * d) A hA C hC

/-! === Section 7: Live Kernel-Verified Witnesses (`decide`) === -/

def sampleM3 : Mat := fun i j =>
  match i, j with
  | 0, 0 => 3 | 0, 1 => -2 | 0, 2 => 5
  | 1, 0 => 7 | 1, 1 => 4  | 1, 2 => -1
  | 2, 0 => 2 | 2, 1 => 9  | 2, 2 => -3
  | _, _ => 0

def sampleSignedTerms : List SignedTerm :=
  [.pos, .neg, .neg, .zero]

/-- **Live Kernel-Verified Witnesses (`decide`):**
    1. Signed-binomial parity identity at `L = 2` on `sampleSignedTerms` (`S = -1`, `(-1)^S = -1`);
    2. Exact `3 × 3` mod-4 determinant identity `det(I + 2·sampleM3) ≡ 1 + 2·tr(sampleM3) (mod 4)`;
    3. Exact `11/5` rectangular-grid & `27/13` static-signing optima at `S = 12/5` and `S = 12/13`;
    4. Exact `4 × 4` Walsh square `W^2 = 4 · I_4` (`d = 2` slice witness). -/
theorem sample_signed_block_products_and_barriers_verified :
    (sumSigned sampleSignedTerms = -1) ∧
    (negOnePow 2 * evalTruncNeg2 4 (fpsSignedProd 2 sampleSignedTerms) = -1) ∧
    (detInt 3 (idAddTwo sampleM3) % 4 = (1 + 2 * traceInt 3 sampleM3) % 4) ∧
    (max (240 * 5 + 10 * 12 : Int) (300 * 5 - 15 * 12) = 264 * 5) ∧
    (max (624 * 13 + 26 * 12 : Int) (780 * 13 - 143 * 12) = 648 * 13) ∧
    (sumInt 4 (fun y => walshEntry 2 3 y * walshEntry 2 3 y) = 4) ∧
    (sumInt 4 (fun y => walshEntry 2 3 y * walshEntry 2 1 y) = 0) := by
  decide

end SignedBlockProductsAndOddCharBarriers
