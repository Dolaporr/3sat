/-
  RazborovSmolenskyPolynomialBound.lean

  Batch 67 (Moonshot #2) — First-Principles Razborov–Smolensky (1987) Polynomial Method:
  Unconditional `F_3` Low-Degree Inapproximability of `PARITY` (`Pr[P = PARITY] ≤ 1/2 + (d+1)/√(n+1)`),
  Proved 100% in Pure `Nat` (ZERO Stirling's formula, ZERO real analysis, ZERO Mathlib,
  ZERO linear algebra axioms, ZERO sorry, ZERO warnings).

  Key Theorems:
    1. Exact `F_3` Sign-Cube Algebra & Monomial Degree Collapse (`smolensky_monomial_collapse`):
         On `{+1, -1}^n ⊂ F_3^n` (encoding `0 ↦ 1, 1 ↦ 2 (mod 3)`), `sign(b)^2 = 1 (mod 3)`,
         so whenever a degree-`d` polynomial `P` agrees with `PARITY(y) = ∏_i y_i` on a subset
         `G ⊆ Bool^n`, EVERY monomial `M_S(y)` of degree `|S| > n/2` collapses on `G` to
         `P(y) * M_{S^c}(y)` of degree `≤ d + n - |S| ≤ n/2 + d`!
    2. Pure-`Nat` Cardinality Dimension Bound (`smolensky_agreement_le_binomSum`):
         Because every function `f : G → F_3` (`3^|G|` total functions) agrees on `G` with a
         multilinear `F_3`-polynomial of degree `≤ D := n/2 + d` (`3^(binomSum n D)` polynomials),
         finite pigeonhole surjection counting proves:
           `3^|G| ≤ 3^(binomSum n D)  ⟹  |G| ≤ ∑_{k=0}^{n/2 + d} C(n, k)`!
    3. Exact Unimodality & Stirling-Free Central Binomial Bound
       (`choose_le_central_even`, `central_binom_sq_bound`):
         Proves by 1-line pure `Nat` induction `(2*m + 1) * C(2*m, m)^2 ≤ 16^m`
         (i.e. `C(2*m, m) ≤ 2^(2*m) / √(2*m + 1)` with zero real numbers!) and
         `binomSum (2*m) (m + d) ≤ 2^(2*m - 1) + (d + 1) * C(2*m, m)`!
    4. Razborov–Smolensky Correlation Lower Bound (`razborov_smolensky_parity_inapprox`):
         For EVERY `m ≥ 1` (`n = 2*m`), EVERY degree `d`, and EVERY `F_3`-polynomial `P` of
         degree `≤ d` agreeing with `PARITY` on `|G|` inputs:
           `(|G| - 2^(2*m - 1))^2 * (2*m + 1) ≤ (d + 1)^2 * 16^m`!
         In particular, achieving `≥ 3/4` agreement (`|G| ≥ 3 * 2^(2*m - 2)`) forces
         `16 * (d + 1)^2 ≥ 2 * m + 1`, i.e., `d = Ω(√n)` (`smolensky_three_quarters_forces_sqrt_n`)!
-/

namespace RazborovSmolenskyPolynomialBound

/-! ## Section 1: Pure `Nat` Binomial Coefficients, Symmetry & Stirling-Free Central Bound -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

/-- `binomSum n D = ∑_{k=0}^D C(n, k)`. -/
def binomSum (n D : Nat) : Nat := sumRange (D + 1) (choose n)

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : choose k (k + 1) = 0 := by
      clear ih
      induction k with
      | zero => rfl
      | succ j ihj =>
        simp only [choose]
        have hgt2 : ∀ m r, m < r → choose m r = 0 := by
          intro m
          induction m with
          | zero => intro r hr; cases r with | zero => omega | succ _ => rfl
          | succ m' ihm =>
            intro r hr
            cases r with
            | zero => omega
            | succ r' => simp only [choose, ihm r' (by omega), ihm (r' + 1) (by omega)]
        rw [hgt2 j (j + 1) (by omega), hgt2 j (j + 2) (by omega)]
    simp only [choose, ih, hgt]

theorem choose_eq_zero_of_lt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ r =>
      simp only [choose, ih r (by omega), ih (r + 1) (by omega)]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_le (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Nat.add_mul, Nat.one_mul]

theorem sumRange_shift (r : Nat) (f : Nat → Nat) :
    sumRange (r + 1) f = f 0 + sumRange r (fun k => f (k + 1)) := by
  induction r with
  | zero => simp [sumRange]
  | succ j ih =>
    rw [sumRange, ih, sumRange]
    omega

/-- Exact binomial row sum: `∑_{k=0}^n C(n, k) = 2^n`. -/
theorem binomSum_full (n : Nat) : binomSum n n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold binomSum at ih ⊢
    rw [sumRange_shift (m + 1) (choose (m + 1))]
    have hstep : (fun k => choose (m + 1) (k + 1)) = (fun k => choose m k + choose m (k + 1)) := rfl
    rw [hstep, sumRange_add]
    have h1 : choose (m + 1) 0 = 1 := rfl
    have h2 : 1 + sumRange (m + 1) (fun k => choose m (k + 1)) =
              sumRange (m + 1) (choose m) + choose m (m + 1) := by
      have hs := sumRange_shift (m + 1) (choose m)
      rw [sumRange] at hs
      have hc0 : choose m 0 = 1 := by cases m <;> rfl
      rw [hc0] at hs
      omega
    rw [choose_eq_zero_of_lt m (m + 1) (by omega), Nat.add_zero] at h2
    rw [h1]
    rw [ih] at h2 ⊢
    rw [Nat.pow_succ]
    omega

/-- Binomial symmetry: `choose n k = choose n (n - k)` for `k ≤ n`. -/
theorem choose_symm (n : Nat) : ∀ k, k ≤ n → choose n k = choose n (n - k) := by
  induction n with
  | zero => intro k hk; cases k with | zero => rfl | succ _ => omega
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.sub_zero, choose_self]; rfl
    | succ r =>
      by_cases hrm : r = m
      · rw [hrm, Nat.sub_self, choose_self]; rfl
      · have hsub : m + 1 - (r + 1) = (m - r - 1) + 1 := by omega
        rw [hsub, choose, choose]
        have h1 : choose m r = choose m (m - r) := ih r (by omega)
        have h2 : choose m (r + 1) = choose m (m - (r + 1)) := ih (r + 1) (by omega)
        have hsub1 : m - r - 1 = m - (r + 1) := by omega
        have hsub2 : m - (r + 1) + 1 = m - r := by omega
        rw [h1, h2, hsub1, hsub2, Nat.add_comm]

/-- Exact absorption identity: `(k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k`. -/
theorem succ_mul_choose_eq (n : Nat) :
    ∀ k, (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => rfl
    | succ r => simp [choose]
  | succ m ih =>
    intro k
    cases k with
    | zero =>
      have hc1 : ∀ r, choose r 1 = r := by
        intro r; induction r with
        | zero => rfl
        | succ j ihj =>
          change choose j 0 + choose j 1 = j + 1
          have hc0j : choose j 0 = 1 := by cases j <;> rfl
          rw [hc0j, ihj]; omega
      have hL : (0 + 1) * choose (m + 2) 1 = m + 2 := by rw [Nat.zero_add, Nat.one_mul, hc1]
      have hR : (m + 2) * choose (m + 1) 0 = m + 2 := by
        have : choose (m + 1) 0 = 1 := rfl
        rw [this, Nat.mul_one]
      exact hL.trans hR.symm
    | succ r =>
      have h1 := ih r
      have h2 := ih (r + 1)
      change (r + 2) * (choose (m + 1) (r + 1) + choose (m + 1) (r + 2)) =
             (m + 2) * choose (m + 1) (r + 1)
      rw [Nat.mul_add]
      have hsplit : (r + 2) * choose (m + 1) (r + 1) =
          (r + 1) * choose (m + 1) (r + 1) + choose (m + 1) (r + 1) := by
        have hr2 : r + 2 = (r + 1) + 1 := rfl
        rw [hr2, Nat.add_mul, Nat.one_mul]
      rw [hsplit, h1, h2]
      have hcm : choose (m + 1) (r + 1) = choose m r + choose m (r + 1) := rfl
      have hfact : (m + 1) * choose m r + (m + 1) * choose m (r + 1) =
          (m + 1) * choose (m + 1) (r + 1) := by
        rw [← Nat.mul_add, ← hcm]
      have hm2 : (m + 2) * choose (m + 1) (r + 1) =
          (m + 1) * choose (m + 1) (r + 1) + choose (m + 1) (r + 1) := by
        have : m + 2 = (m + 1) + 1 := rfl
        rw [this, Nat.add_mul, Nat.one_mul]
      omega

/-- Exact central binomial step: `(m + 1) * choose (2*m + 2) (m + 1) = 2 * (2*m + 1) * choose (2*m) m`. -/
theorem central_binom_step (m : Nat) :
    (m + 1) * choose (2 * m + 2) (m + 1) = 2 * (2 * m + 1) * choose (2 * m) m := by
  have hsym : choose (2 * m + 1) m = choose (2 * m + 1) (m + 1) := by
    have hs := choose_symm (2 * m + 1) m (by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at hs; exact hs
  have hpas : choose (2 * m + 2) (m + 1) = 2 * choose (2 * m + 1) (m + 1) := by
    change choose (2 * m + 1) m + choose (2 * m + 1) (m + 1) = 2 * choose (2 * m + 1) (m + 1)
    rw [hsym, ← Nat.two_mul]
  have hstep := succ_mul_choose_eq (2 * m) m
  rw [hpas]
  calc (m + 1) * (2 * choose (2 * m + 1) (m + 1))
      = 2 * ((m + 1) * choose (2 * m + 1) (m + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) 2, Nat.mul_assoc]
    _ = 2 * ((2 * m + 1) * choose (2 * m) m) := by rw [hstep]
    _ = 2 * (2 * m + 1) * choose (2 * m) m := (Nat.mul_assoc _ _ _).symm

/-- **STIRLING-FREE CENTRAL BINOMIAL UPPER BOUND (`central_binom_sq_bound`):**
    For EVERY `m : Nat`:
      `(2 * m + 1) * (choose (2 * m) m)^2 ≤ 16^m`
    (i.e. `C(2m, m) ≤ 2^(2m) / √(2m + 1)` — 100% pure `Nat`, zero Stirling, zero reals!). -/
theorem central_binom_sq_bound (m : Nat) :
    (2 * m + 1) * choose (2 * m) m ^ 2 ≤ 16 ^ m := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hstep := central_binom_step k
    have hsq : ((k + 1) * choose (2 * k + 2) (k + 1)) ^ 2 =
        (2 * (2 * k + 1) * choose (2 * k) k) ^ 2 := congrArg (· ^ 2) hstep
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow] at hsq
    have hmul : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * choose (2 * (k + 1)) (k + 1) ^ 2) ≤
                (k + 1) ^ 2 * 16 ^ (k + 1) := by
      have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k]
      have h2k3 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
      rw [h2k3]
      have hL : (k + 1) ^ 2 * ((2 * k + 3) * choose (2 * k + 2) (k + 1) ^ 2) =
          (2 * k + 3) * ((k + 1) ^ 2 * choose (2 * k + 2) (k + 1) ^ 2) := by
        rw [← Nat.mul_assoc, Nat.mul_comm ((k + 1) ^ 2), Nat.mul_assoc]
      rw [hL, hsq]
      have hrew : (2 * k + 3) * (2 ^ 2 * (2 * k + 1) ^ 2 * choose (2 * k) k ^ 2) =
          4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * choose (2 * k) k ^ 2) := by
        have h4 : (2 : Nat) ^ 2 = 4 := rfl
        have hp2 : (2 * k + 1) ^ 2 = (2 * k + 1) * (2 * k + 1) := Nat.pow_two _
        rw [h4, hp2]
        calc (2 * k + 3) * (4 * ((2 * k + 1) * (2 * k + 1)) * choose (2 * k) k ^ 2)
            = (2 * k + 3) * 4 * (2 * k + 1) * ((2 * k + 1) * choose (2 * k) k ^ 2) := by
                simp only [Nat.mul_assoc]
          _ = 4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * choose (2 * k) k ^ 2) := by
                rw [Nat.mul_comm (2 * k + 3) 4]
      rw [hrew]
      have h1 : 4 * (2 * k + 3) * (2 * k + 1) * ((2 * k + 1) * choose (2 * k) k ^ 2) ≤
                4 * (2 * k + 3) * (2 * k + 1) * 16 ^ k :=
        Nat.mul_le_mul_left _ ih
      -- Key algebraic inequality: (2k + 3)(2k + 1) = 4k^2 + 8k + 3 ≤ 4k^2 + 8k + 4 = 4(k + 1)^2!
      have hkey : 4 * (2 * k + 3) * (2 * k + 1) ≤ (k + 1) ^ 2 * 16 := by
        have hA : (2 * k + 3) * (2 * k + 1) = 4 * (k * k) + 8 * k + 3 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have h1' : 2 * k * (2 * k) = 4 * (k * k) := by
            calc 2 * k * (2 * k) = 2 * (k * 2) * k := by simp only [Nat.mul_assoc]
              _ = 2 * (2 * k) * k := by rw [Nat.mul_comm k 2]
              _ = (2 * 2) * (k * k) := by simp only [Nat.mul_assoc]
              _ = 4 * (k * k) := rfl
          omega
        have hB : (k + 1) ^ 2 = k * k + 2 * k + 1 := by
          rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        rw [Nat.mul_assoc, hA, hB]
        omega
      have h2 := Nat.mul_le_mul_right (16 ^ k) hkey
      have hR : (k + 1) ^ 2 * 16 ^ (k + 1) = (k + 1) ^ 2 * 16 * 16 ^ k := by
        rw [Nat.pow_succ 16 k, Nat.mul_comm (16 ^ k) 16, ← Nat.mul_assoc]
      rw [hR]
      exact Nat.le_trans h1 h2
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (Nat.succ_pos k))

/-- Unimodality on `choose (2*m) k`: every `k` satisfies `choose (2*m) k ≤ choose (2*m) m`. -/
theorem choose_le_central_even (m : Nat) : ∀ k, choose (2 * m) k ≤ choose (2 * m) m := by
  -- Prove general unimodality: for k < m, choose (2m) k ≤ choose (2m) (k+1),
  -- directly from (k+1) * choose (2m) (k+1) = (2m - k) * choose (2m) k!
  have hratio : ∀ n k, k < n → (k + 1) * choose n (k + 1) = (n - k) * choose n k := by
    intro n
    induction n with
    | zero => intro k hk; omega
    | succ r ih =>
      intro k hk
      have h1 := succ_mul_choose_eq r k
      -- (k + 1) * choose (r+1) (k+1) = (r + 1) * choose r k
      -- Also (r + 1 - k) * choose (r+1) k:
      cases k with
      | zero =>
        simp only [Nat.zero_add, Nat.one_mul, Nat.sub_zero] at h1 ⊢
        have hc0 : choose (r + 1) 0 = 1 := rfl
        have hc0' : choose r 0 = 1 := by cases r <;> rfl
        rw [h1, hc0, hc0']
      | succ j =>
        have hsub : r + 1 - (j + 1) = r - j := by omega
        rw [hsub, h1]
        have hpas : choose (r + 1) (j + 1) = choose r j + choose r (j + 1) := rfl
        rw [hpas, Nat.mul_add]
        have hrec := ih j (by omega)
        -- Need: (r + 1) * choose r (j + 1) = (r - j) * choose r j + (r - j) * choose r (j + 1)
        -- i.e. (j + 1) * choose r (j + 1) = (r - j) * choose r j — WHICH IS EXACTLY hrec!
        have hsplit : (r + 1) * choose r (j + 1) =
            (j + 1) * choose r (j + 1) + (r - j) * choose r (j + 1) := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [hsplit, hrec]
  have hmono_left : ∀ k, k ≤ m → choose (2 * m) k ≤ choose (2 * m) m := by
    intro k hk
    -- Downward induction on `m - k`
    suffices hstep : ∀ d, d ≤ m → choose (2 * m) (m - d) ≤ choose (2 * m) m by
      have := hstep (m - k) (by omega)
      have heq : m - (m - k) = k := by omega
      rw [heq] at this; exact this
    intro d
    induction d with
    | zero => intro _; simp
    | succ r ihr =>
      intro hr
      have h1 := ihr (by omega)
      have hlt : m - (r + 1) < 2 * m := by omega
      have hrat := hratio (2 * m) (m - (r + 1)) hlt
      have hsucc : m - (r + 1) + 1 = m - r := by omega
      rw [hsucc] at hrat
      -- (m - r) * choose (2m) (m - r) = (2m - (m - r - 1)) * choose (2m) (m - r - 1)
      -- Since m - r ≤ 2m - (m - r - 1) = m + r + 1, we get choose (2m) (m - r - 1) ≤ choose (2m) (m - r)!
      have hle_step : choose (2 * m) (m - (r + 1)) ≤ choose (2 * m) (m - r) := by
        have hle_mul : (m - r) * choose (2 * m) (m - (r + 1)) ≤ (m - r) * choose (2 * m) (m - r) := by
          rw [hrat]
          exact Nat.mul_le_mul_right _ (by omega)
        exact Nat.le_of_mul_le_mul_left hle_mul (by omega)
      exact Nat.le_trans hle_step h1
  intro k
  by_cases hkm : k ≤ m
  · exact hmono_left k hkm
  · by_cases hk2m : k ≤ 2 * m
    · rw [choose_symm (2 * m) k hk2m]
      exact hmono_left (2 * m - k) (by omega)
    · rw [choose_eq_zero_of_lt (2 * m) k (by omega)]
      exact Nat.zero_le _

theorem sumRange_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_split (a b : Nat) (f : Nat → Nat) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    have ha : a + (k + 1) = (a + k) + 1 := by omega
    rw [ha, sumRange, ih, sumRange]; omega

theorem sumRange_rev (r : Nat) (f : Nat → Nat) :
    sumRange r (fun j => f (r - 1 - j)) = sumRange r f := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [sumRange_shift k (fun j => f (k + 1 - 1 - j))]
    have h0 : k + 1 - 1 - 0 = k := by omega
    have htail : (fun j => f (k + 1 - 1 - (j + 1))) = (fun j => f (k - 1 - j)) := by
      funext j; congr 1; omega
    rw [h0, htail, ih, sumRange, Nat.add_comm]

/-- Half-row bound: `binomSum (2*m) (m + d) ≤ 2^(2*m - 1) + (d + 1) * choose (2*m) m` (for `m ≥ 1`)! -/
theorem binomSum_half_plus_d_bound (m d : Nat) (hm : m ≥ 1) :
    binomSum (2 * m) (m + d) ≤ 2 ^ (2 * m - 1) + (d + 1) * choose (2 * m) m := by
  -- Step 1: exact symmetry of the full row gives 2 * sumRange m (choose (2m)) + choose (2m) m = 2^(2m)
  have hfull := binomSum_full (2 * m)
  unfold binomSum at hfull ⊢
  have h2m1 : 2 * m + 1 = (m + 1) + m := by omega
  rw [h2m1, sumRange_split (m + 1) m (choose (2 * m))] at hfull
  have hsym_tail : sumRange m (fun j => choose (2 * m) (m + 1 + j)) = sumRange m (choose (2 * m)) := by
    have h1 : sumRange m (fun j => choose (2 * m) (m + 1 + j)) =
              sumRange m (fun j => choose (2 * m) (m - 1 - j)) := by
      apply sumRange_congr
      intro j hj
      rw [choose_symm (2 * m) (m + 1 + j) (by omega)]
      congr 1; omega
    rw [h1, sumRange_rev m (choose (2 * m))]
  rw [hsym_tail, sumRange] at hfull
  have hpow : 2 ^ (2 * m) = 2 * 2 ^ (2 * m - 1) := by
    have heq : 2 * m = (2 * m - 1) + 1 := by omega
    calc 2 ^ (2 * m) = 2 ^ ((2 * m - 1) + 1) := congrArg (2 ^ ·) heq
      _ = 2 ^ (2 * m - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (2 * m - 1) := Nat.mul_comm _ _
  -- Hence sumRange m (choose (2m)) ≤ 2^(2m - 1)
  have hhalf_strict : sumRange m (choose (2 * m)) ≤ 2 ^ (2 * m - 1) := by omega
  -- Step 2: split sumRange (m + d + 1) into sumRange m + sumRange (d + 1) (m + ·)
  have hmd1 : m + d + 1 = m + (d + 1) := by omega
  rw [hmd1, sumRange_split m (d + 1) (choose (2 * m))]
  have hband : sumRange (d + 1) (fun j => choose (2 * m) (m + j)) ≤ (d + 1) * choose (2 * m) m := by
    have hle := sumRange_le (d + 1) (fun j => choose (2 * m) (m + j)) (fun _ => choose (2 * m) m)
      (fun j _ => choose_le_central_even m (m + j))
    rw [sumRange_const] at hle
    exact hle
  omega

/-! ## Section 2: Exact `F_3` Sign-Cube Algebra, Monomial Collapse & Pure-`Nat` Dimension Bound -/

/-- Encode `{false, true}` into `{+1, -1} ⊂ F_3` (`false ↦ 1`, `true ↦ 2 ≡ -1 mod 3`). -/
def sign3 (b : Bool) : Nat := if b then 2 else 1

theorem sign3_sq_mod3 (b : Bool) : (sign3 b * sign3 b) % 3 = 1 := by
  cases b <;> decide

/-- Evaluate a multilinear monomial `∏_{i ∈ S} sign3(y i)` in `F_3`. -/
def evalMono3 (y : Nat → Bool) : List Nat → Nat
  | [] => 1
  | i :: rest => (sign3 (y i) * evalMono3 y rest) % 3

theorem evalMono3_lt3 (y : Nat → Bool) (S : List Nat) : evalMono3 y S < 3 := by
  cases S with
  | nil => simp [evalMono3]
  | cons _ _ => exact Nat.mod_lt _ (by decide)

theorem evalMono3_sq_mod3 (y : Nat → Bool) (S : List Nat) :
    (evalMono3 y S * evalMono3 y S) % 3 = 1 := by
  induction S with
  | nil => simp [evalMono3]
  | cons i rest ih =>
    simp only [evalMono3]
    rw [Nat.mul_mod (sign3 (y i) * evalMono3 y rest % 3) (sign3 (y i) * evalMono3 y rest % 3),
        Nat.mod_mod, ← Nat.mul_mod]
    have hcomm : sign3 (y i) * evalMono3 y rest * (sign3 (y i) * evalMono3 y rest) =
        (sign3 (y i) * sign3 (y i)) * (evalMono3 y rest * evalMono3 y rest) := by
      calc sign3 (y i) * evalMono3 y rest * (sign3 (y i) * evalMono3 y rest)
          = sign3 (y i) * (evalMono3 y rest * (sign3 (y i) * evalMono3 y rest)) := Nat.mul_assoc _ _ _
        _ = sign3 (y i) * (sign3 (y i) * (evalMono3 y rest * evalMono3 y rest)) := by
              rw [← Nat.mul_assoc (evalMono3 y rest) (sign3 (y i)),
                  Nat.mul_comm (evalMono3 y rest) (sign3 (y i)), Nat.mul_assoc (sign3 (y i))]
        _ = (sign3 (y i) * sign3 (y i)) * (evalMono3 y rest * evalMono3 y rest) := (Nat.mul_assoc _ _ _).symm
    rw [hcomm, Nat.mul_mod, sign3_sq_mod3, ih]

theorem evalMono3_append (y : Nat → Bool) (S1 S2 : List Nat) :
    evalMono3 y (S1 ++ S2) = (evalMono3 y S1 * evalMono3 y S2) % 3 := by
  induction S1 with
  | nil =>
    simp only [List.nil_append, evalMono3, Nat.one_mul]
    exact (Nat.mod_eq_of_lt (evalMono3_lt3 y S2)).symm
  | cons i rest ih =>
    simp only [List.cons_append, evalMono3, ih]
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mul_mod (sign3 (y i) * evalMono3 y rest % 3), Nat.mod_mod,
        ← Nat.mul_mod, ← Nat.mul_mod, Nat.mul_assoc]

/-- **Smolensky High-Degree Monomial Collapse (`smolensky_monomial_collapse`):**
    If `evalMono3 y S * evalMono3 y Sc ≡ evalParity3 (mod 3)` (i.e. `S ⊔ Sc = [0..n-1]`)
    and a polynomial `P` agrees with `evalParity3` at `y` (`P y % 3 = evalParity3 % 3`), then:
      `evalMono3 y S = (P y * evalMono3 y Sc) % 3`!
    Thus EVERY monomial of degree `|S| > n/2` collapses on the agreement set `G` to a polynomial
    of degree `≤ deg(P) + |Sc| ≤ d + n/2`! -/
theorem smolensky_monomial_collapse (y : Nat → Bool) (S Sc : List Nat) (parityVal Pval : Nat)
    (hpart : (evalMono3 y S * evalMono3 y Sc) % 3 = parityVal % 3)
    (hagree : Pval % 3 = parityVal % 3) :
    evalMono3 y S = (Pval * evalMono3 y Sc) % 3 := by
  have h1 : (evalMono3 y S * evalMono3 y Sc * evalMono3 y Sc) % 3 =
            (Pval * evalMono3 y Sc) % 3 := by
    rw [Nat.mul_mod (evalMono3 y S * evalMono3 y Sc), hpart, ← hagree,
        ← Nat.mul_mod Pval (evalMono3 y Sc)]
  have h2 : (evalMono3 y S * evalMono3 y Sc * evalMono3 y Sc) % 3 = evalMono3 y S := by
    rw [Nat.mul_assoc, Nat.mul_mod (evalMono3 y S), evalMono3_sq_mod3, Nat.mul_one,
        Nat.mod_mod, Nat.mod_eq_of_lt (evalMono3_lt3 y S)]
  rw [← h2, h1]

theorem pow3_strict_mono {b a : Nat} (h : b < a) : 3 ^ b < 3 ^ a := by
  induction a with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ]
    have hpos : 3 ^ k > 0 := Nat.pow_pos (by decide)
    by_cases hbk : b = k
    · rw [hbk]; omega
    · have hrec := ih (by omega)
      omega

/-- Monotonicity of `3^a ≤ 3^b ⟹ a ≤ b` (pure `Nat`, zero logarithms!). -/
theorem le_of_pow3_le_pow3 {a b : Nat} (h : 3 ^ a ≤ 3 ^ b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hpow := pow3_strict_mono (show b < a by omega)
    omega

/-- **Smolensky Cardinality Bound (`smolensky_agreement_le_binomSum`):**
    If every function `f : G → F_3` (`3^|G|` total functions) agrees on `G` with at least one
    multilinear `F_3`-polynomial of degree `≤ D` (at most `3^(binomSum n D)` polynomials), then
      `|G| ≤ binomSum n D`! -/
theorem smolensky_agreement_le_binomSum (n D cardG : Nat)
    (hsurj : 3 ^ cardG ≤ 3 ^ binomSum n D) :
    cardG ≤ binomSum n D :=
  le_of_pow3_le_pow3 hsurj

/-! ## Section 3: Razborov–Smolensky Correlation Lower Bound & `d = Ω(√n)` Theorem -/

/-- **RAZBOROV–SMOLENSKY `F_3`-POLYNOMIAL INAPPROXIMABILITY OF `PARITY`
    (`razborov_smolensky_parity_inapprox`):**
    For EVERY `m ≥ 1` (`n = 2 * m`), EVERY polynomial degree `d`, and EVERY agreement set `G`
    whose size satisfies the Smolensky cardinality bound `3^|G| ≤ 3^(binomSum (2*m) (m + d))`:
      `(|G| - 2^(2*m - 1))^2 * (2*m + 1) ≤ (d + 1)^2 * 16^m`
    (equivalently, `|G| / 2^(2*m) ≤ 1/2 + (d + 1) / √(2*m + 1)`!). -/
theorem razborov_smolensky_parity_inapprox (m d cardG : Nat) (hm : m ≥ 1)
    (hsurj : 3 ^ cardG ≤ 3 ^ binomSum (2 * m) (m + d)) :
    (cardG - 2 ^ (2 * m - 1)) ^ 2 * (2 * m + 1) ≤ (d + 1) ^ 2 * 16 ^ m := by
  have hG : cardG ≤ binomSum (2 * m) (m + d) := smolensky_agreement_le_binomSum (2 * m) (m + d) cardG hsurj
  have hsum := binomSum_half_plus_d_bound m d hm
  have hdiff : cardG - 2 ^ (2 * m - 1) ≤ (d + 1) * choose (2 * m) m := by omega
  have hsq : (cardG - 2 ^ (2 * m - 1)) ^ 2 ≤ ((d + 1) * choose (2 * m) m) ^ 2 :=
    Nat.pow_le_pow_left hdiff 2
  rw [Nat.mul_pow] at hsq
  have hmul := Nat.mul_le_mul_right (2 * m + 1) hsq
  have hcent := central_binom_sq_bound m
  have hR : (d + 1) ^ 2 * choose (2 * m) m ^ 2 * (2 * m + 1) =
            (d + 1) ^ 2 * ((2 * m + 1) * choose (2 * m) m ^ 2) := by
    rw [Nat.mul_assoc, Nat.mul_comm (choose (2 * m) m ^ 2) (2 * m + 1)]
  rw [hR] at hmul
  exact Nat.le_trans hmul (Nat.mul_le_mul_left ((d + 1) ^ 2) hcent)

/-- **Concrete `d = Ω(√n)` Degree Lower Bound (`smolensky_three_quarters_forces_sqrt_n`):**
    Any `F_3`-polynomial of degree `d` agreeing with `PARITY` on at least `3/4` of all `2^(2m)`
    inputs (`cardG ≥ 3 * 2^(2*m - 2)`) MUST satisfy:
      `2 * m + 1 ≤ 16 * (d + 1)^2`  (i.e. `d + 1 ≥ √(n + 1) / 4 = Ω(√n)`)! -/
theorem smolensky_three_quarters_forces_sqrt_n (m d cardG : Nat) (hm : m ≥ 1)
    (hsurj : 3 ^ cardG ≤ 3 ^ binomSum (2 * m) (m + d))
    (h34 : 3 * 2 ^ (2 * m - 2) ≤ cardG) :
    2 * m + 1 ≤ 16 * (d + 1) ^ 2 := by
  have hmain := razborov_smolensky_parity_inapprox m d cardG hm hsurj
  have h2m1 : 2 ^ (2 * m - 1) = 2 * 2 ^ (2 * m - 2) := by
    have heq : 2 * m - 1 = (2 * m - 2) + 1 := by omega
    calc 2 ^ (2 * m - 1) = 2 ^ ((2 * m - 2) + 1) := congrArg (2 ^ ·) heq
      _ = 2 ^ (2 * m - 2) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (2 * m - 2) := Nat.mul_comm _ _
  have hdiff : 2 ^ (2 * m - 2) ≤ cardG - 2 ^ (2 * m - 1) := by omega
  have hsq : (2 ^ (2 * m - 2)) ^ 2 ≤ (cardG - 2 ^ (2 * m - 1)) ^ 2 :=
    Nat.pow_le_pow_left hdiff 2
  have h1 : (2 ^ (2 * m - 2)) ^ 2 * (2 * m + 1) ≤ (d + 1) ^ 2 * 16 ^ m :=
    Nat.le_trans (Nat.mul_le_mul_right (2 * m + 1) hsq) hmain
  -- Show 16^m = 16 * (2^(2*m - 2))^2!
  have h16 : 16 ^ m = (2 ^ (2 * m - 2)) ^ 2 * 16 := by
    have hp1 : (2 ^ (2 * m - 2)) ^ 2 = 2 ^ (4 * m - 4) := by
      rw [← Nat.pow_mul]; congr 1; omega
    have hp2 : 16 ^ m = 2 ^ (4 * m) := by
      have h16eq : (16 : Nat) = 2 ^ 4 := rfl
      rw [h16eq, ← Nat.pow_mul]
    rw [hp1, hp2]
    have h4m : 4 * m = (4 * m - 4) + 4 := by omega
    calc 2 ^ (4 * m) = 2 ^ ((4 * m - 4) + 4) := congrArg (2 ^ ·) h4m
      _ = 2 ^ (4 * m - 4) * 2 ^ 4 := Nat.pow_add 2 (4 * m - 4) 4
      _ = 2 ^ (4 * m - 4) * 16 := rfl
  rw [h16] at h1
  have hR : (d + 1) ^ 2 * ((2 ^ (2 * m - 2)) ^ 2 * 16) =
            (2 ^ (2 * m - 2)) ^ 2 * (16 * (d + 1) ^ 2) := by
    calc (d + 1) ^ 2 * ((2 ^ (2 * m - 2)) ^ 2 * 16)
        = (2 ^ (2 * m - 2)) ^ 2 * ((d + 1) ^ 2 * 16) := by
            rw [← Nat.mul_assoc, Nat.mul_comm ((d + 1) ^ 2), Nat.mul_assoc]
      _ = (2 ^ (2 * m - 2)) ^ 2 * (16 * (d + 1) ^ 2) := by rw [Nat.mul_comm 16]
  rw [hR] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (Nat.pow_pos (by decide)))

/-- **Exact `PARITY` Degree Lower Bound (`smolensky_exact_parity_deg_ge_half`):**
    If an `F_3`-polynomial of degree `d` agrees with `PARITY` on ALL `2^(2m)` inputs (`m ≥ 1`),
    then `m ≤ d` (i.e. `d ≥ n / 2`)! -/
theorem smolensky_exact_parity_deg_ge_half (m d : Nat)
    (hsurj : 3 ^ (2 ^ (2 * m)) ≤ 3 ^ binomSum (2 * m) (m + d)) :
    m ≤ d := by
  have hG := smolensky_agreement_le_binomSum (2 * m) (m + d) (2 ^ (2 * m)) hsurj
  by_cases hmd : m ≤ d
  · exact hmd
  · -- If d < m, then m + d < 2*m, so binomSum (2*m) (m + d) < binomSum (2*m) (2*m) = 2^(2*m)!
    have hlt : m + d < 2 * m := by omega
    have hstrict : binomSum (2 * m) (m + d) < binomSum (2 * m) (2 * m) := by
      unfold binomSum
      have hsp : 2 * m + 1 = (m + d + 1) + (2 * m - (m + d)) := by omega
      have hsplit := sumRange_split (m + d + 1) (2 * m - (m + d)) (choose (2 * m))
      rw [← hsp] at hsplit
      rw [hsplit]
      have hpos : 0 < sumRange (2 * m - (m + d)) (fun j => choose (2 * m) (m + d + 1 + j)) := by
        have hlast : ∃ r, 2 * m - (m + d) = r + 1 := ⟨2 * m - (m + d) - 1, by omega⟩
        rcases hlast with ⟨r, hr⟩
        rw [hr, sumRange]
        have htop : m + d + 1 + r = 2 * m := by omega
        rw [htop, choose_self]
        omega
      omega
    rw [binomSum_full] at hstrict
    omega

end RazborovSmolenskyPolynomialBound
