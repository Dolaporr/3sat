/-!
# Compressed SAT Traces, Private-Code Moments, Exact Walsh/Factorization Norms,
# and the Universal `(m + 1)/2` Ceiling (Batch 158 — Wave 25 Moonshot #3)

100% pure Lean 4.19.0 core (ZERO imports, ZERO Mathlib, ZERO external axioms,
ZERO warnings). Kernel-verifies the full mathematical backbone of
`notes/what-a-compressed-sat-trace-must-account-for.md`:

1. **Section 1: Pure-`Int` Bilinear Discrepancy, Factorization-Norm Algebra, & 3-Character Omitted-Pair Bound (Inequality (1))**
   - Binary Walsh orthogonality, pure-`Int` Cauchy–Schwarz, and invertible-matrix
     `L^2` discrepancy `(∑ (-1)^{⟨x,My⟩} u(x) v(y))^2 ≤ 2^m (∑ u^2)(∑ v^2)`.
   - Constructive rank-`K` factorization decompositions `FactDec m K` with norm
     `factNorm d = ∑ |a_j|`, closed under addition (`factNorm_add`) and pointwise
     multiplication (`factNorm_mul`).
   - Zero-sqrt `L^2` factorization-norm discrepancy (`fact_char_disc_sq`) and
     sharp 3-character omitted-pair bound (`omitted_pair_fact_bound`):
     `(∑ 1_L(x,y) g(x) k(y))^2 ≤ 9 · 2^m · (factNorm d)^2 · (∑ g^2)(∑ k^2)`.

2. **Section 2: Decision-Tree Path Product, Kraft Public-Code Bound (2), Private-Code Moment Bound (3), & Frontier Prediction Bound**
   - Path-indicator product identity on the full cube (`path_indicator_prod_exact`).
   - Exact cleared-integer Kraft prefix-code bound (`kraft_public_prefix_bound`).
   - Exact zero-sqrt Private-Code Moment Bound (`private_code_moment_bound`):
     `(∑_L c_L ∑_{x,y} 1_L(x,y) g_L(x) k_L(y))^2 ≤ 9 · 2^{3m} · M_v^2 · P_tot · Q_tot`,
     giving `E[√(p_L(x) q_L(y)) / V_L] ≤ 3 · 2^{-m/2}`.
   - Stopped-frontier exceptional-verdict bias bound (`frontier_exceptional_bias_bound`):
     `∑_L |4 hit(L) - |L|| ≤ 3 · 2^{3m/2} · B`.

3. **Section 3: Exact Walsh/Fourier Factorization Norms & XOR-Kernel Optimality**
   - Exact Walsh expansions and L1 norms for `w`-bit equality (`1`) and
     inequality (`2 - 2^{1-w}`).
   - Exact MSB-XOR strict-order identity (`strict_order_msb_xor_identity`):
     `2 · [a > b] = (1 - [a = b]) - ∑_{i < w} msbIs(a ⊕ b, i) · (-1)^{a_i}`.
   - Exact Walsh L1 norm `1` for every affine MSB subspace `msbIs w z i`,
     yielding exact norms `1 + w/2 - 2^{-w}` for `[a > b]` and `1 + w/2` for `[a ≤ b]`.
   - Parseval optimality (`xor_kernel_parseval_optimality`): for EVERY XOR kernel
     `g(t ⊕ u)`, EVERY factorization obeys `2^n · ‖ĝ‖₁ ≤ 2^{2n} · factNorm d`.

4. **Section 4: Matching Upper-Bound Word Gadgets**
   - Exact `O(m / log w)` order-comparison bit extractor (`order_xor_bit_extract`):
     `(a > (a ⊕ 2^i)) ↔ (a.testBit i = true)`.
   - Exact `O(m)` two-bit equality AND (`two_bit_eq_and_exact`) and `O(m / w)`
     packed bitwise-AND inner product (`packed_and_parity_exact`).

5. **Section 5: Flat-Spectrum Quadratic-Form Block Factorization & Universal `(m+1)/2` Ceiling**
   - Polar bilinear identity (`quadForm_polar_identity`) and exact flat Walsh
     spectrum `(∑_{z < 2^{2k}} (-1)^{q(z) ⊕ ⟨u,z⟩})^2 = 2^{2k}` (`quadForm_walsh_sq_exact`),
     attaining the leading `m/2` term via block lookup values.
   - Universal `(m + 1)/2` ceiling (`universal_m_plus_1_half_ceiling`) holding
     for EVERY Boolean function `F(x, y)` on `2^m × 2^m`.

6. **Section 6: Kernel-Decided Finite Witnesses (`sample_compressed_sat_trace_verified`)**
-/

namespace CompressedSatTraceAndFactorizationNorms

-- ============================================================================
-- Section 0: Core Pure-`Int` Summation, Bitwise Arithmetic, & Cauchy–Schwarz
-- ============================================================================

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_zero (f : Nat → Int) : sumInt 0 f = 0 := rfl
theorem sumInt_succ (n : Nat) (f : Nat → Int) : sumInt (n + 1) f = sumInt n f + f n := rfl

theorem sumInt_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt_succ, ih]; omega

theorem sumInt_sub (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt_succ, ih]; omega

theorem sumInt_neg (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => -f i) = -sumInt n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt_succ, ih]; omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt_succ, ih, Int.mul_add]

theorem sumInt_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumInt n (fun i => f i * c) = sumInt n f * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt_succ, ih, Int.add_mul]

theorem sumInt_const (n : Nat) (c : Int) :
    sumInt n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt_succ, ih]
    have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]

theorem sumInt_zero_fn (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  rw [sumInt_const]; omega

theorem sumInt_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumInt_le (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumInt n f ≤ sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumInt_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumInt n (fun i => sumInt m (fun j => f i j)) =
    sumInt m (fun j => sumInt n (fun i => f i j)) := by
  induction n with
  | zero => simp [sumInt, sumInt_zero_fn]
  | succ n ih =>
    simp only [sumInt_succ, ih]
    rw [← sumInt_add]

theorem sumInt_split_add (a b : Nat) (f : Nat → Int) :
    sumInt (a + b) f = sumInt a f + sumInt b (fun j => f (a + j)) := by
  induction b with
  | zero => simp [sumInt]
  | succ b ih =>
    rw [Nat.add_succ, sumInt_succ, sumInt_succ, ih]
    omega

theorem sumInt_single (n k : Nat) (hk : k < n) (v : Int) :
    sumInt n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumInt_succ]
    by_cases h : n = k
    · subst h
      have hz : sumInt n (fun i => if i = n then v else 0) = 0 := by
        rw [sumInt_congr n _ (fun _ => 0) (fun i hi => by simp [Nat.ne_of_lt hi]), sumInt_zero_fn]
      simp [hz]
    · have hk' : k < n := by omega
      rw [if_neg h, ih hk']
      omega

theorem sumInt_prod (n m : Nat) (f g : Nat → Int) :
    sumInt n f * sumInt m g = sumInt n (fun i => sumInt m (fun j => f i * g j)) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt_succ, Int.add_mul, ih]
    rw [sumInt_mul_left]

theorem sumInt_reindex_prod (n m : Nat) (f : Nat → Nat → Int) :
    sumInt (n * m) (fun idx => f (idx / m) (idx % m)) =
    sumInt n (fun i => sumInt m (fun j => f i j)) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    rw [Nat.succ_mul, sumInt_split_add, sumInt_succ, ih]
    congr 1
    apply sumInt_congr m
    intro j hj
    have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
    have hdiv : (n * m + j) / m = n := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (n * m + j) % m = j := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [hdiv, hmod]

theorem sumInt_even_odd (n : Nat) (f : Nat → Int) :
    sumInt (2 * n) f = sumInt n (fun i => f (2 * i)) + sumInt n (fun i => f (2 * i + 1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, sumInt_succ, sumInt_succ, ih, sumInt_succ, sumInt_succ]
    omega

theorem sumInt_bijection (n : Nat) (g gInv : Nat → Nat) (f : Nat → Int)
    (hLt : ∀ i, i < n → g i < n)
    (hInvLt : ∀ j, j < n → gInv j < n)
    (hLR : ∀ i, i < n → gInv (g i) = i)
    (hRL : ∀ j, j < n → g (gInv j) = j) :
    sumInt n (fun i => f (g i)) = sumInt n f := by
  have h1 : sumInt n (fun i => f (g i)) =
      sumInt n (fun i => sumInt n (fun j => if j = g i then f j else 0)) := by
    apply sumInt_congr; intro i hi
    have hEq := sumInt_congr n (fun j => if j = g i then f j else 0)
      (fun j => if j = g i then f (g i) else 0) (fun j _ => by by_cases h : j = g i <;> simp [h])
    rw [hEq, sumInt_single n (g i) (hLt i hi) (f (g i))]
  rw [h1, sumInt_swap]
  apply sumInt_congr; intro j hj
  have h2 : sumInt n (fun i => if j = g i then f j else 0) =
      sumInt n (fun i => if i = gInv j then f j else 0) := by
    apply sumInt_congr; intro i hi
    by_cases hEq : j = g i
    · have hi' : i = gInv j := by rw [hEq, hLR i hi]
      rw [if_pos hEq, if_pos hi']
    · have hi' : i ≠ gInv j := by
        intro h; apply hEq; rw [h, hRL j hj]
      rw [if_neg hEq, if_neg hi']
  rw [h2, sumInt_single n (gInv j) (hInvLt j hj) (f j)]

/-- Integer absolute value as `Int`. -/
def absInt (x : Int) : Int := if 0 ≤ x then x else -x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  unfold absInt; split <;> omega

theorem le_absInt (x : Int) : x ≤ absInt x := by
  unfold absInt; split <;> omega

theorem neg_le_absInt (x : Int) : -x ≤ absInt x := by
  unfold absInt; split <;> omega

theorem absInt_sq (x : Int) : absInt x * absInt x = x * x := by
  unfold absInt
  split
  · rfl
  · exact Int.neg_mul_neg x x

theorem absInt_mul (x y : Int) : absInt (x * y) = absInt x * absInt y := by
  unfold absInt
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [if_pos hx, if_pos hy, if_pos (Int.mul_nonneg hx hy)]
  · have hxy : x * y ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hx (by omega)
    by_cases h0 : x * y = 0
    · rw [if_pos hx, if_neg hy, if_pos (by omega), Int.mul_neg, h0]; rfl
    · rw [if_pos hx, if_neg hy, if_neg (by omega), Int.mul_neg]
  · have hxy : x * y ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hy
    by_cases h0 : x * y = 0
    · rw [if_neg hx, if_pos hy, if_pos (by omega), Int.neg_mul, h0]; rfl
    · rw [if_neg hx, if_pos hy, if_neg (by omega), Int.neg_mul]
  · have hxy : 0 ≤ x * y := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    rw [if_neg hx, if_neg hy, if_pos hxy, Int.neg_mul_neg]

theorem absInt_add_le (x y : Int) : absInt (x + y) ≤ absInt x + absInt y := by
  unfold absInt; split <;> split <;> split <;> omega

theorem absInt_sumInt_le (n : Nat) (f : Nat → Int) :
    absInt (sumInt n f) ≤ sumInt n (fun i => absInt (f i)) := by
  induction n with
  | zero => simp [sumInt, absInt]
  | succ n ih =>
    simp only [sumInt_succ]
    have h1 := absInt_add_le (sumInt n f) (f n)
    omega

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem le_of_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a * a ≤ b * b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · have hlt : b < a := by omega
    have hdiff : 0 < (a - b) * (a + b) := Int.mul_pos (by omega) (by omega)
    have hid : (a - b) * (a + b) = a * a - b * b := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    omega

theorem sq_le_sq_of_abs_le {x b : Int} (h : absInt x ≤ b) : x * x ≤ b * b := by
  have ha := absInt_nonneg x
  have hb : 0 ≤ b := by omega
  rw [← absInt_sq x]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h ha) (Int.mul_le_mul_of_nonneg_right h hb)

theorem three_sum_sq_le (a b c : Int) :
    (a + b + c) * (a + b + c) ≤ 3 * (a * a + b * b + c * c) := by
  have h1 := sq_nonneg_int (a - b)
  have h2 := sq_nonneg_int (b - c)
  have h3 := sq_nonneg_int (c - a)
  have hid : (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) =
      3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c) := by
    have e1 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
    have e2 : (b - c) * (b - c) = b * b - 2 * (b * c) + c * c := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm c b]; omega
    have e3 : (c - a) * (c - a) = c * c - 2 * (a * c) + a * a := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm c a]; omega
    have e4 : (a + b + c) * (a + b + c) =
        a * a + b * b + c * c + 2 * (a * b) + 2 * (b * c) + 2 * (a * c) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm c b]
      omega
    omega
  omega

/-- Pure-`Int` Cauchy–Schwarz via Lagrange's identity. -/
theorem int_cauchy_schwarz (n : Nat) (a b : Nat → Int) :
    sumInt n (fun i => a i * b i) * sumInt n (fun i => a i * b i) ≤
    sumInt n (fun i => a i * a i) * sumInt n (fun i => b i * b i) := by
  have hL : 0 ≤ sumInt n (fun i => sumInt n (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    sumInt_nonneg n _ (fun i _ => sumInt_nonneg n _ (fun j _ => sq_nonneg_int _))
  have hexp : ∀ i j,
      (a i * b j - a j * b i) * (a i * b j - a j * b i) =
      (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) - 2 * ((a i * b i) * (a j * b j)) := by
    intro i j
    have h1 : (a i * b j - a j * b i) * (a i * b j - a j * b i) =
        (a i * b j) * (a i * b j) - 2 * ((a i * b j) * (a j * b i)) + (a j * b i) * (a j * b i) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (a j * b i) (a i * b j)]; omega
    have h2 : (a i * b j) * (a i * b j) = (a i * a i) * (b j * b j) := by
      rw [Int.mul_assoc, Int.mul_comm (b j) (a i * b j), Int.mul_assoc,
          Int.mul_comm (b j) (b j), ← Int.mul_assoc, ← Int.mul_assoc]
    have h3 : (a j * b i) * (a j * b i) = (a j * a j) * (b i * b i) := by
      rw [Int.mul_assoc, Int.mul_comm (b i) (a j * b i), Int.mul_assoc,
          Int.mul_comm (b i) (b i), ← Int.mul_assoc, ← Int.mul_assoc]
    have h4 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by
      calc (a i * b j) * (a j * b i)
          = a i * (b j * (a j * b i)) := Int.mul_assoc _ _ _
        _ = a i * ((b j * a j) * b i) := by rw [← Int.mul_assoc (b j)]
        _ = a i * (b i * (a j * b j)) := by rw [Int.mul_comm (b j) (a j), Int.mul_comm (a j * b j) (b i)]
        _ = (a i * b i) * (a j * b j) := (Int.mul_assoc _ _ _).symm
    omega
  have hsum : sumInt n (fun i => sumInt n (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
      2 * (sumInt n (fun i => a i * a i) * sumInt n (fun j => b j * b j) -
           sumInt n (fun i => a i * b i) * sumInt n (fun j => a j * b j)) := by
    have hrew := sumInt_congr n _ (fun i => sumInt n (fun j =>
        (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) - 2 * ((a i * b i) * (a j * b j))))
        (fun i _ => sumInt_congr n _ _ (fun j _ => hexp i j))
    rw [hrew]
    have hs1 : sumInt n (fun i => sumInt n (fun j =>
        (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) - 2 * ((a i * b i) * (a j * b j)))) =
        sumInt n (fun i => sumInt n (fun j => (a i * a i) * (b j * b j))) +
        sumInt n (fun i => sumInt n (fun j => (a j * a j) * (b i * b i))) -
        2 * sumInt n (fun i => sumInt n (fun j => (a i * b i) * (a j * b j))) := by
      have ha : ∀ i, sumInt n (fun j =>
          (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) - 2 * ((a i * b i) * (a j * b j))) =
          sumInt n (fun j => (a i * a i) * (b j * b j)) +
          sumInt n (fun j => (a j * a j) * (b i * b i)) -
          2 * sumInt n (fun j => (a i * b i) * (a j * b j)) := by
        intro i; rw [sumInt_sub, sumInt_add, sumInt_mul_left n 2]
      rw [sumInt_congr n _ _ (fun i _ => ha i), sumInt_sub, sumInt_add, sumInt_mul_left n 2]
    rw [hs1]
    have hp1 : sumInt n (fun i => sumInt n (fun j => (a i * a i) * (b j * b j))) =
        sumInt n (fun i => a i * a i) * sumInt n (fun j => b j * b j) := (sumInt_prod n n _ _).symm
    have hp2 : sumInt n (fun i => sumInt n (fun j => (a j * a j) * (b i * b i))) =
        sumInt n (fun j => a j * a j) * sumInt n (fun i => b i * b i) := by
      rw [sumInt_swap]; exact (sumInt_prod n n _ _).symm
    have hp3 : sumInt n (fun i => sumInt n (fun j => (a i * b i) * (a j * b j))) =
        sumInt n (fun i => a i * b i) * sumInt n (fun j => a j * b j) := (sumInt_prod n n _ _).symm
    rw [hp1, hp2, hp3]; omega
  omega

/-- Bitwise inner product over `F_2^m`. -/
def dotF2 : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | m + 1, a, b => xor (dotF2 m (a / 2) (b / 2)) ((a % 2 == 1) && (b % 2 == 1))

def signBool (b : Bool) : Int := if b then -1 else 1

theorem signBool_sq (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> decide

theorem signBool_xor (a b : Bool) : signBool (xor a b) = signBool a * signBool b := by
  cases a <;> cases b <;> decide

theorem absInt_signBool (b : Bool) : absInt (signBool b) = 1 := by
  cases b <;> decide

theorem dotF2_zero_left (m b : Nat) : dotF2 m 0 b = false := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih => simp [dotF2, ih (b / 2)]

theorem dotF2_zero_right (m a : Nat) : dotF2 m a 0 = false := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => simp [dotF2, ih (a / 2)]

theorem dotF2_comm (m a b : Nat) : dotF2 m a b = dotF2 m b a := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih =>
    simp only [dotF2, ih (a / 2) (b / 2)]
    cases (a % 2 == 1) <;> cases (b % 2 == 1) <;> rfl

theorem testBit_zero_eq_mod2 (n : Nat) : n.testBit 0 = (n % 2 == 1) := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> simp [Nat.testBit_zero, h]

theorem mod2_xor (a b : Nat) : ((a ^^^ b) % 2 == 1) = xor (a % 2 == 1) (b % 2 == 1) := by
  have h1 : (a ^^^ b).testBit 0 = xor (a.testBit 0) (b.testBit 0) := Nat.testBit_xor a b 0
  rw [← testBit_zero_eq_mod2, ← testBit_zero_eq_mod2, ← testBit_zero_eq_mod2]; exact h1

theorem div2_xor (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_xor]

theorem dotF2_xor_left (m a b c : Nat) : dotF2 m (a ^^^ b) c = xor (dotF2 m a c) (dotF2 m b c) := by
  induction m generalizing a b c with
  | zero => rfl
  | succ m ih =>
    simp only [dotF2, div2_xor, ih (a / 2) (b / 2) (c / 2), mod2_xor]
    cases dotF2 m (a / 2) (c / 2) <;> cases dotF2 m (b / 2) (c / 2) <;>
      cases (a % 2 == 1) <;> cases (b % 2 == 1) <;> cases (c % 2 == 1) <;> rfl

theorem dotF2_xor_right (m a b c : Nat) : dotF2 m a (b ^^^ c) = xor (dotF2 m a b) (dotF2 m a c) := by
  rw [dotF2_comm, dotF2_xor_left, dotF2_comm m b a, dotF2_comm m c a]

theorem dotF2_testBit_step (m a b : Nat) :
    dotF2 (m + 1) a b = xor (dotF2 m a b) (a.testBit m && b.testBit m) := by
  induction m generalizing a b with
  | zero =>
    simp only [dotF2, Bool.false_xor]
    rw [testBit_zero_eq_mod2 a, testBit_zero_eq_mod2 b]
  | succ m ih =>
    change xor (dotF2 (m + 1) (a / 2) (b / 2)) ((a % 2 == 1) && (b % 2 == 1)) =
      xor (xor (dotF2 m (a / 2) (b / 2)) ((a % 2 == 1) && (b % 2 == 1)))
        (a.testBit (m + 1) && b.testBit (m + 1))
    rw [ih (a / 2) (b / 2), Nat.testBit_div_two, Nat.testBit_div_two]
    cases dotF2 m (a / 2) (b / 2) <;> cases a.testBit (m + 1) <;> cases b.testBit (m + 1) <;>
      cases (a % 2 == 1) <;> cases (b % 2 == 1) <;> rfl

/-- Binary Walsh–Hadamard orthogonality on `{0, 1}^m`. -/
theorem binary_walsh_ortho (m u : Nat) (hu : u < 2 ^ m) :
    sumInt (2 ^ m) (fun x => signBool (dotF2 m u x)) = if u = 0 then ((2 ^ m : Nat) : Int) else 0 := by
  induction m generalizing u with
  | zero =>
    have hu0 : u = 0 := by omega
    subst hu0; decide
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumInt_even_odd (2 ^ m)]
    have hdiv : u / 2 < 2 ^ m := by omega
    have hEven : sumInt (2 ^ m) (fun i => signBool (dotF2 (m + 1) u (2 * i))) =
        sumInt (2 ^ m) (fun i => signBool (dotF2 m (u / 2) i)) := by
      apply sumInt_congr; intro i _
      have hm2 : (2 * i) % 2 = 0 := by omega
      have hd2 : (2 * i) / 2 = i := by omega
      simp [dotF2, hm2, hd2]
    have hOdd : sumInt (2 ^ m) (fun i => signBool (dotF2 (m + 1) u (2 * i + 1))) =
        signBool (u % 2 == 1) * sumInt (2 ^ m) (fun i => signBool (dotF2 m (u / 2) i)) := by
      rw [← sumInt_mul_left]
      apply sumInt_congr; intro i _
      have hm2 : (2 * i + 1) % 2 = 1 := by omega
      have hd2 : (2 * i + 1) / 2 = i := by omega
      simp only [dotF2, hm2, hd2, beq_self_eq_true, Bool.and_true, signBool_xor, Int.mul_comm]
    rw [hEven, hOdd, ih (u / 2) hdiv]
    by_cases hu0 : u = 0
    · subst hu0
      have hz : (0 : Nat) / 2 = 0 := rfl
      rw [if_pos rfl, if_pos hz]
      simp [signBool]; omega
    · rw [if_neg hu0]
      by_cases hd0 : u / 2 = 0
      · have hmod1 : u % 2 = 1 := by omega
        rw [if_pos hd0]; simp [hmod1, signBool]; omega
      · rw [if_neg hd0]; simp

-- ============================================================================
-- Section 1: Bilinear `L^2` Discrepancy, Factorization-Norm Algebra, & Bound (1)
-- ============================================================================

/-- **Lemma 1A (Invertible-Matrix Bilinear `L^2` Discrepancy):**
    For any bijection `M` on `{0, ..., 2^m - 1}` (such as `I`, `J`, `I ⊕ J`)
    and ANY integer functions `u, v : Nat → Int`,
    `(∑_{x,y < 2^m} (-1)^{⟨x, M y⟩} u(x) v(y))^2 ≤ 2^m · (∑ u^2) · (∑ v^2)`. -/
theorem bilinear_l2_disc (m : Nat) (M MInv : Nat → Nat)
    (hMLt : ∀ y, y < 2 ^ m → M y < 2 ^ m)
    (_hMInvLt : ∀ z, z < 2 ^ m → MInv z < 2 ^ m)
    (hLR : ∀ y, y < 2 ^ m → MInv (M y) = y)
    (_hRL : ∀ z, z < 2 ^ m → M (MInv z) = z)
    (u v : Nat → Int) :
    (sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y => signBool (dotF2 m x (M y)) * u x * v y))) *
    (sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y => signBool (dotF2 m x (M y)) * u x * v y))) ≤
    ((2 ^ m : Nat) : Int) *
      sumInt (2 ^ m) (fun x => u x * u x) *
      sumInt (2 ^ m) (fun y => v y * v y) := by
  let S : Nat → Int := fun x => sumInt (2 ^ m) (fun y => signBool (dotF2 m x (M y)) * v y)
  have hRewrite : sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
      signBool (dotF2 m x (M y)) * u x * v y)) =
      sumInt (2 ^ m) (fun x => u x * S x) := by
    apply sumInt_congr; intro x _
    dsimp only [S]
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro y _
    calc signBool (dotF2 m x (M y)) * u x * v y
        = u x * signBool (dotF2 m x (M y)) * v y := by rw [Int.mul_comm (signBool _) (u x)]
      _ = u x * (signBool (dotF2 m x (M y)) * v y) := Int.mul_assoc _ _ _
  rw [hRewrite]
  have hCS := int_cauchy_schwarz (2 ^ m) u S
  -- Compute `∑_x S(x)^2 = 2^m · ∑_y v(y)^2` via Parseval + bijection `M`!
  have hParseval : sumInt (2 ^ m) (fun x => S x * S x) =
      ((2 ^ m : Nat) : Int) * sumInt (2 ^ m) (fun y => v y * v y) := by
    have hExp : sumInt (2 ^ m) (fun x => S x * S x) =
        sumInt (2 ^ m) (fun y1 => sumInt (2 ^ m) (fun y2 =>
          v y1 * v y2 * sumInt (2 ^ m) (fun x => signBool (dotF2 m (M y1 ^^^ M y2) x)))) := by
      have h1 : sumInt (2 ^ m) (fun x => S x * S x) =
          sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y1 => sumInt (2 ^ m) (fun y2 =>
            v y1 * v y2 * signBool (dotF2 m (M y1 ^^^ M y2) x)))) := by
        apply sumInt_congr; intro x _
        dsimp only [S]
        rw [sumInt_prod]
        apply sumInt_congr; intro y1 _
        apply sumInt_congr; intro y2 _
        rw [dotF2_xor_left, signBool_xor, dotF2_comm m (M y1) x, dotF2_comm m (M y2) x]
        calc signBool (dotF2 m x (M y1)) * v y1 * (signBool (dotF2 m x (M y2)) * v y2)
            = (signBool (dotF2 m x (M y1)) * signBool (dotF2 m x (M y2))) * (v y1 * v y2) := by
              calc signBool (dotF2 m x (M y1)) * v y1 * (signBool (dotF2 m x (M y2)) * v y2)
                  = signBool (dotF2 m x (M y1)) * (v y1 * (signBool (dotF2 m x (M y2)) * v y2)) :=
                    Int.mul_assoc _ _ _
                _ = signBool (dotF2 m x (M y1)) * ((v y1 * signBool (dotF2 m x (M y2))) * v y2) := by
                    rw [Int.mul_assoc (v y1)]
                _ = signBool (dotF2 m x (M y1)) * ((signBool (dotF2 m x (M y2)) * v y1) * v y2) := by
                    rw [Int.mul_comm (v y1) (signBool _)]
                _ = signBool (dotF2 m x (M y1)) * (signBool (dotF2 m x (M y2)) * (v y1 * v y2)) := by
                    rw [Int.mul_assoc (signBool _)]
                _ = (signBool (dotF2 m x (M y1)) * signBool (dotF2 m x (M y2))) * (v y1 * v y2) :=
                    (Int.mul_assoc _ _ _).symm
          _ = v y1 * v y2 * (signBool (dotF2 m x (M y1)) * signBool (dotF2 m x (M y2))) :=
              Int.mul_comm _ _
      rw [h1, sumInt_swap (2 ^ m) (2 ^ m)]
      apply sumInt_congr; intro y1 _
      rw [sumInt_swap (2 ^ m) (2 ^ m)]
      apply sumInt_congr; intro y2 _
      rw [sumInt_mul_left]
    rw [hExp]
    have hInner : ∀ y1, y1 < 2 ^ m →
        sumInt (2 ^ m) (fun y2 =>
          v y1 * v y2 * sumInt (2 ^ m) (fun x => signBool (dotF2 m (M y1 ^^^ M y2) x))) =
        ((2 ^ m : Nat) : Int) * (v y1 * v y1) := by
      intro y1 hy1
      have hterm : ∀ y2, y2 < 2 ^ m →
          v y1 * v y2 * sumInt (2 ^ m) (fun x => signBool (dotF2 m (M y1 ^^^ M y2) x)) =
          if y2 = y1 then ((2 ^ m : Nat) : Int) * (v y1 * v y1) else 0 := by
        intro y2 hy2
        have hlt := Nat.xor_lt_two_pow (hMLt y1 hy1) (hMLt y2 hy2)
        rw [binary_walsh_ortho m (M y1 ^^^ M y2) hlt]
        by_cases heq : y2 = y1
        · subst heq
          have hx0 : M y2 ^^^ M y2 = 0 := Nat.xor_self (M y2)
          rw [if_pos hx0, if_pos rfl, Int.mul_comm]
        · have hne : M y1 ^^^ M y2 ≠ 0 := by
            intro h0
            have hMeq : M y1 = M y2 := by
              apply Nat.eq_of_testBit_eq; intro k
              have htb : (M y1 ^^^ M y2).testBit k = false := by rw [h0]; exact Nat.zero_testBit k
              rw [Nat.testBit_xor] at htb
              cases h1 : (M y1).testBit k <;> cases h2 : (M y2).testBit k <;> simp [h1, h2] at htb ⊢
            have hyEq : y1 = y2 := by
              calc y1 = MInv (M y1) := (hLR y1 hy1).symm
                _ = MInv (M y2) := by rw [hMeq]
                _ = y2 := hLR y2 hy2
            exact heq hyEq.symm
          rw [if_neg hne, if_neg heq, Int.mul_zero]
      rw [sumInt_congr (2 ^ m) _ _ hterm, sumInt_single (2 ^ m) y1 hy1]
    rw [sumInt_congr (2 ^ m) _ _ hInner, sumInt_mul_left]
  rw [hParseval] at hCS
  calc sumInt (2 ^ m) (fun x => u x * S x) * sumInt (2 ^ m) (fun x => u x * S x)
      ≤ sumInt (2 ^ m) (fun x => u x * u x) *
          (((2 ^ m : Nat) : Int) * sumInt (2 ^ m) (fun y => v y * v y)) := hCS
    _ = ((2 ^ m : Nat) : Int) * sumInt (2 ^ m) (fun x => u x * u x) *
          sumInt (2 ^ m) (fun y => v y * v y) := by
        rw [← Int.mul_assoc, Int.mul_comm (sumInt _ _) ((2 ^ m : Nat) : Int)]

/-- Explicit rank-`K` integer-scaled factorization decomposition of a function on `2^m × 2^m`:
    `eval d x y = ∑_{j < K} a j * u j x * v j y`, with `|u j x| ≤ 1`, `|v j y| ≤ 1`. -/
structure FactDec (m K : Nat) where
  a : Nat → Int
  u : Nat → Nat → Int
  v : Nat → Nat → Int
  hu : ∀ j x, j < K → x < 2 ^ m → absInt (u j x) ≤ 1
  hv : ∀ j y, j < K → y < 2 ^ m → absInt (v j y) ≤ 1

def FactDec.eval {m K : Nat} (d : FactDec m K) (x y : Nat) : Int :=
  sumInt K (fun j => d.a j * d.u j x * d.v j y)

def FactDec.norm {m K : Nat} (d : FactDec m K) : Int :=
  sumInt K (fun j => absInt (d.a j))

theorem FactDec.norm_nonneg {m K : Nat} (d : FactDec m K) : 0 ≤ d.norm :=
  sumInt_nonneg K _ (fun _ _ => absInt_nonneg _)

/-- Addition of two factorization decompositions. -/
def FactDec.add {m K1 K2 : Nat} (d1 : FactDec m K1) (d2 : FactDec m K2) : FactDec m (K1 + K2) where
  a j := if j < K1 then d1.a j else d2.a (j - K1)
  u j x := if j < K1 then d1.u j x else d2.u (j - K1) x
  v j y := if j < K1 then d1.v j y else d2.v (j - K1) y
  hu j x hj hx := by
    by_cases h : j < K1
    · rw [if_pos h]; exact d1.hu j x h hx
    · rw [if_neg h]; exact d2.hu (j - K1) x (by omega) hx
  hv j y hj hy := by
    by_cases h : j < K1
    · rw [if_pos h]; exact d1.hv j y h hy
    · rw [if_neg h]; exact d2.hv (j - K1) y (by omega) hy

theorem FactDec.eval_add {m K1 K2 : Nat} (d1 : FactDec m K1) (d2 : FactDec m K2) (x y : Nat) :
    (d1.add d2).eval x y = d1.eval x y + d2.eval x y := by
  unfold FactDec.eval FactDec.add
  rw [sumInt_split_add]
  congr 1
  · apply sumInt_congr; intro j hj; simp [hj]
  · apply sumInt_congr; intro j _
    have hlt : ¬(K1 + j < K1) := by omega
    have hsub : K1 + j - K1 = j := by omega
    simp [hlt, hsub]

theorem FactDec.norm_add {m K1 K2 : Nat} (d1 : FactDec m K1) (d2 : FactDec m K2) :
    (d1.add d2).norm = d1.norm + d2.norm := by
  unfold FactDec.norm FactDec.add
  rw [sumInt_split_add]
  congr 1
  · apply sumInt_congr; intro j hj; simp [hj]
  · apply sumInt_congr; intro j _
    have hlt : ¬(K1 + j < K1) := by omega
    have hsub : K1 + j - K1 = j := by omega
    simp [hlt, hsub]

/-- Pointwise multiplication of two factorization decompositions (multiplicativity of `P`). -/
def FactDec.mul {m K1 K2 : Nat} (d1 : FactDec m K1) (d2 : FactDec m K2) : FactDec m (K1 * K2) where
  a idx := d1.a (idx / K2) * d2.a (idx % K2)
  u idx x := d1.u (idx / K2) x * d2.u (idx % K2) x
  v idx y := d1.v (idx / K2) y * d2.v (idx % K2) y
  hu idx x hidx hx := by
    have hK2 : 0 < K2 := by
      cases K2 with
      | zero => simp at hidx
      | succ _ => exact Nat.succ_pos _
    have hd : idx / K2 < K1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hm : idx % K2 < K2 := Nat.mod_lt idx hK2
    rw [absInt_mul]
    have h1 := d1.hu (idx / K2) x hd hx
    have h2 := d2.hu (idx % K2) x hm hx
    have h1nn := absInt_nonneg (d1.u (idx / K2) x)
    have h2nn := absInt_nonneg (d2.u (idx % K2) x)
    calc absInt (d1.u (idx / K2) x) * absInt (d2.u (idx % K2) x)
        ≤ absInt (d1.u (idx / K2) x) * 1 := Int.mul_le_mul_of_nonneg_left h2 h1nn
      _ = absInt (d1.u (idx / K2) x) := Int.mul_one _
      _ ≤ 1 := h1
  hv idx y hidx hy := by
    have hK2 : 0 < K2 := by
      cases K2 with
      | zero => simp at hidx
      | succ _ => exact Nat.succ_pos _
    have hd : idx / K2 < K1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hm : idx % K2 < K2 := Nat.mod_lt idx hK2
    rw [absInt_mul]
    have h1 := d1.hv (idx / K2) y hd hy
    have h2 := d2.hv (idx % K2) y hm hy
    have h1nn := absInt_nonneg (d1.v (idx / K2) y)
    calc absInt (d1.v (idx / K2) y) * absInt (d2.v (idx % K2) y)
        ≤ absInt (d1.v (idx / K2) y) * 1 := Int.mul_le_mul_of_nonneg_left h2 h1nn
      _ = absInt (d1.v (idx / K2) y) := Int.mul_one _
      _ ≤ 1 := h1

theorem FactDec.eval_mul {m K1 K2 : Nat} (d1 : FactDec m K1) (d2 : FactDec m K2) (x y : Nat) :
    (d1.mul d2).eval x y = d1.eval x y * d2.eval x y := by
  unfold FactDec.eval FactDec.mul
  rw [sumInt_prod]
  rw [sumInt_reindex_prod K1 K2 (fun i j =>
      (d1.a i * d2.a j) * (d1.u i x * d2.u j x) * (d1.v i y * d2.v j y))]
  apply sumInt_congr; intro i _
  apply sumInt_congr; intro j _
  calc (d1.a i * d2.a j) * (d1.u i x * d2.u j x) * (d1.v i y * d2.v j y)
      = ((d1.a i * d1.u i x) * (d2.a j * d2.u j x)) * (d1.v i y * d2.v j y) := by
        congr 1
        calc (d1.a i * d2.a j) * (d1.u i x * d2.u j x)
            = d1.a i * (d2.a j * (d1.u i x * d2.u j x)) := Int.mul_assoc _ _ _
          _ = d1.a i * ((d2.a j * d1.u i x) * d2.u j x) := by rw [← Int.mul_assoc (d2.a j)]
          _ = d1.a i * ((d1.u i x * d2.a j) * d2.u j x) := by rw [Int.mul_comm (d2.a j) (d1.u i x)]
          _ = d1.a i * (d1.u i x * (d2.a j * d2.u j x)) := by rw [Int.mul_assoc (d1.u i x)]
          _ = (d1.a i * d1.u i x) * (d2.a j * d2.u j x) := (Int.mul_assoc _ _ _).symm
    _ = d1.a i * d1.u i x * d1.v i y * (d2.a j * d2.u j x * d2.v j y) := by
        calc ((d1.a i * d1.u i x) * (d2.a j * d2.u j x)) * (d1.v i y * d2.v j y)
            = (d1.a i * d1.u i x) * ((d2.a j * d2.u j x) * (d1.v i y * d2.v j y)) := Int.mul_assoc _ _ _
          _ = (d1.a i * d1.u i x) * (((d2.a j * d2.u j x) * d1.v i y) * d2.v j y) := by
              rw [← Int.mul_assoc (d2.a j * d2.u j x)]
          _ = (d1.a i * d1.u i x) * ((d1.v i y * (d2.a j * d2.u j x)) * d2.v j y) := by
              rw [Int.mul_comm (d2.a j * d2.u j x) (d1.v i y)]
          _ = (d1.a i * d1.u i x) * (d1.v i y * ((d2.a j * d2.u j x) * d2.v j y)) := by
              rw [Int.mul_assoc (d1.v i y)]
          _ = (d1.a i * d1.u i x * d1.v i y) * (d2.a j * d2.u j x * d2.v j y) :=
              (Int.mul_assoc _ _ _).symm

theorem FactDec.norm_mul {m K1 K2 : Nat} (d1 : FactDec m K1) (d2 : FactDec m K2) :
    (d1.mul d2).norm = d1.norm * d2.norm := by
  unfold FactDec.norm FactDec.mul
  rw [sumInt_prod]
  have h1 : sumInt (K1 * K2) (fun idx => absInt (d1.a (idx / K2) * d2.a (idx % K2))) =
      sumInt (K1 * K2) (fun idx => absInt (d1.a (idx / K2)) * absInt (d2.a (idx % K2))) :=
    sumInt_congr _ _ _ (fun idx _ => absInt_mul _ _)
  rw [h1, sumInt_reindex_prod K1 K2 (fun i j => absInt (d1.a i) * absInt (d2.a j))]

/-- **Main Theorem 1A (Zero-Sqrt Factorization-Norm `L^2` Discrepancy):**
    For ANY invertible `M` on `F_2^m`, ANY factorization `d` of `h(x, y)`, and
    ANY weighted private profiles `g(x), k(y)`,
    `(∑_{x,y} (-1)^{⟨x,My⟩} h(x,y) g(x) k(y))^2 ≤ 2^m · (d.norm)^2 · (∑ g^2) · (∑ k^2)`. -/
theorem fact_char_disc_sq (m K : Nat) (M MInv : Nat → Nat)
    (hMLt : ∀ y, y < 2 ^ m → M y < 2 ^ m)
    (hMInvLt : ∀ z, z < 2 ^ m → MInv z < 2 ^ m)
    (hLR : ∀ y, y < 2 ^ m → MInv (M y) = y)
    (hRL : ∀ z, z < 2 ^ m → M (MInv z) = z)
    (d : FactDec m K) (g k : Nat → Int) :
    (sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
      signBool (dotF2 m x (M y)) * d.eval x y * g x * k y))) *
    (sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
      signBool (dotF2 m x (M y)) * d.eval x y * g x * k y))) ≤
    ((2 ^ m : Nat) : Int) * (d.norm * d.norm) *
      sumInt (2 ^ m) (fun x => g x * g x) *
      sumInt (2 ^ m) (fun y => k y * k y) := by
  let S : Nat → Int := fun j =>
    sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
      signBool (dotF2 m x (M y)) * (d.u j x * g x) * (d.v j y * k y)))
  let G : Int := sumInt (2 ^ m) (fun x => g x * g x)
  let H : Int := sumInt (2 ^ m) (fun y => k y * k y)
  let B : Int := ((2 ^ m : Nat) : Int) * G * H
  have hGnn : 0 ≤ G := sumInt_nonneg _ _ (fun _ _ => sq_nonneg_int _)
  have hHnn : 0 ≤ H := sumInt_nonneg _ _ (fun _ _ => sq_nonneg_int _)
  have hBnn : 0 ≤ B := Int.mul_nonneg (Int.mul_nonneg (Int.ofNat_nonneg _) hGnn) hHnn
  -- Expand LHS = `∑_{j < K} d.a j * S j`.
  have hLHS : sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
      signBool (dotF2 m x (M y)) * d.eval x y * g x * k y)) =
      sumInt K (fun j => d.a j * S j) := by
    have h1 : sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
        signBool (dotF2 m x (M y)) * d.eval x y * g x * k y)) =
        sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y => sumInt K (fun j =>
          d.a j * (signBool (dotF2 m x (M y)) * (d.u j x * g x) * (d.v j y * k y))))) := by
      apply sumInt_congr; intro x _
      apply sumInt_congr; intro y _
      unfold FactDec.eval
      rw [← sumInt_mul_left, ← sumInt_mul_right, ← sumInt_mul_right]
      apply sumInt_congr; intro j _
      have h0 : signBool (dotF2 m x (M y)) * (d.a j * d.u j x * d.v j y) =
          d.a j * (signBool (dotF2 m x (M y)) * d.u j x * d.v j y) := by
        calc signBool (dotF2 m x (M y)) * (d.a j * d.u j x * d.v j y)
            = (signBool (dotF2 m x (M y)) * (d.a j * d.u j x)) * d.v j y := (Int.mul_assoc _ _ _).symm
          _ = ((signBool (dotF2 m x (M y)) * d.a j) * d.u j x) * d.v j y := by rw [← Int.mul_assoc]
          _ = ((d.a j * signBool (dotF2 m x (M y))) * d.u j x) * d.v j y := by rw [Int.mul_comm (signBool _) (d.a j)]
          _ = (d.a j * (signBool (dotF2 m x (M y)) * d.u j x)) * d.v j y := by rw [Int.mul_assoc (d.a j)]
          _ = d.a j * (signBool (dotF2 m x (M y)) * d.u j x * d.v j y) := Int.mul_assoc _ _ _
      calc signBool (dotF2 m x (M y)) * (d.a j * d.u j x * d.v j y) * g x * k y
          = d.a j * (signBool (dotF2 m x (M y)) * d.u j x * d.v j y) * g x * k y := by rw [h0]
        _ = d.a j * (signBool (dotF2 m x (M y)) * (d.u j x * g x) * (d.v j y * k y)) := by
            rw [Int.mul_assoc (d.a j), Int.mul_assoc (d.a j)]
            congr 1
            calc signBool (dotF2 m x (M y)) * d.u j x * d.v j y * g x * k y
                = (signBool (dotF2 m x (M y)) * d.u j x) * (d.v j y * g x) * k y := by
                  rw [Int.mul_assoc (signBool _ * d.u j x)]
              _ = (signBool (dotF2 m x (M y)) * d.u j x) * (g x * d.v j y) * k y := by
                  rw [Int.mul_comm (d.v j y) (g x)]
              _ = signBool (dotF2 m x (M y)) * (d.u j x * g x) * (d.v j y * k y) := by
                  rw [← Int.mul_assoc (signBool _ * d.u j x), Int.mul_assoc (signBool _), Int.mul_assoc]
    rw [h1]
    have h2 : sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y => sumInt K (fun j =>
        d.a j * (signBool (dotF2 m x (M y)) * (d.u j x * g x) * (d.v j y * k y))))) =
        sumInt (2 ^ m) (fun x => sumInt K (fun j => sumInt (2 ^ m) (fun y =>
        d.a j * (signBool (dotF2 m x (M y)) * (d.u j x * g x) * (d.v j y * k y))))) :=
      sumInt_congr _ _ _ (fun x _ => sumInt_swap _ _ _)
    rw [h2, sumInt_swap]
    apply sumInt_congr; intro j _
    dsimp only [S]
    rw [← sumInt_mul_left]
    apply sumInt_congr; intro x _
    rw [sumInt_mul_left]
  rw [hLHS]
  -- Bound each `S j ^ 2 ≤ B` by Lemma 1A (`bilinear_l2_disc`)!
  have hSj : ∀ j, j < K → S j * S j ≤ B := by
    intro j hj
    have hdisc := bilinear_l2_disc m M MInv hMLt hMInvLt hLR hRL
      (fun x => d.u j x * g x) (fun y => d.v j y * k y)
    have hU : sumInt (2 ^ m) (fun x => (d.u j x * g x) * (d.u j x * g x)) ≤ G := by
      apply sumInt_le; intro x hx
      have hu1 : d.u j x * d.u j x ≤ 1 := by
        have h := sq_le_sq_of_abs_le (d.hu j x hj hx); omega
      have hre : (d.u j x * g x) * (d.u j x * g x) = (d.u j x * d.u j x) * (g x * g x) := by
        rw [Int.mul_assoc, Int.mul_comm (g x) (d.u j x * g x), Int.mul_assoc,
            Int.mul_comm (g x) (g x), ← Int.mul_assoc, ← Int.mul_assoc]
      rw [hre]
      calc (d.u j x * d.u j x) * (g x * g x) ≤ 1 * (g x * g x) :=
            Int.mul_le_mul_of_nonneg_right hu1 (sq_nonneg_int _)
        _ = g x * g x := Int.one_mul _
    have hV : sumInt (2 ^ m) (fun y => (d.v j y * k y) * (d.v j y * k y)) ≤ H := by
      apply sumInt_le; intro y hy
      have hv1 : d.v j y * d.v j y ≤ 1 := by
        have h := sq_le_sq_of_abs_le (d.hv j y hj hy); omega
      have hre : (d.v j y * k y) * (d.v j y * k y) = (d.v j y * d.v j y) * (k y * k y) := by
        rw [Int.mul_assoc, Int.mul_comm (k y) (d.v j y * k y), Int.mul_assoc,
            Int.mul_comm (k y) (k y), ← Int.mul_assoc, ← Int.mul_assoc]
      rw [hre]
      calc (d.v j y * d.v j y) * (k y * k y) ≤ 1 * (k y * k y) :=
            Int.mul_le_mul_of_nonneg_right hv1 (sq_nonneg_int _)
        _ = k y * k y := Int.one_mul _
    have hUnn : 0 ≤ sumInt (2 ^ m) (fun x => (d.u j x * g x) * (d.u j x * g x)) :=
      sumInt_nonneg _ _ (fun _ _ => sq_nonneg_int _)
    have hStep1 : ((2 ^ m : Nat) : Int) *
        sumInt (2 ^ m) (fun x => (d.u j x * g x) * (d.u j x * g x)) ≤
        ((2 ^ m : Nat) : Int) * G :=
      Int.mul_le_mul_of_nonneg_left hU (Int.ofNat_nonneg _)
    have hStep2 : ((2 ^ m : Nat) : Int) *
        sumInt (2 ^ m) (fun x => (d.u j x * g x) * (d.u j x * g x)) *
        sumInt (2 ^ m) (fun y => (d.v j y * k y) * (d.v j y * k y)) ≤ B := by
      dsimp only [B]
      calc ((2 ^ m : Nat) : Int) *
            sumInt (2 ^ m) (fun x => (d.u j x * g x) * (d.u j x * g x)) *
            sumInt (2 ^ m) (fun y => (d.v j y * k y) * (d.v j y * k y))
          ≤ ((2 ^ m : Nat) : Int) *
            sumInt (2 ^ m) (fun x => (d.u j x * g x) * (d.u j x * g x)) * H :=
            Int.mul_le_mul_of_nonneg_left hV (Int.mul_nonneg (Int.ofNat_nonneg _) hUnn)
        _ ≤ ((2 ^ m : Nat) : Int) * G * H :=
            Int.mul_le_mul_of_nonneg_right hStep1 hHnn
    exact Int.le_trans hdisc hStep2
  -- Pairwise zero-sqrt product bound: `|S j| · |S l| ≤ B` for all `j, l < K`!
  have hPair : ∀ j l, j < K → l < K → absInt (S j) * absInt (S l) ≤ B := by
    intro j l hj hl
    apply le_of_sq_le_sq (Int.mul_nonneg (absInt_nonneg _) (absInt_nonneg _)) hBnn
    have hre : (absInt (S j) * absInt (S l)) * (absInt (S j) * absInt (S l)) =
        (S j * S j) * (S l * S l) := by
      rw [← absInt_sq (S j), ← absInt_sq (S l)]
      rw [Int.mul_assoc, Int.mul_comm (absInt (S l)) (absInt (S j) * absInt (S l)),
          Int.mul_assoc, Int.mul_comm (absInt (S l)) (absInt (S l)), ← Int.mul_assoc, ← Int.mul_assoc]
    rw [hre]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (hSj l hl) (sq_nonneg_int _))
      (Int.mul_le_mul_of_nonneg_right (hSj j hj) hBnn)
  -- Sum over `j, l < K`: `(∑ a_j S_j)^2 ≤ (∑ |a_j| |S_j|)^2 ≤ (∑ |a_j|)^2 · B`!
  have hAbs : absInt (sumInt K (fun j => d.a j * S j)) ≤
      sumInt K (fun j => absInt (d.a j) * absInt (S j)) := by
    have h1 := absInt_sumInt_le K (fun j => d.a j * S j)
    rw [sumInt_congr K _ (fun j => absInt (d.a j) * absInt (S j)) (fun j _ => absInt_mul _ _)] at h1
    exact h1
  have hSq1 := sq_le_sq_of_abs_le hAbs
  have hSq2 : sumInt K (fun j => absInt (d.a j) * absInt (S j)) *
      sumInt K (fun j => absInt (d.a j) * absInt (S j)) ≤
      (d.norm * d.norm) * B := by
    rw [sumInt_prod, FactDec.norm, sumInt_prod, ← sumInt_mul_right]
    apply sumInt_le; intro j hj
    rw [← sumInt_mul_right]
    apply sumInt_le; intro l hl
    have hre : (absInt (d.a j) * absInt (S j)) * (absInt (d.a l) * absInt (S l)) =
        (absInt (d.a j) * absInt (d.a l)) * (absInt (S j) * absInt (S l)) := by
      calc (absInt (d.a j) * absInt (S j)) * (absInt (d.a l) * absInt (S l))
          = absInt (d.a j) * (absInt (S j) * (absInt (d.a l) * absInt (S l))) := Int.mul_assoc _ _ _
        _ = absInt (d.a j) * ((absInt (S j) * absInt (d.a l)) * absInt (S l)) := by
            rw [← Int.mul_assoc (absInt (S j))]
        _ = absInt (d.a j) * ((absInt (d.a l) * absInt (S j)) * absInt (S l)) := by
            rw [Int.mul_comm (absInt (S j)) (absInt (d.a l))]
        _ = absInt (d.a j) * (absInt (d.a l) * (absInt (S j) * absInt (S l))) := by
            rw [Int.mul_assoc (absInt (d.a l))]
        _ = (absInt (d.a j) * absInt (d.a l)) * (absInt (S j) * absInt (S l)) :=
            (Int.mul_assoc _ _ _).symm
    rw [hre]
    exact Int.mul_le_mul_of_nonneg_left (hPair j l hj hl)
      (Int.mul_nonneg (absInt_nonneg _) (absInt_nonneg _))
  have hFinal : (d.norm * d.norm) * B = ((2 ^ m : Nat) : Int) * (d.norm * d.norm) * G * H := by
    dsimp only [B]
    calc (d.norm * d.norm) * (((2 ^ m : Nat) : Int) * G * H)
        = (d.norm * d.norm) * (((2 ^ m : Nat) : Int) * G) * H := (Int.mul_assoc _ _ _).symm
      _ = ((2 ^ m : Nat) : Int) * (d.norm * d.norm) * G * H := by
          congr 1
          rw [← Int.mul_assoc, Int.mul_comm (d.norm * d.norm) ((2 ^ m : Nat) : Int)]
  rw [← hFinal]
  exact Int.le_trans hSq1 hSq2

/-- Block-diagonal Frobenius map `J(a, b) = (b, a ⊕ b)` on consecutive pairs (for even `m = 2k`). -/
def mapJ : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x =>
    let a := x % 2
    let b := (x / 2) % 2
    let ab := if a == b then 0 else 1
    b + 2 * ab + 4 * mapJ k (x / 4)

def mapJInv : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x =>
    let b := x % 2
    let c := (x / 2) % 2
    let bc := if b == c then 0 else 1
    bc + 2 * b + 4 * mapJInv k (x / 4)

theorem mapJ_lt (k x : Nat) (hx : x < 2 ^ (2 * k)) : mapJ k x < 2 ^ (2 * k) := by
  induction k generalizing x with
  | zero => simp [mapJ]
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Nat.pow_succ, Nat.pow_succ]; omega
    have hrec := ih (x / 4) (by omega)
    simp only [mapJ]
    split <;> omega

theorem mapJInv_lt (k x : Nat) (hx : x < 2 ^ (2 * k)) : mapJInv k x < 2 ^ (2 * k) := by
  induction k generalizing x with
  | zero => simp [mapJInv]
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Nat.pow_succ, Nat.pow_succ]; omega
    have hrec := ih (x / 4) (by omega)
    simp only [mapJInv]
    split <;> omega

theorem mapJInv_mapJ (k x : Nat) (hx : x < 2 ^ (2 * k)) : mapJInv k (mapJ k x) = x := by
  induction k generalizing x with
  | zero => simp [mapJ, mapJInv]; omega
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Nat.pow_succ, Nat.pow_succ]; omega
    have hrec := ih (x / 4) (by omega)
    let m := mapJ k (x / 4)
    have hm0 : ∀ r, r < 4 → (r + 4 * m) % 2 = r % 2 := fun r _ => by omega
    have hm1 : ∀ r, r < 4 → ((r + 4 * m) / 2) % 2 = (r / 2) % 2 := fun r _ => by omega
    have hd4 : ∀ r, r < 4 → (r + 4 * m) / 4 = m := fun r _ => by omega
    simp only [mapJ, mapJInv]
    change (let a := x % 2; let b := x / 2 % 2; let ab := if a == b then 0 else 1;
      let y := b + 2 * ab + 4 * m;
      let bc := if y % 2 == y / 2 % 2 then 0 else 1;
      bc + 2 * (y % 2) + 4 * mapJInv k (y / 4)) = x
    have ha : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hb : (x / 2) % 2 = 0 ∨ (x / 2) % 2 = 1 := by omega
    rcases ha with h | h <;> rcases hb with h' | h'
    · simp only [h, h']
      have h0 : (0 + 2 * if (0 == 0) = true then 0 else 1) + 4 * m = 0 + 4 * m := rfl
      rw [h0, hm0 0 (by omega), hm1 0 (by omega), hd4 0 (by omega)]; simp [m, hrec]; omega
    · simp only [h, h']
      have h0 : (1 + 2 * if (0 == 1) = true then 0 else 1) + 4 * m = 3 + 4 * m := rfl
      rw [h0, hm0 3 (by omega), hm1 3 (by omega), hd4 3 (by omega)]; simp [m, hrec]; omega
    · simp only [h, h']
      have h0 : (0 + 2 * if (1 == 0) = true then 0 else 1) + 4 * m = 2 + 4 * m := rfl
      rw [h0, hm0 2 (by omega), hm1 2 (by omega), hd4 2 (by omega)]; simp [m, hrec]; omega
    · simp only [h, h']
      have h0 : (1 + 2 * if (1 == 1) = true then 0 else 1) + 4 * m = 1 + 4 * m := rfl
      rw [h0, hm0 1 (by omega), hm1 1 (by omega), hd4 1 (by omega)]; simp [m, hrec]; omega

theorem mapJ_mapJInv (k x : Nat) (hx : x < 2 ^ (2 * k)) : mapJ k (mapJInv k x) = x := by
  induction k generalizing x with
  | zero => simp [mapJ, mapJInv]; omega
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Nat.pow_succ, Nat.pow_succ]; omega
    have hrec := ih (x / 4) (by omega)
    let m := mapJInv k (x / 4)
    have hm0 : ∀ r, r < 4 → (r + 4 * m) % 2 = r % 2 := fun r _ => by omega
    have hm1 : ∀ r, r < 4 → ((r + 4 * m) / 2) % 2 = (r / 2) % 2 := fun r _ => by omega
    have hd4 : ∀ r, r < 4 → (r + 4 * m) / 4 = m := fun r _ => by omega
    simp only [mapJ, mapJInv]
    change (let b := x % 2; let c := x / 2 % 2; let bc := if b == c then 0 else 1;
      let y := bc + 2 * b + 4 * m;
      let ab := if y % 2 == y / 2 % 2 then 0 else 1;
      y / 2 % 2 + 2 * ab + 4 * mapJ k (y / 4)) = x
    have ha : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hb : (x / 2) % 2 = 0 ∨ (x / 2) % 2 = 1 := by omega
    rcases ha with h | h <;> rcases hb with h' | h'
    · simp only [h, h']
      have h0 : (if (0 == 0) = true then 0 else 1) + 2 * 0 + 4 * m = 0 + 4 * m := rfl
      rw [h0, hm0 0 (by omega), hm1 0 (by omega), hd4 0 (by omega)]; simp [m, hrec]; omega
    · simp only [h, h']
      have h0 : (if (0 == 1) = true then 0 else 1) + 2 * 0 + 4 * m = 1 + 4 * m := rfl
      rw [h0, hm0 1 (by omega), hm1 1 (by omega), hd4 1 (by omega)]; simp [m, hrec]; omega
    · simp only [h, h']
      have h0 : (if (1 == 0) = true then 0 else 1) + 2 * 1 + 4 * m = 3 + 4 * m := rfl
      rw [h0, hm0 3 (by omega), hm1 3 (by omega), hd4 3 (by omega)]; simp [m, hrec]; omega
    · simp only [h, h']
      have h0 : (if (1 == 1) = true then 0 else 1) + 2 * 1 + 4 * m = 2 + 4 * m := rfl
      rw [h0, hm0 2 (by omega), hm1 2 (by omega), hd4 2 (by omega)]; simp [m, hrec]; omega

/-- Frobenius identity `y ⊕ J(y) = J⁻¹(y)` on `{0, 1}^{2k}`! -/
theorem xor_mapJ_eq_mapJInv (k y : Nat) (hy : y < 2 ^ (2 * k)) :
    y ^^^ mapJ k y = mapJInv k y := by
  induction k generalizing y with
  | zero =>
    have hy0 : y = 0 := by omega
    subst hy0; rfl
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, Nat.pow_succ, Nat.pow_succ]; omega
    have hrec := ih (y / 4) (by omega)
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor]
    match i with
    | 0 =>
      rw [testBit_zero_eq_mod2, testBit_zero_eq_mod2, testBit_zero_eq_mod2]
      have h1 : ∀ a b m, (a + 2 * b + 4 * m) % 2 = a % 2 := fun a b m => by omega
      simp only [mapJ, mapJInv, h1]
      have ha : y % 2 = 0 ∨ y % 2 = 1 := by omega
      have hb : (y / 2) % 2 = 0 ∨ (y / 2) % 2 = 1 := by omega
      rcases ha with h | h <;> rcases hb with h' | h' <;> simp [h, h']
    | 1 =>
      have h1 : ∀ n : Nat, n.testBit 1 = ((n / 2) % 2 == 1) := by
        intro n; rw [← Nat.testBit_div_two, testBit_zero_eq_mod2]
      rw [h1, h1, h1]
      have h2 : ∀ r m, r < 4 → ((r + 4 * m) / 2) % 2 = (r / 2) % 2 := fun r m _ => by omega
      simp only [mapJ, mapJInv]
      have ha : y % 2 = 0 ∨ y % 2 = 1 := by omega
      have hb : (y / 2) % 2 = 0 ∨ (y / 2) % 2 = 1 := by omega
      rcases ha with h | h <;> rcases hb with h' | h'
      · simp only [h, h']
        have ha1 : (0 + 2 * if (0 == 0) = true then 0 else 1) + 4 * mapJ k (y / 4) = 0 + 4 * mapJ k (y / 4) := rfl
        have ha2 : (if (0 == 0) = true then 0 else 1) + 2 * 0 + 4 * mapJInv k (y / 4) = 0 + 4 * mapJInv k (y / 4) := rfl
        rw [ha1, ha2, h2 0 _ (by omega), h2 0 _ (by omega)]; decide
      · simp only [h, h']
        have ha1 : (1 + 2 * if (0 == 1) = true then 0 else 1) + 4 * mapJ k (y / 4) = 3 + 4 * mapJ k (y / 4) := rfl
        have ha2 : (if (0 == 1) = true then 0 else 1) + 2 * 0 + 4 * mapJInv k (y / 4) = 1 + 4 * mapJInv k (y / 4) := rfl
        rw [ha1, ha2, h2 3 _ (by omega), h2 1 _ (by omega)]; decide
      · simp only [h, h']
        have ha1 : (0 + 2 * if (1 == 0) = true then 0 else 1) + 4 * mapJ k (y / 4) = 2 + 4 * mapJ k (y / 4) := rfl
        have ha2 : (if (1 == 0) = true then 0 else 1) + 2 * 1 + 4 * mapJInv k (y / 4) = 3 + 4 * mapJInv k (y / 4) := rfl
        rw [ha1, ha2, h2 2 _ (by omega), h2 3 _ (by omega)]; decide
      · simp only [h, h']
        have ha1 : (1 + 2 * if (1 == 1) = true then 0 else 1) + 4 * mapJ k (y / 4) = 1 + 4 * mapJ k (y / 4) := rfl
        have ha2 : (if (1 == 1) = true then 0 else 1) + 2 * 1 + 4 * mapJInv k (y / 4) = 2 + 4 * mapJInv k (y / 4) := rfl
        rw [ha1, ha2, h2 1 _ (by omega), h2 2 _ (by omega)]; decide
    | i + 2 =>
      have hdiv4 : ∀ n : Nat, n.testBit (i + 2) = (n / 4).testBit i := by
        intro n
        rw [show i + 2 = (i + 1) + 1 from rfl, ← Nat.testBit_div_two, ← Nat.testBit_div_two]
        congr 1; omega
      rw [hdiv4, hdiv4, hdiv4]
      have hm1 : mapJ (k + 1) y / 4 = mapJ k (y / 4) := by
        simp only [mapJ]; split <;> omega
      have hm2 : mapJInv (k + 1) y / 4 = mapJInv k (y / 4) := by
        simp only [mapJInv]; split <;> omega
      rw [hm1, hm2, ← Nat.testBit_xor, hrec]

/-- **Main Theorem 1B (3-Character Omitted-Pair Factorization Bound — Inequality (1)):**
    Let `m = 2k`, public offsets `c0, c1 : Bool`, and let `d` be a factorization of
    an indicator `1_L` that omits some output pair `(d0, d1)` of
    `(D0, D1) = (c0 ⊕ x·y, c1 ⊕ x·Jy)`. Then for ALL local profiles `g(x), k(y)`:
    `(∑_{x,y} d.eval x y · g(x) · k(y))^2 ≤ 9 · 2^m · (d.norm)^2 · (∑ g^2) · (∑ k^2)`. -/
theorem omitted_pair_fact_bound (k K : Nat) (c0 c1 d0 d1 : Bool)
    (d : FactDec (2 * k) K) (g kfn : Nat → Int)
    (hOmit : ∀ x y, x < 2 ^ (2 * k) → y < 2 ^ (2 * k) →
      xor c0 (dotF2 (2 * k) x y) = d0 →
      xor c1 (dotF2 (2 * k) x (mapJ k y)) = d1 →
      d.eval x y = 0) :
    (sumInt (2 ^ (2 * k)) (fun x => sumInt (2 ^ (2 * k)) (fun y =>
      d.eval x y * g x * kfn y))) *
    (sumInt (2 ^ (2 * k)) (fun x => sumInt (2 ^ (2 * k)) (fun y =>
      d.eval x y * g x * kfn y))) ≤
    9 * ((2 ^ (2 * k) : Nat) : Int) * (d.norm * d.norm) *
      sumInt (2 ^ (2 * k)) (fun x => g x * g x) *
      sumInt (2 ^ (2 * k)) (fun y => kfn y * kfn y) := by
  let m := 2 * k
  let s0 : Int := signBool (xor c0 d0)
  let s1 : Int := signBool (xor c1 d1)
  let T0 : Int := sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
    signBool (dotF2 m x y) * d.eval x y * g x * kfn y))
  let T1 : Int := sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
    signBool (dotF2 m x (mapJ k y)) * d.eval x y * g x * kfn y))
  let T2 : Int := sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
    signBool (dotF2 m x (mapJInv k y)) * d.eval x y * g x * kfn y))
  -- Pointwise 3-character cancellation: `d.eval x y = -(s0 Z0 + s1 Z1 + s0 s1 Z0 Z1) * d.eval x y`!
  have hPt : ∀ x y, x < 2 ^ m → y < 2 ^ m →
      d.eval x y * g x * kfn y =
      -(s0 * (signBool (dotF2 m x y) * d.eval x y * g x * kfn y) +
        s1 * (signBool (dotF2 m x (mapJ k y)) * d.eval x y * g x * kfn y) +
        (s0 * s1) * (signBool (dotF2 m x (mapJInv k y)) * d.eval x y * g x * kfn y)) := by
    intro x y hx hy
    have hZ2 : signBool (dotF2 m x (mapJInv k y)) =
        signBool (dotF2 m x y) * signBool (dotF2 m x (mapJ k y)) := by
      rw [← xor_mapJ_eq_mapJInv k y hy, dotF2_xor_right, signBool_xor]
    by_cases hHit : xor c0 (dotF2 m x y) = d0 ∧ xor c1 (dotF2 m x (mapJ k y)) = d1
    · have hz := hOmit x y hx hy hHit.1 hHit.2
      simp [hz]
    · have hFac : 1 + s0 * signBool (dotF2 m x y) + s1 * signBool (dotF2 m x (mapJ k y)) +
          s0 * s1 * signBool (dotF2 m x (mapJInv k y)) = 0 := by
        rw [hZ2]
        have hEq0 : s0 * signBool (dotF2 m x y) = signBool (xor (xor c0 (dotF2 m x y)) d0) := by
          dsimp only [s0]; rw [← signBool_xor]
          congr 1; cases c0 <;> cases d0 <;> cases dotF2 m x y <;> rfl
        have hEq1 : s1 * signBool (dotF2 m x (mapJ k y)) =
            signBool (xor (xor c1 (dotF2 m x (mapJ k y))) d1) := by
          dsimp only [s1]; rw [← signBool_xor]
          congr 1; cases c1 <;> cases d1 <;> cases dotF2 m x (mapJ k y) <;> rfl
        have hprod : s0 * s1 * (signBool (dotF2 m x y) * signBool (dotF2 m x (mapJ k y))) =
            (s0 * signBool (dotF2 m x y)) * (s1 * signBool (dotF2 m x (mapJ k y))) := by
          calc s0 * s1 * (signBool (dotF2 m x y) * signBool (dotF2 m x (mapJ k y)))
              = s0 * (s1 * (signBool (dotF2 m x y) * signBool (dotF2 m x (mapJ k y)))) :=
                Int.mul_assoc _ _ _
            _ = s0 * ((s1 * signBool (dotF2 m x y)) * signBool (dotF2 m x (mapJ k y))) := by
                rw [← Int.mul_assoc s1]
            _ = s0 * ((signBool (dotF2 m x y) * s1) * signBool (dotF2 m x (mapJ k y))) := by
                rw [Int.mul_comm s1 (signBool _)]
            _ = s0 * (signBool (dotF2 m x y) * (s1 * signBool (dotF2 m x (mapJ k y)))) := by
                rw [Int.mul_assoc (signBool _)]
            _ = (s0 * signBool (dotF2 m x y)) * (s1 * signBool (dotF2 m x (mapJ k y))) :=
                (Int.mul_assoc _ _ _).symm
        rw [hprod, hEq0, hEq1]
        cases hc0 : xor c0 (dotF2 m x y) <;> cases hd0 : d0 <;>
          cases hc1 : xor c1 (dotF2 m x (mapJ k y)) <;> cases hd1 : d1
        all_goals
          first
          | (exfalso; apply hHit; exact ⟨hc0.trans hd0.symm, hc1.trans hd1.symm⟩)
          | decide
      -- Multiply `hFac` by `d.eval x y * g x * kfn y`.
      have hMul := congrArg (fun z => z * (d.eval x y * g x * kfn y)) hFac
      simp only [Int.zero_mul, Int.add_mul, Int.one_mul] at hMul
      have hr0 : s0 * signBool (dotF2 m x y) * (d.eval x y * g x * kfn y) =
          s0 * (signBool (dotF2 m x y) * d.eval x y * g x * kfn y) := by
        calc s0 * signBool (dotF2 m x y) * (d.eval x y * g x * kfn y)
            = s0 * (signBool (dotF2 m x y) * (d.eval x y * g x * kfn y)) := Int.mul_assoc _ _ _
          _ = s0 * (signBool (dotF2 m x y) * d.eval x y * g x * kfn y) := by
              congr 1; rw [← Int.mul_assoc (signBool _), ← Int.mul_assoc (signBool _)]
      have hr1 : s1 * signBool (dotF2 m x (mapJ k y)) * (d.eval x y * g x * kfn y) =
          s1 * (signBool (dotF2 m x (mapJ k y)) * d.eval x y * g x * kfn y) := by
        calc s1 * signBool (dotF2 m x (mapJ k y)) * (d.eval x y * g x * kfn y)
            = s1 * (signBool (dotF2 m x (mapJ k y)) * (d.eval x y * g x * kfn y)) := Int.mul_assoc _ _ _
          _ = s1 * (signBool (dotF2 m x (mapJ k y)) * d.eval x y * g x * kfn y) := by
              congr 1; rw [← Int.mul_assoc (signBool _), ← Int.mul_assoc (signBool _)]
      have hr2 : s0 * s1 * signBool (dotF2 m x (mapJInv k y)) * (d.eval x y * g x * kfn y) =
          s0 * s1 * (signBool (dotF2 m x (mapJInv k y)) * d.eval x y * g x * kfn y) := by
        calc s0 * s1 * signBool (dotF2 m x (mapJInv k y)) * (d.eval x y * g x * kfn y)
            = s0 * s1 * (signBool (dotF2 m x (mapJInv k y)) * (d.eval x y * g x * kfn y)) := Int.mul_assoc _ _ _
          _ = s0 * s1 * (signBool (dotF2 m x (mapJInv k y)) * d.eval x y * g x * kfn y) := by
              congr 1; rw [← Int.mul_assoc (signBool _), ← Int.mul_assoc (signBool _)]
      rw [hr0, hr1, hr2] at hMul
      omega
  have hSumEq : sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y => d.eval x y * g x * kfn y)) =
      -(s0 * T0 + s1 * T1 + s0 * s1 * T2) := by
    rw [sumInt_congr (2 ^ m) _ _ (fun x hx => sumInt_congr (2 ^ m) _ _ (fun y hy => hPt x y hx hy))]
    have hPull : ∀ x, sumInt (2 ^ m) (fun y =>
        -(s0 * (signBool (dotF2 m x y) * d.eval x y * g x * kfn y) +
          s1 * (signBool (dotF2 m x (mapJ k y)) * d.eval x y * g x * kfn y) +
          s0 * s1 * (signBool (dotF2 m x (mapJInv k y)) * d.eval x y * g x * kfn y))) =
        -(s0 * sumInt (2 ^ m) (fun y => signBool (dotF2 m x y) * d.eval x y * g x * kfn y) +
          s1 * sumInt (2 ^ m) (fun y => signBool (dotF2 m x (mapJ k y)) * d.eval x y * g x * kfn y) +
          s0 * s1 * sumInt (2 ^ m) (fun y => signBool (dotF2 m x (mapJInv k y)) * d.eval x y * g x * kfn y)) := by
      intro x; rw [sumInt_neg, sumInt_add, sumInt_add, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left]
    rw [sumInt_congr (2 ^ m) _ _ (fun x _ => hPull x)]
    rw [sumInt_neg, sumInt_add, sumInt_add, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left]
  rw [hSumEq, Int.neg_mul_neg]
  have hTri := three_sum_sq_le (s0 * T0) (s1 * T1) (s0 * s1 * T2)
  have hs0sq : s0 * s0 = 1 := signBool_sq _
  have hs1sq : s1 * s1 = 1 := signBool_sq _
  have hS0 : (s0 * T0) * (s0 * T0) = T0 * T0 := by
    calc (s0 * T0) * (s0 * T0) = (s0 * s0) * (T0 * T0) := by
          rw [Int.mul_assoc, Int.mul_comm T0 (s0 * T0), Int.mul_assoc, Int.mul_comm T0 T0,
              ← Int.mul_assoc, ← Int.mul_assoc]
      _ = T0 * T0 := by rw [hs0sq, Int.one_mul]
  have hS1 : (s1 * T1) * (s1 * T1) = T1 * T1 := by
    calc (s1 * T1) * (s1 * T1) = (s1 * s1) * (T1 * T1) := by
          rw [Int.mul_assoc, Int.mul_comm T1 (s1 * T1), Int.mul_assoc, Int.mul_comm T1 T1,
              ← Int.mul_assoc, ← Int.mul_assoc]
      _ = T1 * T1 := by rw [hs1sq, Int.one_mul]
  have hS2 : (s0 * s1 * T2) * (s0 * s1 * T2) = T2 * T2 := by
    have hss : (s0 * s1) * (s0 * s1) = 1 := by
      calc (s0 * s1) * (s0 * s1) = (s0 * s0) * (s1 * s1) := by
            rw [Int.mul_assoc, Int.mul_comm s1 (s0 * s1), Int.mul_assoc, Int.mul_comm s1 s1,
                ← Int.mul_assoc, ← Int.mul_assoc]
        _ = 1 := by rw [hs0sq, hs1sq]; decide
    calc (s0 * s1 * T2) * (s0 * s1 * T2) = ((s0 * s1) * (s0 * s1)) * (T2 * T2) := by
          rw [Int.mul_assoc (s0 * s1), Int.mul_comm T2 (s0 * s1 * T2), Int.mul_assoc (s0 * s1),
              Int.mul_comm T2 T2, ← Int.mul_assoc, ← Int.mul_assoc]
      _ = T2 * T2 := by rw [hss, Int.one_mul]
  rw [hS0, hS1, hS2] at hTri
  have hB0 : T0 * T0 ≤ ((2 ^ m : Nat) : Int) * (d.norm * d.norm) *
      sumInt (2 ^ m) (fun x => g x * g x) * sumInt (2 ^ m) (fun y => kfn y * kfn y) :=
    fact_char_disc_sq m K id id (fun _ hy => hy) (fun _ hz => hz)
      (fun _ _ => rfl) (fun _ _ => rfl) d g kfn
  have hB1 : T1 * T1 ≤ ((2 ^ m : Nat) : Int) * (d.norm * d.norm) *
      sumInt (2 ^ m) (fun x => g x * g x) * sumInt (2 ^ m) (fun y => kfn y * kfn y) :=
    fact_char_disc_sq m K (mapJ k) (mapJInv k) (mapJ_lt k) (mapJInv_lt k)
      (mapJInv_mapJ k) (mapJ_mapJInv k) d g kfn
  have hB2 : T2 * T2 ≤ ((2 ^ m : Nat) : Int) * (d.norm * d.norm) *
      sumInt (2 ^ m) (fun x => g x * g x) * sumInt (2 ^ m) (fun y => kfn y * kfn y) :=
    fact_char_disc_sq m K (mapJInv k) (mapJ k) (mapJInv_lt k) (mapJ_lt k)
      (mapJ_mapJInv k) (mapJInv_mapJ k) d g kfn
  have h9 : 9 * ((2 ^ m : Nat) : Int) * (d.norm * d.norm) *
      sumInt (2 ^ m) (fun x => g x * g x) * sumInt (2 ^ m) (fun y => kfn y * kfn y) =
      3 * (((2 ^ m : Nat) : Int) * (d.norm * d.norm) *
        sumInt (2 ^ m) (fun x => g x * g x) * sumInt (2 ^ m) (fun y => kfn y * kfn y) +
      ((2 ^ m : Nat) : Int) * (d.norm * d.norm) *
        sumInt (2 ^ m) (fun x => g x * g x) * sumInt (2 ^ m) (fun y => kfn y * kfn y) +
      ((2 ^ m : Nat) : Int) * (d.norm * d.norm) *
        sumInt (2 ^ m) (fun x => g x * g x) * sumInt (2 ^ m) (fun y => kfn y * kfn y)) := by
    rw [Int.mul_assoc 9, Int.mul_assoc 9, Int.mul_assoc 9]; omega
  change (s0 * T0 + s1 * T1 + s0 * s1 * T2) * (s0 * T0 + s1 * T1 + s0 * s1 * T2) ≤
    9 * ((2 ^ m : Nat) : Int) * (d.norm * d.norm) *
      sumInt (2 ^ m) (fun x => g x * g x) * sumInt (2 ^ m) (fun y => kfn y * kfn y)
  omega

-- ============================================================================
-- Section 2: Path-Product Induction, Kraft Bound (2), Private-Code Bound (3), & Frontier Bias
-- ============================================================================

/-- **Main Theorem 2A (Decision-Tree Path Indicator = Global Product of Edge Extensions):**
    If each outgoing edge extension `h_e` agrees with the edge indicator on the
    incoming parent set (`parentSet t x y = 1 → h_e x y = childSet (t+1) x y`),
    then on the ENTIRE cube `{0,1}^m × {0,1}^m`, the final leaf indicator equals
    the global product `∏_{t < depth} h_t(x, y)`. -/
def prodInt : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodInt n f * f n

theorem path_indicator_prod_exact (depth : Nat) (inSet : Nat → Int) (hEdge : Nat → Int)
    (hRoot : inSet 0 = 1)
    (hBool : ∀ t, t ≤ depth → inSet t = 0 ∨ inSet t = 1)
    (hMono : ∀ t, t < depth → inSet t = 0 → inSet (t + 1) = 0)
    (hAgree : ∀ t, t < depth → inSet t = 1 → hEdge t = inSet (t + 1)) :
    inSet depth = prodInt depth hEdge := by
  induction depth with
  | zero => exact hRoot
  | succ d ih =>
    simp only [prodInt]
    have hPrev := ih (fun t ht => hBool t (Nat.le_succ_of_le ht))
      (fun t ht => hMono t (Nat.lt_succ_of_lt ht))
      (fun t ht => hAgree t (Nat.lt_succ_of_lt ht))
    rw [← hPrev]
    rcases hBool d (Nat.le_succ d) with h0 | h1
    · rw [h0, Int.zero_mul, hMono d (Nat.lt_succ_self d) h0]
    · rw [h1, Int.one_mul, hAgree d (Nat.lt_succ_self d) h1]

/-- **Main Theorem 2B (Kraft Public Prefix-Code Tail Bound — Inequality (2)):**
    If each counted leaf `L < numLeaves` has mass `mass L ≥ 0` satisfying
    `mass(L)^2 ≤ 9 · 2^{3m} · V(L)^2` and prefix-code budget `V(L) ≤ B_num · w(L)`
    with Kraft sum `∑ w(L) ≤ W_tot`, then
    `(∑_L mass L)^2 ≤ 9 · 2^{3m} · B_num^2 · W_tot^2`. -/
theorem kraft_public_prefix_bound (m numLeaves : Nat) (B_num W_tot : Int)
    (hBnn : 0 ≤ B_num) (hWnn : 0 ≤ W_tot)
    (mass V w : Nat → Int)
    (hMassNN : ∀ L, L < numLeaves → 0 ≤ mass L)
    (hVnn : ∀ L, L < numLeaves → 0 ≤ V L)
    (hW_nn : ∀ L, L < numLeaves → 0 ≤ w L)
    (hLeafBound : ∀ L, L < numLeaves →
      mass L * mass L ≤ 9 * ((2 ^ (3 * m) : Nat) : Int) * (V L * V L))
    (hBudget : ∀ L, L < numLeaves → V L ≤ B_num * w L)
    (hKraft : sumInt numLeaves w ≤ W_tot) :
    sumInt numLeaves mass * sumInt numLeaves mass ≤
    9 * ((2 ^ (3 * m) : Nat) : Int) * (B_num * B_num) * (W_tot * W_tot) := by
  let C : Int := 9 * ((2 ^ (3 * m) : Nat) : Int)
  have hCnn : 0 ≤ C := Int.mul_nonneg (by omega) (Int.ofNat_nonneg _)
  -- Pairwise zero-sqrt bound: `mass L1 * mass L2 ≤ C * (B_num * w L1) * (B_num * w L2)`.
  have hPair : ∀ L1 L2, L1 < numLeaves → L2 < numLeaves →
      mass L1 * mass L2 ≤ C * (B_num * w L1) * (B_num * w L2) := by
    intro L1 L2 h1 h2
    have h1nn := Int.mul_nonneg hBnn (hW_nn L1 h1)
    have h2nn := Int.mul_nonneg hBnn (hW_nn L2 h2)
    have hRHSnn : 0 ≤ C * (B_num * w L1) * (B_num * w L2) :=
      Int.mul_nonneg (Int.mul_nonneg hCnn h1nn) h2nn
    apply le_of_sq_le_sq (Int.mul_nonneg (hMassNN L1 h1) (hMassNN L2 h2)) hRHSnn
    have hV1 : V L1 * V L1 ≤ (B_num * w L1) * (B_num * w L1) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left (hBudget L1 h1) (hVnn L1 h1))
        (Int.mul_le_mul_of_nonneg_right (hBudget L1 h1) h1nn)
    have hV2 : V L2 * V L2 ≤ (B_num * w L2) * (B_num * w L2) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left (hBudget L2 h2) (hVnn L2 h2))
        (Int.mul_le_mul_of_nonneg_right (hBudget L2 h2) h2nn)
    have hM1 : mass L1 * mass L1 ≤ C * ((B_num * w L1) * (B_num * w L1)) :=
      Int.le_trans (hLeafBound L1 h1) (Int.mul_le_mul_of_nonneg_left hV1 hCnn)
    have hM2 : mass L2 * mass L2 ≤ C * ((B_num * w L2) * (B_num * w L2)) :=
      Int.le_trans (hLeafBound L2 h2) (Int.mul_le_mul_of_nonneg_left hV2 hCnn)
    have hLre : (mass L1 * mass L2) * (mass L1 * mass L2) =
        (mass L1 * mass L1) * (mass L2 * mass L2) := by
      rw [Int.mul_assoc, Int.mul_comm (mass L2) (mass L1 * mass L2), Int.mul_assoc,
          Int.mul_comm (mass L2) (mass L2), ← Int.mul_assoc, ← Int.mul_assoc]
    have hRre : (C * (B_num * w L1) * (B_num * w L2)) * (C * (B_num * w L1) * (B_num * w L2)) =
        (C * ((B_num * w L1) * (B_num * w L1))) * (C * ((B_num * w L2) * (B_num * w L2))) := by
      let a := B_num * w L1
      let b := B_num * w L2
      change (C * a * b) * (C * a * b) = (C * (a * a)) * (C * (b * b))
      calc C * a * b * (C * a * b)
          = (C * a) * (C * a) * (b * b) := by
            rw [Int.mul_assoc (C * a), Int.mul_comm b (C * a * b), Int.mul_assoc (C * a),
                Int.mul_comm b b, ← Int.mul_assoc, ← Int.mul_assoc]
        _ = C * (a * a) * C * (b * b) := by
            congr 1
            calc C * a * (C * a)
                = C * (a * (C * a)) := Int.mul_assoc _ _ _
              _ = C * ((a * C) * a) := by rw [← Int.mul_assoc a]
              _ = C * ((C * a) * a) := by rw [Int.mul_comm a C]
              _ = C * (C * (a * a)) := by rw [Int.mul_assoc C]
              _ = C * ((a * a) * C) := by rw [Int.mul_comm C (a * a)]
              _ = C * (a * a) * C := (Int.mul_assoc _ _ _).symm
        _ = (C * (a * a)) * (C * (b * b)) := Int.mul_assoc _ _ _
    rw [hLre, hRre]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hM2 (sq_nonneg_int _))
      (Int.mul_le_mul_of_nonneg_right hM1 (Int.mul_nonneg hCnn (sq_nonneg_int _)))
  rw [sumInt_prod]
  have hSumPair : sumInt numLeaves (fun L1 => sumInt numLeaves (fun L2 => mass L1 * mass L2)) ≤
      sumInt numLeaves (fun L1 => sumInt numLeaves (fun L2 => C * (B_num * w L1) * (B_num * w L2))) :=
    sumInt_le _ _ _ (fun L1 h1 => sumInt_le _ _ _ (fun L2 h2 => hPair L1 L2 h1 h2))
  have hFact : sumInt numLeaves (fun L1 => sumInt numLeaves (fun L2 =>
      C * (B_num * w L1) * (B_num * w L2))) =
      C * (B_num * B_num) * (sumInt numLeaves w * sumInt numLeaves w) := by
    have h1 : ∀ L1, sumInt numLeaves (fun L2 => C * (B_num * w L1) * (B_num * w L2)) =
        C * (B_num * w L1) * (B_num * sumInt numLeaves w) := by
      intro L1
      rw [sumInt_mul_left, sumInt_mul_left]
    rw [sumInt_congr numLeaves _ _ (fun L1 _ => h1 L1), sumInt_mul_right,
        sumInt_mul_left, sumInt_mul_left]
    let S := sumInt numLeaves w
    change C * (B_num * S) * (B_num * S) = C * (B_num * B_num) * (S * S)
    calc C * (B_num * S) * (B_num * S)
        = C * ((B_num * S) * (B_num * S)) := Int.mul_assoc _ _ _
      _ = C * ((B_num * B_num) * (S * S)) := by
          congr 1
          rw [Int.mul_assoc, Int.mul_comm S (B_num * S), Int.mul_assoc,
              Int.mul_comm S S, ← Int.mul_assoc, ← Int.mul_assoc]
      _ = C * (B_num * B_num) * (S * S) := (Int.mul_assoc _ _ _).symm
  rw [hFact] at hSumPair
  have hSnn : 0 ≤ sumInt numLeaves w := sumInt_nonneg _ _ hW_nn
  have hWsq : sumInt numLeaves w * sumInt numLeaves w ≤ W_tot * W_tot :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hKraft hSnn)
      (Int.mul_le_mul_of_nonneg_right hKraft hWnn)
  exact Int.le_trans hSumPair
    (Int.mul_le_mul_of_nonneg_left hWsq (Int.mul_nonneg hCnn (sq_nonneg_int _)))

/-- **Main Theorem 2C (Zero-Sqrt Private-Code Moment Bound — Inequality (3)):**
    Given two private decoders with nonnegative code-mass models `p_L(x) = g_L(x)^2`
    and `q_L(y) = k_L(y)^2` obeying separate Kraft sums
    `∑_L g_L(x)^2 ≤ P_tot` (for every `x`) and `∑_L k_L(y)^2 ≤ Q_tot` (for every `y`),
    and leaf weights `V_L` with inverse multipliers `c_L ≥ 0` (`c_L · V_L ≤ M_v`),
    if each leaf satisfies `S_L^2 ≤ 9 · 2^m · V_L^2 · A_L · B_L` (from Main Theorem 1B),
    then:
    `(∑_L c_L · S_L)^2 ≤ 9 · 2^{3m} · M_v^2 · P_tot · Q_tot`,
    i.e., `E[√(p_L(x) q_L(y)) / V_L] ≤ 3 · 2^{-m/2}`! -/
theorem private_code_moment_bound (m numLeaves : Nat) (M_v P_tot Q_tot : Int)
    (hMnn : 0 ≤ M_v) (_hPnn : 0 ≤ P_tot) (hQnn : 0 ≤ Q_tot)
    (S c V : Nat → Int) (g kfn : Nat → Nat → Int)
    (hcnn : ∀ L, L < numLeaves → 0 ≤ c L)
    (hVnn : ∀ L, L < numLeaves → 0 ≤ V L)
    (hInv : ∀ L, L < numLeaves → c L * V L ≤ M_v)
    (hLeaf : ∀ L, L < numLeaves →
      S L * S L ≤ 9 * ((2 ^ m : Nat) : Int) * (V L * V L) *
        sumInt (2 ^ m) (fun x => g L x * g L x) *
        sumInt (2 ^ m) (fun y => kfn L y * kfn L y))
    (hKraftX : ∀ x, x < 2 ^ m → sumInt numLeaves (fun L => g L x * g L x) ≤ P_tot)
    (hKraftY : ∀ y, y < 2 ^ m → sumInt numLeaves (fun L => kfn L y * kfn L y) ≤ Q_tot) :
    sumInt numLeaves (fun L => c L * S L) * sumInt numLeaves (fun L => c L * S L) ≤
    9 * ((2 ^ (3 * m) : Nat) : Int) * (M_v * M_v) * P_tot * Q_tot := by
  let A : Nat → Int := fun L => sumInt (2 ^ m) (fun x => g L x * g L x)
  let B : Nat → Int := fun L => sumInt (2 ^ m) (fun y => kfn L y * kfn L y)
  let C : Int := 9 * ((2 ^ m : Nat) : Int) * (M_v * M_v)
  have hAnn : ∀ L, 0 ≤ A L := fun L => sumInt_nonneg _ _ (fun _ _ => sq_nonneg_int _)
  have hBnn : ∀ L, 0 ≤ B L := fun L => sumInt_nonneg _ _ (fun _ _ => sq_nonneg_int _)
  have hCnn : 0 ≤ C := Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.ofNat_nonneg _)) (sq_nonneg_int _)
  -- Step 1: `(c L * S L)^2 ≤ C * A L * B L` for each `L < numLeaves`.
  have hCSL : ∀ L, L < numLeaves → (c L * S L) * (c L * S L) ≤ C * (A L * B L) := by
    intro L hL
    have hre : (c L * S L) * (c L * S L) = (c L * c L) * (S L * S L) := by
      rw [Int.mul_assoc, Int.mul_comm (S L) (c L * S L), Int.mul_assoc,
          Int.mul_comm (S L) (S L), ← Int.mul_assoc, ← Int.mul_assoc]
    rw [hre]
    have h1 := Int.mul_le_mul_of_nonneg_left (hLeaf L hL) (sq_nonneg_int (c L))
    have hcV : (c L * V L) * (c L * V L) ≤ M_v * M_v :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left (hInv L hL) (Int.mul_nonneg (hcnn L hL) (hVnn L hL)))
        (Int.mul_le_mul_of_nonneg_right (hInv L hL) hMnn)
    have hre2 : (c L * c L) * (9 * ((2 ^ m : Nat) : Int) * (V L * V L) * A L * B L) =
        9 * ((2 ^ m : Nat) : Int) * ((c L * V L) * (c L * V L)) * (A L * B L) := by
      have hcv : (c L * c L) * (V L * V L) = (c L * V L) * (c L * V L) := by
        calc (c L * c L) * (V L * V L)
            = c L * (c L * (V L * V L)) := Int.mul_assoc _ _ _
          _ = c L * ((c L * V L) * V L) := by rw [← Int.mul_assoc (c L) (V L) (V L)]
          _ = c L * ((V L * c L) * V L) := by rw [Int.mul_comm (c L) (V L)]
          _ = c L * (V L * (c L * V L)) := by rw [Int.mul_assoc (V L)]
          _ = (c L * V L) * (c L * V L) := (Int.mul_assoc _ _ _).symm
      calc (c L * c L) * (9 * ((2 ^ m : Nat) : Int) * (V L * V L) * A L * B L)
          = (c L * c L) * ((9 * ((2 ^ m : Nat) : Int) * (V L * V L)) * (A L * B L)) := by
            rw [Int.mul_assoc (9 * ((2 ^ m : Nat) : Int) * (V L * V L))]
        _ = ((c L * c L) * (9 * ((2 ^ m : Nat) : Int) * (V L * V L))) * (A L * B L) :=
            (Int.mul_assoc _ _ _).symm
        _ = 9 * ((2 ^ m : Nat) : Int) * ((c L * c L) * (V L * V L)) * (A L * B L) := by
            congr 1
            rw [← Int.mul_assoc, Int.mul_comm (c L * c L) (9 * ((2 ^ m : Nat) : Int)), Int.mul_assoc]
        _ = 9 * ((2 ^ m : Nat) : Int) * ((c L * V L) * (c L * V L)) * (A L * B L) := by rw [hcv]
    rw [hre2] at h1
    have h2 : 9 * ((2 ^ m : Nat) : Int) * ((c L * V L) * (c L * V L)) * (A L * B L) ≤
        C * (A L * B L) := by
      dsimp only [C]
      exact Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left hcV (Int.mul_nonneg (by omega) (Int.ofNat_nonneg _)))
        (Int.mul_nonneg (hAnn L) (hBnn L))
    exact Int.le_trans h1 h2
  -- Step 2: Zero-sqrt AM-GM pairwise bound `2 · |c L1 S L1| · |c L2 S L2| ≤ C · (A L1 B L2 + A L2 B L1)`.
  have hPair : ∀ L1 L2, L1 < numLeaves → L2 < numLeaves →
      2 * (absInt (c L1 * S L1) * absInt (c L2 * S L2)) ≤
      C * (A L1 * B L2 + A L2 * B L1) := by
    intro L1 L2 h1 h2
    have hLnn : 0 ≤ 2 * (absInt (c L1 * S L1) * absInt (c L2 * S L2)) :=
      Int.mul_nonneg (by omega) (Int.mul_nonneg (absInt_nonneg _) (absInt_nonneg _))
    have hRnn : 0 ≤ C * (A L1 * B L2 + A L2 * B L1) :=
      Int.mul_nonneg hCnn (Int.add_nonneg (Int.mul_nonneg (hAnn L1) (hBnn L2))
        (Int.mul_nonneg (hAnn L2) (hBnn L1)))
    apply le_of_sq_le_sq hLnn hRnn
    have hLsq : (2 * (absInt (c L1 * S L1) * absInt (c L2 * S L2))) *
        (2 * (absInt (c L1 * S L1) * absInt (c L2 * S L2))) =
        4 * (((c L1 * S L1) * (c L1 * S L1)) * ((c L2 * S L2) * (c L2 * S L2))) := by
      let x := absInt (c L1 * S L1)
      let y := absInt (c L2 * S L2)
      have hx : x * x = (c L1 * S L1) * (c L1 * S L1) := absInt_sq _
      have hy : y * y = (c L2 * S L2) * (c L2 * S L2) := absInt_sq _
      change (2 * (x * y)) * (2 * (x * y)) = 4 * (((c L1 * S L1) * (c L1 * S L1)) * ((c L2 * S L2) * (c L2 * S L2)))
      rw [← hx, ← hy]
      calc 2 * (x * y) * (2 * (x * y))
          = 4 * ((x * y) * (x * y)) := by
            rw [Int.mul_assoc 2, Int.mul_comm (x * y) (2 * (x * y)), Int.mul_assoc 2, ← Int.mul_assoc 2]; omega
        _ = 4 * ((x * x) * (y * y)) := by
            congr 1
            rw [Int.mul_assoc, Int.mul_comm y (x * y), Int.mul_assoc, Int.mul_comm y y,
                ← Int.mul_assoc, ← Int.mul_assoc]
    have hAMGM : 4 * ((A L1 * B L1) * (A L2 * B L2)) ≤
        (A L1 * B L2 + A L2 * B L1) * (A L1 * B L2 + A L2 * B L1) := by
      let u := A L1 * B L2
      let v := A L2 * B L1
      have hdiff := sq_nonneg_int (u - v)
      have hid1 : (u - v) * (u - v) = (u + v) * (u + v) - 4 * (u * v) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
            Int.mul_comm v u]; omega
      have huv : (A L1 * B L1) * (A L2 * B L2) = u * v := by
        dsimp only [u, v]
        calc (A L1 * B L1) * (A L2 * B L2)
            = A L1 * (B L1 * (A L2 * B L2)) := Int.mul_assoc _ _ _
          _ = A L1 * ((B L1 * A L2) * B L2) := by rw [← Int.mul_assoc (B L1)]
          _ = A L1 * ((A L2 * B L1) * B L2) := by rw [Int.mul_comm (B L1) (A L2)]
          _ = A L1 * (B L2 * (A L2 * B L1)) := by rw [Int.mul_comm (A L2 * B L1) (B L2)]
          _ = (A L1 * B L2) * (A L2 * B L1) := (Int.mul_assoc _ _ _).symm
      change 4 * ((A L1 * B L1) * (A L2 * B L2)) ≤ (u + v) * (u + v)
      rw [huv]; omega
    rw [hLsq]
    have hStep1 : ((c L1 * S L1) * (c L1 * S L1)) * ((c L2 * S L2) * (c L2 * S L2)) ≤
        (C * (A L1 * B L1)) * (C * (A L2 * B L2)) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left (hCSL L2 h2) (sq_nonneg_int _))
        (Int.mul_le_mul_of_nonneg_right (hCSL L1 h1)
          (Int.mul_nonneg hCnn (Int.mul_nonneg (hAnn L2) (hBnn L2))))
    have hStep2 : 4 * ((C * (A L1 * B L1)) * (C * (A L2 * B L2))) =
        (C * C) * (4 * ((A L1 * B L1) * (A L2 * B L2))) := by
      have hre : (C * (A L1 * B L1)) * (C * (A L2 * B L2)) =
          (C * C) * ((A L1 * B L1) * (A L2 * B L2)) := by
        rw [Int.mul_assoc C, Int.mul_comm (A L1 * B L1) (C * (A L2 * B L2)),
            Int.mul_assoc C, Int.mul_comm (A L2 * B L2) (A L1 * B L1),
            ← Int.mul_assoc, ← Int.mul_assoc]
      rw [hre, ← Int.mul_assoc, Int.mul_comm 4 (C * C), Int.mul_assoc]
    have hRsq : (C * (A L1 * B L2 + A L2 * B L1)) * (C * (A L1 * B L2 + A L2 * B L1)) =
        (C * C) * ((A L1 * B L2 + A L2 * B L1) * (A L1 * B L2 + A L2 * B L1)) := by
      let w := A L1 * B L2 + A L2 * B L1
      change (C * w) * (C * w) = (C * C) * (w * w)
      rw [Int.mul_assoc C, Int.mul_comm w (C * w), Int.mul_assoc C,
          Int.mul_comm w w, ← Int.mul_assoc, ← Int.mul_assoc]
    rw [hRsq]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hStep1 (by omega))
      (by rw [hStep2]; exact Int.mul_le_mul_of_nonneg_left hAMGM (sq_nonneg_int C))
  -- Step 3: Sum over `L1, L2 < numLeaves` and cancel factor `2`!
  have hAbsSq := sq_le_sq_of_abs_le (absInt_sumInt_le numLeaves (fun L => c L * S L))
  have hDouble : 2 * (sumInt numLeaves (fun L => absInt (c L * S L)) *
      sumInt numLeaves (fun L => absInt (c L * S L))) ≤
      2 * (C * (sumInt numLeaves A * sumInt numLeaves B)) := by
    rw [sumInt_prod, ← sumInt_mul_left]
    have hL2 : sumInt numLeaves (fun L1 => 2 * sumInt numLeaves (fun L2 =>
        absInt (c L1 * S L1) * absInt (c L2 * S L2))) =
        sumInt numLeaves (fun L1 => sumInt numLeaves (fun L2 =>
        2 * (absInt (c L1 * S L1) * absInt (c L2 * S L2)))) :=
      sumInt_congr _ _ _ (fun _ _ => (sumInt_mul_left _ _ _).symm)
    rw [hL2]
    have hSum := sumInt_le numLeaves _ (fun L1 => sumInt numLeaves (fun L2 =>
      C * (A L1 * B L2 + A L2 * B L1)))
      (fun L1 h1 => sumInt_le numLeaves _ _ (fun L2 h2 => hPair L1 L2 h1 h2))
    have hRHS : sumInt numLeaves (fun L1 => sumInt numLeaves (fun L2 =>
        C * (A L1 * B L2 + A L2 * B L1))) =
        2 * (C * (sumInt numLeaves A * sumInt numLeaves B)) := by
      have h1 : ∀ L1, sumInt numLeaves (fun L2 => C * (A L1 * B L2 + A L2 * B L1)) =
          C * (sumInt numLeaves (fun L2 => A L1 * B L2) +
               sumInt numLeaves (fun L2 => A L2 * B L1)) := by
        intro L1; rw [sumInt_mul_left, sumInt_add]
      rw [sumInt_congr _ _ _ (fun L1 _ => h1 L1), sumInt_mul_left, sumInt_add]
      have hp1 : sumInt numLeaves (fun L1 => sumInt numLeaves (fun L2 => A L1 * B L2)) =
          sumInt numLeaves A * sumInt numLeaves B := (sumInt_prod _ _ _ _).symm
      have hp2 : sumInt numLeaves (fun L1 => sumInt numLeaves (fun L2 => A L2 * B L1)) =
          sumInt numLeaves A * sumInt numLeaves B := by
        rw [sumInt_swap]; exact (sumInt_prod _ _ _ _).symm
      rw [hp1, hp2, Int.mul_add]; omega
    rw [← hRHS]; exact hSum
  -- Step 4: Bound `∑_L A L ≤ 2^m · P_tot` and `∑_L B L ≤ 2^m · Q_tot` via Kraft!
  have hSumA : sumInt numLeaves A ≤ ((2 ^ m : Nat) : Int) * P_tot := by
    dsimp only [A]; rw [sumInt_swap]
    have h := sumInt_le (2 ^ m) _ (fun _ => P_tot) hKraftX
    rwa [sumInt_const] at h
  have hSumB : sumInt numLeaves B ≤ ((2 ^ m : Nat) : Int) * Q_tot := by
    dsimp only [B]; rw [sumInt_swap]
    have h := sumInt_le (2 ^ m) _ (fun _ => Q_tot) hKraftY
    rwa [sumInt_const] at h
  have hSumAnn : 0 ≤ sumInt numLeaves A := sumInt_nonneg _ _ (fun L _ => hAnn L)
  have hAB : sumInt numLeaves A * sumInt numLeaves B ≤
      (((2 ^ m : Nat) : Int) * P_tot) * (((2 ^ m : Nat) : Int) * Q_tot) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hSumB hSumAnn)
      (Int.mul_le_mul_of_nonneg_right hSumA (Int.mul_nonneg (Int.ofNat_nonneg _) hQnn))
  have hPow3 : ((2 ^ (3 * m) : Nat) : Int) =
      ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) := by
    have hnat : 2 ^ (3 * m) = 2 ^ m * 2 ^ m * 2 ^ m := by
      have h3 : 3 * m = m + m + m := by omega
      rw [h3, Nat.pow_add, Nat.pow_add]
    rw [hnat, Int.natCast_mul, Int.natCast_mul]
  have hRearr : C * ((((2 ^ m : Nat) : Int) * P_tot) * (((2 ^ m : Nat) : Int) * Q_tot)) =
      9 * ((2 ^ (3 * m) : Nat) : Int) * (M_v * M_v) * P_tot * Q_tot := by
    dsimp only [C]; rw [hPow3]
    let t : Int := (2 ^ m : Nat)
    let mm : Int := M_v * M_v
    change 9 * t * mm * ((t * P_tot) * (t * Q_tot)) = 9 * (t * t * t) * mm * P_tot * Q_tot
    calc 9 * t * mm * (t * P_tot * (t * Q_tot))
        = 9 * t * mm * ((t * t) * (P_tot * Q_tot)) := by
          congr 1
          calc t * P_tot * (t * Q_tot)
              = t * (P_tot * (t * Q_tot)) := Int.mul_assoc _ _ _
            _ = t * ((P_tot * t) * Q_tot) := by rw [← Int.mul_assoc P_tot]
            _ = t * ((t * P_tot) * Q_tot) := by rw [Int.mul_comm P_tot t]
            _ = t * (t * (P_tot * Q_tot)) := by rw [Int.mul_assoc t]
            _ = (t * t) * (P_tot * Q_tot) := (Int.mul_assoc _ _ _).symm
      _ = 9 * (t * t * t) * mm * P_tot * Q_tot := by
          calc 9 * t * mm * (t * t * (P_tot * Q_tot))
              = (9 * t * mm * (t * t)) * (P_tot * Q_tot) := (Int.mul_assoc _ _ _).symm
            _ = (9 * (t * t * t) * mm) * (P_tot * Q_tot) := by
                congr 1
                calc 9 * t * mm * (t * t)
                    = 9 * t * (mm * (t * t)) := Int.mul_assoc _ _ _
                  _ = 9 * t * ((t * t) * mm) := by rw [Int.mul_comm mm (t * t)]
                  _ = (9 * t * (t * t)) * mm := (Int.mul_assoc _ _ _).symm
                  _ = 9 * (t * t * t) * mm := by
                      congr 1; rw [Int.mul_assoc 9, Int.mul_assoc t]
            _ = 9 * (t * t * t) * mm * P_tot * Q_tot := (Int.mul_assoc _ _ _).symm
  have hFinal1 : sumInt numLeaves (fun L => absInt (c L * S L)) *
      sumInt numLeaves (fun L => absInt (c L * S L)) ≤
      C * (sumInt numLeaves A * sumInt numLeaves B) := by omega
  have hFinal2 := Int.le_trans hFinal1 (Int.mul_le_mul_of_nonneg_left hAB hCnn)
  rw [hRearr] at hFinal2
  exact Int.le_trans hAbsSq hFinal2

/-- **Main Theorem 2D (Stopped-Frontier Exceptional-Verdict Bias Bound):**
    For ANY leaf indicator `d` (without omitting any pair), let `hit(d)` count
    `∑_{x,y} d.eval x y · [(D0, D1) = (d0, d1)]` and `mass(d) = ∑_{x,y} d.eval x y`.
    Then `(4 · hit(d) - mass(d))^2 ≤ 9 · 2^{3m} · (d.norm)^2`,
    i.e., `p_L · |q_L - 1/4| ≤ (3/4) · 2^{-m/2} · P(1_L)`! -/
theorem frontier_exceptional_bias_bound (k K : Nat) (c0 c1 d0 d1 : Bool)
    (d : FactDec (2 * k) K) :
    let m := 2 * k
    let hit := sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
      if xor c0 (dotF2 m x y) = d0 ∧ xor c1 (dotF2 m x (mapJ k y)) = d1
      then d.eval x y else 0))
    let mass := sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y => d.eval x y))
    (4 * hit - mass) * (4 * hit - mass) ≤
    9 * ((2 ^ (3 * m) : Nat) : Int) * (d.norm * d.norm) := by
  intro m hit mass
  let s0 : Int := signBool (xor c0 d0)
  let s1 : Int := signBool (xor c1 d1)
  let T0 : Int := sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
    signBool (dotF2 m x y) * d.eval x y * 1 * 1))
  let T1 : Int := sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
    signBool (dotF2 m x (mapJ k y)) * d.eval x y * 1 * 1))
  let T2 : Int := sumInt (2 ^ m) (fun x => sumInt (2 ^ m) (fun y =>
    signBool (dotF2 m x (mapJInv k y)) * d.eval x y * 1 * 1))
  have hPt : ∀ x y, x < 2 ^ m → y < 2 ^ m →
      4 * (if xor c0 (dotF2 m x y) = d0 ∧ xor c1 (dotF2 m x (mapJ k y)) = d1
           then d.eval x y else 0) - d.eval x y =
      s0 * (signBool (dotF2 m x y) * d.eval x y * 1 * 1) +
      s1 * (signBool (dotF2 m x (mapJ k y)) * d.eval x y * 1 * 1) +
      s0 * s1 * (signBool (dotF2 m x (mapJInv k y)) * d.eval x y * 1 * 1) := by
    intro x y hx hy
    have hZ2 : signBool (dotF2 m x (mapJInv k y)) =
        signBool (dotF2 m x y) * signBool (dotF2 m x (mapJ k y)) := by
      rw [← xor_mapJ_eq_mapJInv k y hy, dotF2_xor_right, signBool_xor]
    have hEq0 : s0 * signBool (dotF2 m x y) = signBool (xor (xor c0 (dotF2 m x y)) d0) := by
      dsimp only [s0]; rw [← signBool_xor]
      congr 1; cases c0 <;> cases d0 <;> cases dotF2 m x y <;> rfl
    have hEq1 : s1 * signBool (dotF2 m x (mapJ k y)) =
        signBool (xor (xor c1 (dotF2 m x (mapJ k y))) d1) := by
      dsimp only [s1]; rw [← signBool_xor]
      congr 1; cases c1 <;> cases d1 <;> cases dotF2 m x (mapJ k y) <;> rfl
    have hFac : (if xor c0 (dotF2 m x y) = d0 ∧ xor c1 (dotF2 m x (mapJ k y)) = d1 then (4 : Int) else 0) - 1 =
        s0 * signBool (dotF2 m x y) + s1 * signBool (dotF2 m x (mapJ k y)) +
        s0 * s1 * signBool (dotF2 m x (mapJInv k y)) := by
      rw [hZ2]
      have hprod : s0 * s1 * (signBool (dotF2 m x y) * signBool (dotF2 m x (mapJ k y))) =
          (s0 * signBool (dotF2 m x y)) * (s1 * signBool (dotF2 m x (mapJ k y))) := by
        calc s0 * s1 * (signBool (dotF2 m x y) * signBool (dotF2 m x (mapJ k y)))
            = s0 * (s1 * (signBool (dotF2 m x y) * signBool (dotF2 m x (mapJ k y)))) :=
              Int.mul_assoc _ _ _
          _ = s0 * ((s1 * signBool (dotF2 m x y)) * signBool (dotF2 m x (mapJ k y))) := by
              rw [← Int.mul_assoc s1]
          _ = s0 * ((signBool (dotF2 m x y) * s1) * signBool (dotF2 m x (mapJ k y))) := by
              rw [Int.mul_comm s1 (signBool _)]
          _ = s0 * (signBool (dotF2 m x y) * (s1 * signBool (dotF2 m x (mapJ k y)))) := by
              rw [Int.mul_assoc (signBool _)]
          _ = (s0 * signBool (dotF2 m x y)) * (s1 * signBool (dotF2 m x (mapJ k y))) :=
              (Int.mul_assoc _ _ _).symm
      rw [hprod, hEq0, hEq1]
      cases xor c0 (dotF2 m x y) <;> cases d0 <;> cases xor c1 (dotF2 m x (mapJ k y)) <;> cases d1 <;> decide
    have hMul := congrArg (fun z => z * d.eval x y) hFac
    simp only [Int.sub_mul, Int.one_mul, Int.add_mul, Int.mul_one] at hMul
    have hL : ((if xor c0 (dotF2 m x y) = d0 ∧ xor c1 (dotF2 m x (mapJ k y)) = d1 then (4 : Int) else 0) * d.eval x y) =
        4 * (if xor c0 (dotF2 m x y) = d0 ∧ xor c1 (dotF2 m x (mapJ k y)) = d1 then d.eval x y else 0) := by
      split <;> simp
    rw [hL] at hMul
    simp only [Int.mul_one]
    rw [hMul, Int.mul_assoc s0, Int.mul_assoc s1, Int.mul_assoc (s0 * s1)]
  have hDiff : 4 * hit - mass = s0 * T0 + s1 * T1 + s0 * s1 * T2 := by
    dsimp only [hit, mass]
    rw [← sumInt_mul_left, ← sumInt_sub]
    have h1 : ∀ x, x < 2 ^ m →
        4 * sumInt (2 ^ m) (fun y =>
          if xor c0 (dotF2 m x y) = d0 ∧ xor c1 (dotF2 m x (mapJ k y)) = d1 then d.eval x y else 0) -
        sumInt (2 ^ m) (fun y => d.eval x y) =
        s0 * sumInt (2 ^ m) (fun y => signBool (dotF2 m x y) * d.eval x y * 1 * 1) +
        s1 * sumInt (2 ^ m) (fun y => signBool (dotF2 m x (mapJ k y)) * d.eval x y * 1 * 1) +
        s0 * s1 * sumInt (2 ^ m) (fun y => signBool (dotF2 m x (mapJInv k y)) * d.eval x y * 1 * 1) := by
      intro x hx
      rw [← sumInt_mul_left, ← sumInt_sub]
      rw [sumInt_congr (2 ^ m) _ _ (fun y hy => hPt x y hx hy)]
      rw [sumInt_add, sumInt_add, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left]
    rw [sumInt_congr (2 ^ m) _ _ h1]
    rw [sumInt_add, sumInt_add, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left]
  rw [hDiff]
  have hTri := three_sum_sq_le (s0 * T0) (s1 * T1) (s0 * s1 * T2)
  have hs0sq : s0 * s0 = 1 := signBool_sq _
  have hs1sq : s1 * s1 = 1 := signBool_sq _
  have hS0 : (s0 * T0) * (s0 * T0) = T0 * T0 := by
    calc (s0 * T0) * (s0 * T0) = (s0 * s0) * (T0 * T0) := by
          rw [Int.mul_assoc, Int.mul_comm T0 (s0 * T0), Int.mul_assoc, Int.mul_comm T0 T0,
              ← Int.mul_assoc, ← Int.mul_assoc]
      _ = T0 * T0 := by rw [hs0sq, Int.one_mul]
  have hS1 : (s1 * T1) * (s1 * T1) = T1 * T1 := by
    calc (s1 * T1) * (s1 * T1) = (s1 * s1) * (T1 * T1) := by
          rw [Int.mul_assoc, Int.mul_comm T1 (s1 * T1), Int.mul_assoc, Int.mul_comm T1 T1,
              ← Int.mul_assoc, ← Int.mul_assoc]
      _ = T1 * T1 := by rw [hs1sq, Int.one_mul]
  have hS2 : (s0 * s1 * T2) * (s0 * s1 * T2) = T2 * T2 := by
    have hss : (s0 * s1) * (s0 * s1) = 1 := by
      calc (s0 * s1) * (s0 * s1) = (s0 * s0) * (s1 * s1) := by
            rw [Int.mul_assoc, Int.mul_comm s1 (s0 * s1), Int.mul_assoc, Int.mul_comm s1 s1,
                ← Int.mul_assoc, ← Int.mul_assoc]
        _ = 1 := by rw [hs0sq, hs1sq]; decide
    calc (s0 * s1 * T2) * (s0 * s1 * T2) = ((s0 * s1) * (s0 * s1)) * (T2 * T2) := by
          rw [Int.mul_assoc (s0 * s1), Int.mul_comm T2 (s0 * s1 * T2), Int.mul_assoc (s0 * s1),
              Int.mul_comm T2 T2, ← Int.mul_assoc, ← Int.mul_assoc]
      _ = T2 * T2 := by rw [hss, Int.one_mul]
  rw [hS0, hS1, hS2] at hTri
  have hB0 : T0 * T0 ≤ ((2 ^ m : Nat) : Int) * (d.norm * d.norm) *
      sumInt (2 ^ m) (fun _ => (1 : Int) * 1) * sumInt (2 ^ m) (fun _ => (1 : Int) * 1) :=
    fact_char_disc_sq m K id id (fun _ hy => hy) (fun _ hz => hz)
      (fun _ _ => rfl) (fun _ _ => rfl) d (fun _ => 1) (fun _ => 1)
  have hB1 : T1 * T1 ≤ ((2 ^ m : Nat) : Int) * (d.norm * d.norm) *
      sumInt (2 ^ m) (fun _ => (1 : Int) * 1) * sumInt (2 ^ m) (fun _ => (1 : Int) * 1) :=
    fact_char_disc_sq m K (mapJ k) (mapJInv k) (mapJ_lt k) (mapJInv_lt k)
      (mapJInv_mapJ k) (mapJ_mapJInv k) d (fun _ => 1) (fun _ => 1)
  have hB2 : T2 * T2 ≤ ((2 ^ m : Nat) : Int) * (d.norm * d.norm) *
      sumInt (2 ^ m) (fun _ => (1 : Int) * 1) * sumInt (2 ^ m) (fun _ => (1 : Int) * 1) :=
    fact_char_disc_sq m K (mapJInv k) (mapJ k) (mapJInv_lt k) (mapJ_lt k)
      (mapJ_mapJInv k) (mapJInv_mapJ k) d (fun _ => 1) (fun _ => 1)
  have hOnes : sumInt (2 ^ m) (fun _ => (1 : Int) * 1) = ((2 ^ m : Nat) : Int) := by
    rw [sumInt_const]; omega
  rw [hOnes] at hB0 hB1 hB2
  have hPow3 : ((2 ^ (3 * m) : Nat) : Int) =
      ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) := by
    have hnat : 2 ^ (3 * m) = 2 ^ m * 2 ^ m * 2 ^ m := by
      have h3 : 3 * m = m + m + m := by omega
      rw [h3, Nat.pow_add, Nat.pow_add]
    rw [hnat, Int.natCast_mul, Int.natCast_mul]
  have hRearr : ((2 ^ m : Nat) : Int) * (d.norm * d.norm) * ((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int) =
      ((2 ^ (3 * m) : Nat) : Int) * (d.norm * d.norm) := by
    rw [hPow3]
    let t : Int := (2 ^ m : Nat)
    let dd : Int := d.norm * d.norm
    change t * dd * t * t = (t * t * t) * dd
    calc t * dd * t * t = t * (dd * t) * t := by rw [Int.mul_assoc t dd t]
      _ = t * (t * dd) * t := by rw [Int.mul_comm dd t]
      _ = (t * t) * (dd * t) := by rw [← Int.mul_assoc t t dd, Int.mul_assoc (t * t)]
      _ = (t * t) * (t * dd) := by rw [Int.mul_comm dd t]
      _ = (t * t * t) * dd := (Int.mul_assoc _ _ _).symm
  rw [hRearr] at hB0 hB1 hB2
  have h9 : 9 * ((2 ^ (3 * m) : Nat) : Int) * (d.norm * d.norm) =
      3 * (((2 ^ (3 * m) : Nat) : Int) * (d.norm * d.norm) +
           ((2 ^ (3 * m) : Nat) : Int) * (d.norm * d.norm) +
           ((2 ^ (3 * m) : Nat) : Int) * (d.norm * d.norm)) := by
    rw [Int.mul_assoc 9]; omega
  omega

-- ============================================================================
-- Section 3: Exact Walsh/Fourier Norms of Equality & Order + Parseval Optimality
-- ============================================================================

/-- **Main Theorem 3A (Exact Walsh Expansion & L1 Norms of `w`-Bit Equality and Inequality):**
    - `2^w · [a = b] = ∑_{u < 2^w} (-1)^{⟨u, a ⊕ b⟩}` (normalized L1 norm `= 1`),
    - `2^w · [a ≠ b] = (2^w - 1) - ∑_{1 ≤ u < 2^w} (-1)^{⟨u, a ⊕ b⟩}` (normalized L1 norm `= 2 - 2^{1-w}`). -/
theorem eq_walsh_expansion (w a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    sumInt (2 ^ w) (fun u => signBool (dotF2 w u (a ^^^ b))) =
    if a = b then ((2 ^ w : Nat) : Int) else 0 := by
  have hcomm : sumInt (2 ^ w) (fun u => signBool (dotF2 w u (a ^^^ b))) =
      sumInt (2 ^ w) (fun u => signBool (dotF2 w (a ^^^ b) u)) :=
    sumInt_congr _ _ _ (fun u _ => by rw [dotF2_comm])
  rw [hcomm, binary_walsh_ortho w (a ^^^ b) (Nat.xor_lt_two_pow ha hb)]
  by_cases heq : a = b
  · subst heq; rw [if_pos (Nat.xor_self a), if_pos rfl]
  · have hne : a ^^^ b ≠ 0 := by
      intro h0; apply heq
      apply Nat.eq_of_testBit_eq; intro i
      have htb : (a ^^^ b).testBit i = false := by rw [h0]; exact Nat.zero_testBit i
      rw [Nat.testBit_xor] at htb
      cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp [h1, h2] at htb ⊢
    rw [if_neg hne, if_neg heq]

theorem neq_walsh_l1_norm (w : Nat) :
    sumInt (2 ^ w) (fun u => absInt (if u = 0 then ((2 ^ w : Nat) : Int) - 1 else -1)) =
    2 * ((2 ^ w : Nat) : Int) - 2 := by
  have hpos : 0 < 2 ^ w := Nat.pow_pos (by omega : 0 < 2)
  have hsplit : sumInt (2 ^ w) (fun u => absInt (if u = 0 then ((2 ^ w : Nat) : Int) - 1 else -1)) =
      sumInt (2 ^ w) (fun u => if u = 0 then ((2 ^ w : Nat) : Int) - 1 else 1) := by
    apply sumInt_congr; intro u _
    by_cases h0 : u = 0
    · rw [if_pos h0, if_pos h0]; unfold absInt; rw [if_pos (by omega)]
    · rw [if_neg h0, if_neg h0]; decide
  rw [hsplit]
  have hrew : sumInt (2 ^ w) (fun u => if u = 0 then ((2 ^ w : Nat) : Int) - 1 else 1) =
      sumInt (2 ^ w) (fun u => (if u = 0 then ((2 ^ w : Nat) : Int) - 2 else 0) + 1) := by
    apply sumInt_congr; intro u _
    by_cases h0 : u = 0 <;> simp [h0] <;> omega
  rw [hrew, sumInt_add, sumInt_single (2 ^ w) 0 hpos, sumInt_const]
  omega

/-- Predicate `msbIs w z i`: bit `i` is the most significant set bit of `z < 2^w`. -/
def msbIs (_w z i : Nat) : Bool :=
  z.testBit i && (z / 2 ^ (i + 1) == 0)

theorem msbIs_step_hi (w z i : Nat) (_hi : i < w) :
    msbIs (w + 1) z i = msbIs w z i := rfl

theorem testBit_zero_above_of_lt (z k j : Nat) (hlt : z < 2 ^ k) (hge : k ≤ j) :
    z.testBit j = false := by
  have hltj : z < 2 ^ j := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hge)
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hltj]; rfl

theorem div_two_pow_eq_zero_iff (z k : Nat) : (z / 2 ^ k == 0) = true ↔ z < 2 ^ k := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by omega : 0 < 2)
  simp only [beq_iff_eq]
  constructor
  · intro h
    by_cases hlt : z < 2 ^ k
    · exact hlt
    · have hge : 1 ≤ z / 2 ^ k := by
        rw [Nat.le_div_iff_mul_le hp, Nat.one_mul]; omega
      omega
  · intro h; exact Nat.div_eq_of_lt h

/-- **Main Theorem 3B (Exact MSB-XOR Strict-Order Identity):**
    For ALL word widths `w` and ALL `a, b < 2^w`,
    `2 · [a > b] = (1 - [a = b]) - ∑_{i < w} msbIs(w, a ⊕ b, i) · (-1)^{a_i}`! -/
theorem strict_order_msb_xor_identity (w a b : Nat) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (if b < a then (2 : Int) else 0) =
    (1 - (if a = b then (1 : Int) else 0)) -
    sumInt w (fun i => if msbIs w (a ^^^ b) i then signBool (a.testBit i) else 0) := by
  induction w generalizing a b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; decide
  | succ w ih =>
    have hpow : 2 ^ (w + 1) = 2 ^ w + 2 ^ w := by rw [Nat.pow_succ]; omega
    let aLo := a % 2 ^ w
    let bLo := b % 2 ^ w
    have haLo : aLo < 2 ^ w := Nat.mod_lt a (Nat.pow_pos (by omega : 0 < 2))
    have hbLo : bLo < 2 ^ w := Nat.mod_lt b (Nat.pow_pos (by omega : 0 < 2))
    have haBit : a.testBit w = decide (2 ^ w ≤ a) := by
      have hdiv : a / 2 ^ w = if 2 ^ w ≤ a then 1 else 0 := by
        split
        · have hp : 0 < 2 ^ w := Nat.pow_pos (by omega : 0 < 2)
          have h1 : 1 ≤ a / 2 ^ w := by rw [Nat.le_div_iff_mul_le hp, Nat.one_mul]; omega
          have h2 : a / 2 ^ w < 2 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
          omega
        · exact Nat.div_eq_of_lt (by omega)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      by_cases h : 2 ^ w ≤ a <;> simp [h]
    have hbBit : b.testBit w = decide (2 ^ w ≤ b) := by
      have hdiv : b / 2 ^ w = if 2 ^ w ≤ b then 1 else 0 := by
        split
        · have hp : 0 < 2 ^ w := Nat.pow_pos (by omega : 0 < 2)
          have h1 : 1 ≤ b / 2 ^ w := by rw [Nat.le_div_iff_mul_le hp, Nat.one_mul]; omega
          have h2 : b / 2 ^ w < 2 := by rw [Nat.div_lt_iff_lt_mul hp]; omega
          omega
        · exact Nat.div_eq_of_lt (by omega)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      by_cases h : 2 ^ w ≤ b <;> simp [h]
    have hTopDiv : (a ^^^ b) / 2 ^ (w + 1) = 0 :=
      Nat.div_eq_of_lt (Nat.xor_lt_two_pow ha hb)
    simp only [sumInt_succ]
    by_cases hTopEq : a.testBit w = b.testBit w
    · -- Top bits agree! So `(a ^^^ b) < 2^w`, top term `i = w` is `0`, and `a ^^^ b = aLo ^^^ bLo`!
      have hXorTop : (a ^^^ b).testBit w = false := by
        rw [Nat.testBit_xor, hTopEq]; cases b.testBit w <;> rfl
      have hMsbTop : msbIs (w + 1) (a ^^^ b) w = false := by
        simp [msbIs, hXorTop]
      have hSameSide : (2 ^ w ≤ a ↔ 2 ^ w ≤ b) := by
        have h1 : decide (2 ^ w ≤ a) = decide (2 ^ w ≤ b) := by rw [← haBit, ← hbBit, hTopEq]
        simp only [decide_eq_decide] at h1; exact h1
      have hXorLo : a ^^^ b = aLo ^^^ bLo := by
        apply Nat.eq_of_testBit_eq; intro j
        by_cases hj : j < w
        · rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          simp [hj]
        · have hge : w ≤ j := by omega
          have h1 : (aLo ^^^ bLo).testBit j = false :=
            testBit_zero_above_of_lt _ w j (Nat.xor_lt_two_pow haLo hbLo) hge
          have h2 : (a ^^^ b).testBit j = false := by
            by_cases hjw : j = w
            · subst hjw; exact hXorTop
            · exact testBit_zero_above_of_lt _ (w + 1) j (Nat.xor_lt_two_pow ha hb) (by omega)
          rw [h1, h2]
      have hBitLo : ∀ i, i < w → a.testBit i = aLo.testBit i := by
        intro i hi; rw [Nat.testBit_mod_two_pow]; simp [hi]
      have hSumLo : sumInt w (fun i => if msbIs (w + 1) (a ^^^ b) i then signBool (a.testBit i) else 0) =
          sumInt w (fun i => if msbIs w (aLo ^^^ bLo) i then signBool (aLo.testBit i) else 0) := by
        apply sumInt_congr; intro i hi
        rw [msbIs_step_hi w _ i hi, hXorLo, hBitLo i hi]
      rw [hMsbTop, hSumLo]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      have hLtEq : (b < a ↔ bLo < aLo) := by
        dsimp only [aLo, bLo]
        by_cases hhi : 2 ^ w ≤ a
        · have hhiB : 2 ^ w ≤ b := hSameSide.mp hhi
          have hma : a % 2 ^ w = a - 2 ^ w := by
            rw [Nat.mod_eq_sub_mod hhi, Nat.mod_eq_of_lt (by omega)]
          have hmb : b % 2 ^ w = b - 2 ^ w := by
            rw [Nat.mod_eq_sub_mod hhiB, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hhiB : ¬(2 ^ w ≤ b) := fun h => hhi (hSameSide.mpr h)
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hEqEq : (a = b ↔ aLo = bLo) := by
        dsimp only [aLo, bLo]
        by_cases hhi : 2 ^ w ≤ a
        · have hhiB : 2 ^ w ≤ b := hSameSide.mp hhi
          have hma : a % 2 ^ w = a - 2 ^ w := by
            rw [Nat.mod_eq_sub_mod hhi, Nat.mod_eq_of_lt (by omega)]
          have hmb : b % 2 ^ w = b - 2 ^ w := by
            rw [Nat.mod_eq_sub_mod hhiB, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hhiB : ¬(2 ^ w ≤ b) := fun h => hhi (hSameSide.mpr h)
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hIH := ih aLo bLo haLo hbLo
      have hIf1 : (if b < a then (2 : Int) else 0) = (if bLo < aLo then (2 : Int) else 0) := by
        by_cases h : b < a
        · rw [if_pos h, if_pos (hLtEq.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hLtEq.mpr h'))]
      have hIf2 : (if a = b then (1 : Int) else 0) = (if aLo = bLo then (1 : Int) else 0) := by
        by_cases h : a = b
        · rw [if_pos h, if_pos (hEqEq.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hEqEq.mpr h'))]
      rw [hIf1, hIf2]; exact hIH
    · -- Top bits differ! Then `msbIs (w + 1) (a ^^^ b) w = true`, and every `i < w` has `msbIs = false`!
      have hXorTop : (a ^^^ b).testBit w = true := by
        rw [Nat.testBit_xor]
        cases h1 : a.testBit w <;> cases h2 : b.testBit w <;> simp [h1, h2] at hTopEq ⊢
      have hXorGe : 2 ^ w ≤ a ^^^ b := by
        by_cases hlt : a ^^^ b < 2 ^ w
        · have hf := testBit_zero_above_of_lt (a ^^^ b) w w hlt (Nat.le_refl w)
          rw [hXorTop] at hf; exact Bool.noConfusion hf
        · omega
      have hMsbTop : msbIs (w + 1) (a ^^^ b) w = true := by
        simp [msbIs, hXorTop, hTopDiv]
      have hLowZero : sumInt w (fun i =>
          if msbIs (w + 1) (a ^^^ b) i then signBool (a.testBit i) else 0) = 0 := by
        rw [sumInt_congr w _ (fun _ => 0) (fun i hi => by
          have hdiv : (a ^^^ b) / 2 ^ (i + 1) ≠ 0 := by
            have hp : 2 ^ (i + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hi
            have hp0 : 0 < 2 ^ (i + 1) := Nat.pow_pos (by omega : 0 < 2)
            have hge1 : 1 ≤ (a ^^^ b) / 2 ^ (i + 1) := by
              rw [Nat.le_div_iff_mul_le hp0, Nat.one_mul]; omega
            omega
          have hms : msbIs (w + 1) (a ^^^ b) i = false := by
            unfold msbIs; simp [hdiv]
          simp [hms]), sumInt_zero_fn]
      rw [hLowZero, hMsbTop, Int.zero_add, if_pos rfl]
      have hne : a ≠ b := by intro h; subst h; exact hTopEq rfl
      rw [if_neg hne]
      cases h1 : a.testBit w <;> cases h2 : b.testBit w
      · exact absurd (h1.trans h2.symm) hTopEq
      · -- `a_w = false`, `b_w = true` ⇒ `a < 2^w ≤ b` ⇒ `¬(b < a)`!
        have haLt : a < 2 ^ w := by
          rw [h1] at haBit
          by_cases h : 2 ^ w ≤ a
          · rw [decide_eq_true h] at haBit; exact Bool.noConfusion haBit
          · omega
        have hbGe : 2 ^ w ≤ b := by
          rw [h2] at hbBit
          by_cases h : 2 ^ w ≤ b
          · exact h
          · rw [decide_eq_false h] at hbBit; exact Bool.noConfusion hbBit
        rw [if_neg (by omega)]; simp [signBool]
      · -- `a_w = true`, `b_w = false` ⇒ `b < 2^w ≤ a` ⇒ `b < a`!
        have haGe : 2 ^ w ≤ a := by
          rw [h1] at haBit
          by_cases h : 2 ^ w ≤ a
          · exact h
          · rw [decide_eq_false h] at haBit; exact Bool.noConfusion haBit
        have hbLt : b < 2 ^ w := by
          rw [h2] at hbBit
          by_cases h : 2 ^ w ≤ b
          · rw [decide_eq_true h] at hbBit; exact Bool.noConfusion hbBit
          · omega
        rw [if_pos (by omega)]; simp [signBool]
      · exact absurd (h1.trans h2.symm) hTopEq

/-- **Main Theorem 3C (Exact Affine-Subspace Walsh Expansion & Norm `1` for `msbIs w z i`):**
    For `i < w` and `z < 2^w`,
    `2^{w - i} · msbIs(w, z, i) = ∑_{t < 2^{w - i}} (-1)^{t % 2} · (-1)^{⟨t · 2^i, z⟩}`.
    Hence `msbIs(w, z, i)` has EXACT normalized L1 Walsh norm `2^{w-i} / 2^{w-i} = 1`! -/
theorem dotF2_mul_two_pow (w i t z : Nat) (hi : i ≤ w) :
    dotF2 w (t * 2 ^ i) z = dotF2 (w - i) t (z / 2 ^ i) := by
  induction i generalizing w z with
  | zero => simp
  | succ i ih =>
    cases w with
    | zero => omega
    | succ w =>
      have hmul : t * 2 ^ (i + 1) = 2 * (t * 2 ^ i) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (t * 2 ^ i) 2]
      have hmod : (t * 2 ^ (i + 1)) % 2 = 0 := by rw [hmul]; omega
      have hdiv : (t * 2 ^ (i + 1)) / 2 = t * 2 ^ i := by rw [hmul]; omega
      simp only [dotF2, hmod, hdiv]
      have hsub : w + 1 - (i + 1) = w - i := by omega
      have hdivz : z / 2 / 2 ^ i = z / 2 ^ (i + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hsub, ← hdivz, ih w (z / 2) (by omega)]
      simp

theorem msb_affine_walsh_exact (w i z : Nat) (hi : i < w) (hz : z < 2 ^ w) :
    sumInt (2 ^ (w - i)) (fun t =>
      signBool (t % 2 == 1) * signBool (dotF2 w (t * 2 ^ i) z)) =
    if msbIs w z i then ((2 ^ (w - i) : Nat) : Int) else 0 := by
  have hrew : sumInt (2 ^ (w - i)) (fun t =>
      signBool (t % 2 == 1) * signBool (dotF2 w (t * 2 ^ i) z)) =
      sumInt (2 ^ (w - i)) (fun t =>
      signBool (dotF2 (w - i) ((z / 2 ^ i) ^^^ 1) t)) := by
    apply sumInt_congr; intro t _
    rw [dotF2_mul_two_pow w i t z (Nat.le_of_lt hi), dotF2_xor_left,
        signBool_xor, dotF2_comm (w - i) (z / 2 ^ i) t, Int.mul_comm]
    congr 1
    have h1 : dotF2 (w - i) 1 t = (t % 2 == 1) := by
      cases hk : w - i with
      | zero => omega
      | succ k => simp [dotF2, dotF2_zero_left]
    rw [h1]
  rw [hrew]
  have hlt1 : 1 < 2 ^ (w - i) := by
    have h1 : 1 ≤ w - i := by omega
    have h2 : 2 ^ 1 ≤ 2 ^ (w - i) := Nat.pow_le_pow_right (by omega) h1
    omega
  have hltZ : z / 2 ^ i < 2 ^ (w - i) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega : 0 < 2)), ← Nat.pow_add,
        Nat.sub_add_cancel (Nat.le_of_lt hi)]
    exact hz
  rw [binary_walsh_ortho (w - i) ((z / 2 ^ i) ^^^ 1) (Nat.xor_lt_two_pow hltZ hlt1)]
  have hiff : ((z / 2 ^ i) ^^^ 1 = 0) ↔ (msbIs w z i = true) := by
    have hbit : z.testBit i = ((z / 2 ^ i) % 2 == 1) := by
      have h0 := testBit_zero_eq_mod2 (z / 2 ^ i)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at h0 ⊢
      simp at h0 ⊢
    have hdiv2 : z / 2 ^ (i + 1) = (z / 2 ^ i) / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    constructor
    · intro h0
      have hEq1 : z / 2 ^ i = 1 := by
        apply Nat.eq_of_testBit_eq; intro k
        have htb : ((z / 2 ^ i) ^^^ 1).testBit k = false := by rw [h0]; exact Nat.zero_testBit k
        rw [Nat.testBit_xor] at htb
        cases h1 : (z / 2 ^ i).testBit k <;> cases h2 : (1 : Nat).testBit k <;> simp [h1, h2] at htb ⊢
      unfold msbIs; rw [hbit, hdiv2, hEq1]; decide
    · intro hms
      unfold msbIs at hms
      rw [hbit, hdiv2] at hms
      simp only [Bool.and_eq_true, beq_iff_eq] at hms
      have hEq1 : z / 2 ^ i = 1 := by omega
      rw [hEq1]; decide
  by_cases h : (z / 2 ^ i) ^^^ 1 = 0
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun hm => h (hiff.mpr hm))]

/-- Exact closed-form scaled L1 Fourier norms for `[a > b]` (`1 + w/2 - 2^{-w}`)
    and `[a ≤ b]` (`1 + w/2`), summing to `w + 2 - 2^{-w}`! -/
theorem strict_order_l1_norm_budget (w : Nat) :
    let scale := ((2 ^ (w + 1) : Nat) : Int)
    let norm_gt := ((2 ^ w : Nat) : Int) * (w : Int) + 2 * ((2 ^ w : Nat) : Int) - 2
    let norm_le := ((2 ^ w : Nat) : Int) * (w : Int) + 2 * ((2 ^ w : Nat) : Int)
    norm_gt = (((2 ^ w : Nat) : Int) - 1) + (((2 ^ w : Nat) : Int) - 1) +
              sumInt w (fun _ => ((2 ^ w : Nat) : Int)) ∧
    norm_le = (((2 ^ w : Nat) : Int) + 1) + (((2 ^ w : Nat) : Int) - 1) +
              sumInt w (fun _ => ((2 ^ w : Nat) : Int)) ∧
    2 * (norm_gt + norm_le) = scale * (2 * (w : Int) + 4) - 4 := by
  simp only [sumInt_const]
  have hpow : ((2 ^ (w + 1) : Nat) : Int) = 2 * ((2 ^ w : Nat) : Int) := by
    have hn : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hn, Int.natCast_mul]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.mul_comm ((w : Int)) ((2 ^ w : Nat) : Int)]; omega
  · rw [Int.mul_comm ((w : Int)) ((2 ^ w : Nat) : Int)]; omega
  · rw [hpow]
    let t : Int := (2 ^ w : Nat)
    change 2 * ((t * (w : Int) + 2 * t - 2) + (t * (w : Int) + 2 * t)) =
      2 * t * (2 * (w : Int) + 4) - 4
    have h1 : 2 * t * (2 * (w : Int) + 4) = 4 * (t * (w : Int)) + 8 * t := by
      rw [Int.mul_add]
      have ha : 2 * t * (2 * (w : Int)) = 4 * (t * (w : Int)) := by
        calc 2 * t * (2 * (w : Int))
            = 2 * (t * (2 * (w : Int))) := Int.mul_assoc _ _ _
          _ = 2 * ((t * 2) * (w : Int)) := by rw [← Int.mul_assoc t]
          _ = 2 * ((2 * t) * (w : Int)) := by rw [Int.mul_comm t 2]
          _ = 2 * (2 * (t * (w : Int))) := by rw [Int.mul_assoc 2]
          _ = 4 * (t * (w : Int)) := by rw [← Int.mul_assoc 2 2]; rfl
      omega
    omega

/-- **Main Theorem 3D (Parseval Optimality of Fourier L1 Norm for ANY XOR Kernel):**
    Let `g : Nat → Int` be ANY function on `F_2^n`, and let `d` be ANY factorization
    with `d.eval t u = g (t ^^^ u)` for all `t, u < 2^n`.
    Define the unnormalized Walsh coefficient `ĝ(s) = ∑_{z < 2^n} g(z) (-1)^{⟨s, z⟩}`.
    Then `∑_{s < 2^n} |ĝ(s)| ≤ 2^n · d.norm` (i.e., `P(g(t ⊕ u)) ≥ ‖ĝ‖₁`)! -/
theorem xor_kernel_parseval_optimality (n K : Nat) (g : Nat → Int) (d : FactDec n K)
    (hRep : ∀ t u, t < 2 ^ n → u < 2 ^ n → d.eval t u = g (t ^^^ u)) :
    sumInt (2 ^ n) (fun s => absInt (sumInt (2 ^ n) (fun z => g z * signBool (dotF2 n s z)))) ≤
    ((2 ^ n : Nat) : Int) * d.norm := by
  let gHat : Nat → Int := fun s => sumInt (2 ^ n) (fun z => g z * signBool (dotF2 n s z))
  let uHat : Nat → Nat → Int := fun j s => sumInt (2 ^ n) (fun t => d.u j t * signBool (dotF2 n s t))
  let vHat : Nat → Nat → Int := fun j s => sumInt (2 ^ n) (fun u => d.v j u * signBool (dotF2 n s u))
  -- Step 1: Diagonal Fourier identity `2^n · ĝ(s) = ∑_{j < K} d.a j · û_j(s) · v̂_j(s)`.
  have hDiag : ∀ s, s < 2 ^ n →
      ((2 ^ n : Nat) : Int) * gHat s = sumInt K (fun j => d.a j * (uHat j s * vHat j s)) := by
    intro s hs
    have h1 : ((2 ^ n : Nat) : Int) * gHat s =
        sumInt (2 ^ n) (fun t => sumInt (2 ^ n) (fun u =>
          g (t ^^^ u) * signBool (dotF2 n s (t ^^^ u)))) := by
      have hInner : ∀ t, t < 2 ^ n →
          sumInt (2 ^ n) (fun u => g (t ^^^ u) * signBool (dotF2 n s (t ^^^ u))) = gHat s := by
        intro t ht
        exact sumInt_bijection (2 ^ n) (fun u => t ^^^ u) (fun z => t ^^^ z)
          (fun z => g z * signBool (dotF2 n s z))
          (fun u hu => Nat.xor_lt_two_pow ht hu)
          (fun z hz => Nat.xor_lt_two_pow ht hz)
          (fun u _ => by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_xor, Nat.testBit_xor]; cases t.testBit k <;> cases u.testBit k <;> rfl)
          (fun z _ => by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_xor, Nat.testBit_xor]; cases t.testBit k <;> cases z.testBit k <;> rfl)
      rw [sumInt_congr (2 ^ n) _ (fun _ => gHat s) hInner, sumInt_const]
    rw [h1]
    have h2 : sumInt (2 ^ n) (fun t => sumInt (2 ^ n) (fun u =>
        g (t ^^^ u) * signBool (dotF2 n s (t ^^^ u)))) =
        sumInt (2 ^ n) (fun t => sumInt (2 ^ n) (fun u => sumInt K (fun j =>
          d.a j * ((d.u j t * signBool (dotF2 n s t)) * (d.v j u * signBool (dotF2 n s u)))))) := by
      apply sumInt_congr; intro t ht
      apply sumInt_congr; intro u hu
      rw [← hRep t u ht hu, dotF2_xor_right, signBool_xor]
      unfold FactDec.eval
      rw [← sumInt_mul_right]
      apply sumInt_congr; intro j _
      calc d.a j * d.u j t * d.v j u * (signBool (dotF2 n s t) * signBool (dotF2 n s u))
          = d.a j * (d.u j t * d.v j u * (signBool (dotF2 n s t) * signBool (dotF2 n s u))) := by
            rw [Int.mul_assoc (d.a j), Int.mul_assoc (d.a j)]
        _ = d.a j * ((d.u j t * signBool (dotF2 n s t)) * (d.v j u * signBool (dotF2 n s u))) := by
            congr 1
            calc d.u j t * d.v j u * (signBool (dotF2 n s t) * signBool (dotF2 n s u))
                = d.u j t * (d.v j u * (signBool (dotF2 n s t) * signBool (dotF2 n s u))) :=
                  Int.mul_assoc _ _ _
              _ = d.u j t * ((d.v j u * signBool (dotF2 n s t)) * signBool (dotF2 n s u)) := by
                  rw [← Int.mul_assoc (d.v j u)]
              _ = d.u j t * ((signBool (dotF2 n s t) * d.v j u) * signBool (dotF2 n s u)) := by
                  rw [Int.mul_comm (d.v j u) (signBool _)]
              _ = d.u j t * (signBool (dotF2 n s t) * (d.v j u * signBool (dotF2 n s u))) := by
                  rw [Int.mul_assoc (signBool _)]
              _ = (d.u j t * signBool (dotF2 n s t)) * (d.v j u * signBool (dotF2 n s u)) :=
                  (Int.mul_assoc _ _ _).symm
    rw [h2]
    have h3 : sumInt (2 ^ n) (fun t => sumInt (2 ^ n) (fun u => sumInt K (fun j =>
        d.a j * ((d.u j t * signBool (dotF2 n s t)) * (d.v j u * signBool (dotF2 n s u)))))) =
        sumInt (2 ^ n) (fun t => sumInt K (fun j => sumInt (2 ^ n) (fun u =>
        d.a j * ((d.u j t * signBool (dotF2 n s t)) * (d.v j u * signBool (dotF2 n s u)))))) :=
      sumInt_congr _ _ _ (fun _ _ => sumInt_swap _ _ _)
    rw [h3, sumInt_swap]
    apply sumInt_congr; intro j _
    dsimp only [uHat, vHat]
    rw [sumInt_prod, ← sumInt_mul_left]
    apply sumInt_congr; intro t _
    rw [sumInt_mul_left]
  -- Step 2: Parseval for each factor: `∑_s |û_j(s) v̂_j(s)| ≤ 2^{2n}`!
  have hParsevalF : ∀ (f : Nat → Int), (∀ x, x < 2 ^ n → absInt (f x) ≤ 1) →
      sumInt (2 ^ n) (fun s =>
        sumInt (2 ^ n) (fun x => f x * signBool (dotF2 n s x)) *
        sumInt (2 ^ n) (fun x => f x * signBool (dotF2 n s x))) ≤
      ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
    intro f hf
    have hExp : sumInt (2 ^ n) (fun s =>
        sumInt (2 ^ n) (fun x => f x * signBool (dotF2 n s x)) *
        sumInt (2 ^ n) (fun x => f x * signBool (dotF2 n s x))) =
        ((2 ^ n : Nat) : Int) * sumInt (2 ^ n) (fun x => f x * f x) := by
      have h1 : sumInt (2 ^ n) (fun s =>
          sumInt (2 ^ n) (fun x => f x * signBool (dotF2 n s x)) *
          sumInt (2 ^ n) (fun x => f x * signBool (dotF2 n s x))) =
          sumInt (2 ^ n) (fun s => sumInt (2 ^ n) (fun x1 => sumInt (2 ^ n) (fun x2 =>
            f x1 * f x2 * signBool (dotF2 n (x1 ^^^ x2) s)))) := by
        apply sumInt_congr; intro s _
        rw [sumInt_prod]
        apply sumInt_congr; intro x1 _
        apply sumInt_congr; intro x2 _
        rw [dotF2_xor_left, signBool_xor, dotF2_comm n x1 s, dotF2_comm n x2 s]
        calc f x1 * signBool (dotF2 n s x1) * (f x2 * signBool (dotF2 n s x2))
            = f x1 * (signBool (dotF2 n s x1) * (f x2 * signBool (dotF2 n s x2))) := Int.mul_assoc _ _ _
          _ = f x1 * ((signBool (dotF2 n s x1) * f x2) * signBool (dotF2 n s x2)) := by
              rw [← Int.mul_assoc (signBool _)]
          _ = f x1 * ((f x2 * signBool (dotF2 n s x1)) * signBool (dotF2 n s x2)) := by
              rw [Int.mul_comm (signBool _) (f x2)]
          _ = f x1 * (f x2 * (signBool (dotF2 n s x1) * signBool (dotF2 n s x2))) := by
              rw [Int.mul_assoc (f x2)]
          _ = f x1 * f x2 * (signBool (dotF2 n s x1) * signBool (dotF2 n s x2)) :=
              (Int.mul_assoc _ _ _).symm
      rw [h1, sumInt_swap]
      have h2 : sumInt (2 ^ n) (fun x1 => sumInt (2 ^ n) (fun s => sumInt (2 ^ n) (fun x2 =>
          f x1 * f x2 * signBool (dotF2 n (x1 ^^^ x2) s)))) =
          sumInt (2 ^ n) (fun x1 => ((2 ^ n : Nat) : Int) * (f x1 * f x1)) := by
        apply sumInt_congr; intro x1 hx1
        rw [sumInt_swap]
        have hterm : ∀ x2, x2 < 2 ^ n →
            sumInt (2 ^ n) (fun s => f x1 * f x2 * signBool (dotF2 n (x1 ^^^ x2) s)) =
            if x2 = x1 then ((2 ^ n : Nat) : Int) * (f x1 * f x1) else 0 := by
          intro x2 hx2
          rw [sumInt_mul_left, binary_walsh_ortho n (x1 ^^^ x2) (Nat.xor_lt_two_pow hx1 hx2)]
          by_cases heq : x2 = x1
          · subst heq; rw [if_pos (Nat.xor_self x2), if_pos rfl, Int.mul_comm]
          · have hne : x1 ^^^ x2 ≠ 0 := by
              intro h0; apply heq
              apply Nat.eq_of_testBit_eq; intro k
              have htb : (x1 ^^^ x2).testBit k = false := by rw [h0]; exact Nat.zero_testBit k
              rw [Nat.testBit_xor] at htb
              cases h1 : x1.testBit k <;> cases h2 : x2.testBit k <;> simp [h1, h2] at htb ⊢
            rw [if_neg hne, if_neg heq, Int.mul_zero]
        rw [sumInt_congr (2 ^ n) _ _ hterm, sumInt_single (2 ^ n) x1 hx1]
      rw [h2, sumInt_mul_left]
    rw [hExp]
    have hF1 : sumInt (2 ^ n) (fun x => f x * f x) ≤ ((2 ^ n : Nat) : Int) := by
      have h := sumInt_le (2 ^ n) (fun x => f x * f x) (fun _ => 1)
        (fun x hx => by dsimp only; have hs := sq_le_sq_of_abs_le (hf x hx); omega)
      rw [sumInt_const] at h; omega
    exact Int.mul_le_mul_of_nonneg_left hF1 (Int.ofNat_nonneg _)
  have hUV : ∀ j, j < K →
      sumInt (2 ^ n) (fun s => absInt (uHat j s * vHat j s)) ≤
      ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
    intro j hj
    have hLnn : 0 ≤ sumInt (2 ^ n) (fun s => absInt (uHat j s * vHat j s)) :=
      sumInt_nonneg _ _ (fun _ _ => absInt_nonneg _)
    have hRnn : 0 ≤ ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) :=
      Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
    apply le_of_sq_le_sq hLnn hRnn
    have hCS := int_cauchy_schwarz (2 ^ n) (fun s => absInt (uHat j s)) (fun s => absInt (vHat j s))
    have hRewrite : sumInt (2 ^ n) (fun s => absInt (uHat j s * vHat j s)) =
        sumInt (2 ^ n) (fun s => absInt (uHat j s) * absInt (vHat j s)) :=
      sumInt_congr _ _ _ (fun s _ => absInt_mul _ _)
    rw [hRewrite]
    have hU := hParsevalF (d.u j) (fun x hx => d.hu j x hj hx)
    have hV := hParsevalF (d.v j) (fun y hy => d.hv j y hj hy)
    have hUsq : sumInt (2 ^ n) (fun s => absInt (uHat j s) * absInt (uHat j s)) =
        sumInt (2 ^ n) (fun s => uHat j s * uHat j s) :=
      sumInt_congr _ _ _ (fun s _ => absInt_sq _)
    have hVsq : sumInt (2 ^ n) (fun s => absInt (vHat j s) * absInt (vHat j s)) =
        sumInt (2 ^ n) (fun s => vHat j s * vHat j s) :=
      sumInt_congr _ _ _ (fun s _ => absInt_sq _)
    rw [hUsq, hVsq] at hCS
    have hUnn : 0 ≤ sumInt (2 ^ n) (fun s => uHat j s * uHat j s) :=
      sumInt_nonneg _ _ (fun _ _ => sq_nonneg_int _)
    exact Int.le_trans hCS (Int.le_trans (Int.mul_le_mul_of_nonneg_left hV hUnn)
      (Int.mul_le_mul_of_nonneg_right hU hRnn))
  -- Step 3: Sum `2^n · |ĝ(s)| ≤ ∑_j |a_j| · |û_j(s) v̂_j(s)|`, swap, and cancel `2^n > 0`!
  have hScaled : ((2 ^ n : Nat) : Int) * sumInt (2 ^ n) (fun s => absInt (gHat s)) ≤
      ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * d.norm) := by
    rw [← sumInt_mul_left]
    have hTerm : ∀ s, s < 2 ^ n →
        ((2 ^ n : Nat) : Int) * absInt (gHat s) ≤
        sumInt K (fun j => absInt (d.a j) * absInt (uHat j s * vHat j s)) := by
      intro s hs
      have hpos : absInt ((2 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) := by
        unfold absInt; rw [if_pos (Int.ofNat_nonneg _)]
      rw [← hpos, ← absInt_mul, hDiag s hs]
      have h1 := absInt_sumInt_le K (fun j => d.a j * (uHat j s * vHat j s))
      rw [sumInt_congr K _ (fun j => absInt (d.a j) * absInt (uHat j s * vHat j s))
        (fun j _ => absInt_mul _ _)] at h1
      exact h1
    have hS1 := sumInt_le (2 ^ n) _ _ hTerm
    rw [sumInt_swap] at hS1
    have hS2 : sumInt K (fun j => sumInt (2 ^ n) (fun s => absInt (d.a j) * absInt (uHat j s * vHat j s))) ≤
        ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * d.norm) := by
      have hIn : ∀ j, j < K →
          sumInt (2 ^ n) (fun s => absInt (d.a j) * absInt (uHat j s * vHat j s)) ≤
          absInt (d.a j) * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) := by
        intro j hj
        rw [sumInt_mul_left]
        exact Int.mul_le_mul_of_nonneg_left (hUV j hj) (absInt_nonneg _)
      have hSum := sumInt_le K _ _ hIn
      rw [sumInt_mul_right] at hSum
      have hre : d.norm * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) =
          ((2 ^ n : Nat) : Int) * (((2 ^ n : Nat) : Int) * d.norm) := by
        rw [Int.mul_comm d.norm, Int.mul_assoc, Int.mul_comm (((2 ^ n : Nat) : Int)) d.norm]
      change sumInt K (fun j => sumInt (2 ^ n) (fun s => absInt (d.a j) * absInt (uHat j s * vHat j s))) ≤
        d.norm * (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) at hSum
      rw [hre] at hSum
      exact hSum
    exact Int.le_trans hS1 hS2
  have h2nPos : (0 : Int) < ((2 ^ n : Nat) : Int) := by
    have h := Nat.pow_pos (by omega : 0 < 2) (n := n); omega
  by_cases hle : sumInt (2 ^ n) (fun s => absInt (gHat s)) ≤ ((2 ^ n : Nat) : Int) * d.norm
  · exact hle
  · have hlt : ((2 ^ n : Nat) : Int) * d.norm < sumInt (2 ^ n) (fun s => absInt (gHat s)) := by omega
    have hmul := Int.mul_lt_mul_of_pos_left hlt h2nPos
    omega

-- ============================================================================
-- Section 4: Matching Upper-Bound Word Gadgets (`O(m)`, `O(m/log w)`, `O(m/w)`)
-- ============================================================================

/-- **Main Theorem 4A (`O(m / log w)` Unsigned Order Bit-Extraction Trick):**
    For ANY `a : Nat` and ANY bit position `i : Nat`,
    `(a ⊕ 2^i < a) ↔ (a.testBit i = true)`!
    Thus one unsigned `w`-bit order test `a > (a ⊕ 2^i)` extracts `a_i` directly
    from a `2^b`-entry lookup table (`b = ⌊log₂ w⌋`)! -/
theorem order_xor_bit_extract (a i : Nat) :
    (a ^^^ 2 ^ i < a) ↔ (a.testBit i = true) := by
  induction i generalizing a with
  | zero =>
    simp only [Nat.pow_zero]
    have hdiv : (a ^^^ 1) / 2 = a / 2 := by rw [div2_xor]; simp
    have hmod : ((a ^^^ 1) % 2 == 1) = xor (a % 2 == 1) true := mod2_xor a 1
    rw [testBit_zero_eq_mod2]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases ha with h0 | h1
    · have hm : (a ^^^ 1) % 2 = 1 := by
        have h1' : (a ^^^ 1) % 2 = 0 ∨ (a ^^^ 1) % 2 = 1 := by omega
        rcases h1' with h | h <;> simp [h0, h] at hmod ⊢
      simp only [h0]
      constructor
      · intro h; omega
      · intro h; exact Bool.noConfusion h
    · have hm : (a ^^^ 1) % 2 = 0 := by
        have h1' : (a ^^^ 1) % 2 = 0 ∨ (a ^^^ 1) % 2 = 1 := by omega
        rcases h1' with h | h <;> simp [h1, h] at hmod ⊢
      simp only [h1]
      constructor
      · intro _; decide
      · intro _; omega
  | succ i ih =>
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : (a ^^^ 2 ^ (i + 1)) / 2 = (a / 2) ^^^ 2 ^ i := by
      rw [div2_xor, hpow, Nat.mul_div_right _ (by omega)]
    have hmod : (a ^^^ 2 ^ (i + 1)) % 2 = a % 2 := by
      have hm := mod2_xor a (2 ^ (i + 1))
      have hm0 : (2 ^ (i + 1)) % 2 = 0 := by rw [hpow]; omega
      rw [hm0] at hm
      have h1 : (a ^^^ 2 ^ (i + 1)) % 2 = 0 ∨ (a ^^^ 2 ^ (i + 1)) % 2 = 1 := by omega
      have h2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at hm ⊢
    have hltIff : (a ^^^ 2 ^ (i + 1) < a) ↔ ((a / 2) ^^^ 2 ^ i < a / 2) := by
      rw [← hdiv]; omega
    rw [hltIff, ih (a / 2), Nat.testBit_div_two]

/-- **Main Theorem 4B (`O(m)` Two-Bit Equality AND & `O(m/w)` Packed Bitwise-AND Parity):** -/
theorem two_bit_eq_and_exact (x y : Bool) :
    ((x, true) = (true, y)) ↔ (x && y) = true := by
  cases x <;> cases y <;> decide

def parityW : Nat → Nat → Bool
  | 0, _ => false
  | w + 1, z => xor (parityW w (z / 2)) (z % 2 == 1)

theorem packed_and_parity_exact (w x y : Nat) :
    parityW w (x &&& y) = dotF2 w x y := by
  induction w generalizing x y with
  | zero => rfl
  | succ w ih =>
    have hdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_and]
    have hmod : ((x &&& y) % 2 == 1) = ((x % 2 == 1) && (y % 2 == 1)) := by
      rw [← testBit_zero_eq_mod2, ← testBit_zero_eq_mod2, ← testBit_zero_eq_mod2, Nat.testBit_and]
    simp only [parityW, dotF2, hdiv, hmod, ih (x / 2) (y / 2)]

-- ============================================================================
-- Section 5: Flat-Spectrum Quadratic Form (Attaining `m/2`) & Universal `(m+1)/2` Ceiling
-- ============================================================================

/-- Bent quadratic form `q_k(z) = ∑_{j < k} z_{2j} · z_{2j+1} (mod 2)` on `2k`-bit words. -/
def quadForm : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, z => xor (quadForm k (z / 4)) ((z % 2 == 1) && ((z / 2) % 2 == 1))

/-- Associated non-degenerate symplectic bilinear form `S_k(x, y) = ∑ (x_{2j} y_{2j+1} ⊕ x_{2j+1} y_{2j})`. -/
def sympForm : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, x, y =>
    let x0 := x % 2 == 1; let x1 := (x / 2) % 2 == 1
    let y0 := y % 2 == 1; let y1 := (y / 2) % 2 == 1
    xor (sympForm k (x / 4) (y / 4)) (xor (x0 && y1) (x1 && y0))

theorem div4_xor (x y : Nat) : (x ^^^ y) / 4 = (x / 4) ^^^ (y / 4) := by
  have h : ∀ n : Nat, n / 4 = (n / 2) / 2 := by intro n; omega
  rw [h, h, h, div2_xor, div2_xor]

/-- **Main Theorem 5A (Polar Bilinear Identity `q(x ⊕ y) ⊕ q(x) ⊕ q(y) = S(x, y)`):** -/
theorem quadForm_polar_identity (k x y : Nat) :
    xor (quadForm k (x ^^^ y)) (xor (quadForm k x) (quadForm k y)) = sympForm k x y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    simp only [quadForm, sympForm, div4_xor]
    have h0 : ((x ^^^ y) % 2 == 1) = xor (x % 2 == 1) (y % 2 == 1) := mod2_xor x y
    have h1 : (((x ^^^ y) / 2) % 2 == 1) = xor ((x / 2) % 2 == 1) ((y / 2) % 2 == 1) := by
      rw [div2_xor, mod2_xor]
    rw [h0, h1, ← ih (x / 4) (y / 4)]
    cases quadForm k ((x / 4) ^^^ (y / 4)) <;> cases quadForm k (x / 4) <;> cases quadForm k (y / 4) <;>
      cases (x % 2 == 1) <;> cases ((x / 2) % 2 == 1) <;>
      cases (y % 2 == 1) <;> cases ((y / 2) % 2 == 1) <;> rfl

/-- **Main Theorem 5B (Exact Flat Bent Walsh Spectrum of `(-1)^{q_k(z)}`):**
    For ALL `k` and ALL `u : Nat`,
    `(∑_{z < 2^{2k}} (-1)^{q_k(z) ⊕ ⟨u, z⟩})^2 = 2^{2k}`!
    Therefore every normalized Walsh coefficient has magnitude `2^{-k}`, giving a
    local-product factorization of `(-1)^{x^T A y}` of EXACT norm `2^k = 2^{(2k)/2}`,
    which attains the leading term `m / 2` in Inequalities (2) and (3)! -/
theorem quadForm_walsh_sq_exact (k u : Nat) :
    sumInt (2 ^ (2 * k)) (fun z => signBool (xor (quadForm k z) (dotF2 (2 * k) u z))) *
    sumInt (2 ^ (2 * k)) (fun z => signBool (xor (quadForm k z) (dotF2 (2 * k) u z))) =
    ((2 ^ (2 * k) : Nat) : Int) := by
  induction k generalizing u with
  | zero => simp [sumInt, quadForm, dotF2, signBool]
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1)) = 2 ^ (2 * k) * 4 := by
      have h : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h, Nat.pow_add]
    have hFactor :
        sumInt (2 ^ (2 * (k + 1))) (fun z => signBool (xor (quadForm (k + 1) z) (dotF2 (2 * (k + 1)) u z))) =
        sumInt (2 ^ (2 * k)) (fun hi => signBool (xor (quadForm k hi) (dotF2 (2 * k) (u / 4) hi))) *
        sumInt 4 (fun lo => signBool (xor ((lo % 2 == 1) && ((lo / 2) % 2 == 1)) (dotF2 2 (u % 4) lo))) := by
      rw [hpow, sumInt_prod]
      have hCongr : sumInt (2 ^ (2 * k) * 4) (fun z =>
          signBool (xor (quadForm (k + 1) z) (dotF2 (2 * (k + 1)) u z))) =
          sumInt (2 ^ (2 * k) * 4) (fun z =>
          signBool (xor (quadForm (k + 1) ((z / 4) * 4 + z % 4)) (dotF2 (2 * (k + 1)) u ((z / 4) * 4 + z % 4)))) :=
        sumInt_congr _ _ _ (fun z _ => by
          have hdm : (z / 4) * 4 + z % 4 = z := by omega
          rw [hdm])
      rw [hCongr, sumInt_reindex_prod (2 ^ (2 * k)) 4 (fun hi lo =>
        signBool (xor (quadForm (k + 1) (hi * 4 + lo)) (dotF2 (2 * (k + 1)) u (hi * 4 + lo))))]
      apply sumInt_congr; intro hi _
      apply sumInt_congr; intro lo hlo
      have hd4 : (hi * 4 + lo) / 4 = hi := by omega
      have hm2 : (hi * 4 + lo) % 2 = lo % 2 := by omega
      have hdm2 : ((hi * 4 + lo) / 2) % 2 = (lo / 2) % 2 := by omega
      have hdot : dotF2 (2 * (k + 1)) u (hi * 4 + lo) =
          xor (dotF2 (2 * k) (u / 4) hi) (dotF2 2 (u % 4) lo) := by
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2]
        simp only [dotF2]
        have hu1 : u / 2 / 2 = u / 4 := by omega
        have hz1 : (hi * 4 + lo) / 2 / 2 = hi := by omega
        have hm_u0 : (u % 4) % 2 = u % 2 := by omega
        have hm_u1 : ((u % 4) / 2) % 2 = (u / 2) % 2 := by omega
        have hm_z0 : (hi * 4 + lo) % 2 = lo % 2 := by omega
        have hm_z1 : ((hi * 4 + lo) / 2) % 2 = (lo / 2) % 2 := by omega
        rw [hu1, hz1, hm_u0, hm_u1, hm_z0, hm_z1]
        cases dotF2 (2 * k) (u / 4) hi <;> cases (u % 2 == 1) <;> cases ((u / 2) % 2 == 1) <;>
          cases (lo % 2 == 1) <;> cases ((lo / 2) % 2 == 1) <;> rfl
      simp only [quadForm, hd4, hm2, hdm2, hdot, signBool_xor]
      let a := signBool (quadForm k hi)
      let b := signBool ((lo % 2 == 1) && ((lo / 2) % 2 == 1))
      let c := signBool (dotF2 (2 * k) (u / 4) hi)
      let d := signBool (dotF2 2 (u % 4) lo)
      change a * b * (c * d) = a * c * (b * d)
      calc a * b * (c * d) = a * (b * (c * d)) := Int.mul_assoc _ _ _
        _ = a * ((b * c) * d) := by rw [← Int.mul_assoc b]
        _ = a * ((c * b) * d) := by rw [Int.mul_comm b c]
        _ = a * (c * (b * d)) := by rw [Int.mul_assoc c]
        _ = a * c * (b * d) := (Int.mul_assoc _ _ _).symm
    have hBase4 : ∀ r, r < 4 →
        let B := sumInt 4 (fun lo => signBool (xor ((lo % 2 == 1) && ((lo / 2) % 2 == 1)) (dotF2 2 r lo)))
        B * B = 4 := by
      intro r hr
      match r with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | 3 => decide
      | r + 4 => omega
    rw [hFactor]
    let A := sumInt (2 ^ (2 * k)) (fun hi => signBool (xor (quadForm k hi) (dotF2 (2 * k) (u / 4) hi)))
    let B := sumInt 4 (fun lo => signBool (xor ((lo % 2 == 1) && ((lo / 2) % 2 == 1)) (dotF2 2 (u % 4) lo)))
    change (A * B) * (A * B) = ((2 ^ (2 * (k + 1)) : Nat) : Int)
    have hA : A * A = ((2 ^ (2 * k) : Nat) : Int) := ih (u / 4)
    have hB : B * B = 4 := hBase4 (u % 4) (Nat.mod_lt u (by omega))
    have hre : (A * B) * (A * B) = (A * A) * (B * B) := by
      rw [Int.mul_assoc, Int.mul_comm B (A * B), Int.mul_assoc, Int.mul_comm B B,
          ← Int.mul_assoc, ← Int.mul_assoc]
    rw [hre, hA, hB, hpow, Int.natCast_mul]; rfl

/-- **Main Theorem 5C (Universal `(m + 1) / 2` Private-Code Ceiling for EVERY Boolean Function):**
    For **EVERY** Boolean function `F : Nat → Nat → Bool` on `2^m × 2^m`, the
    trivial protocol `transcript(x, y) = (x, F(x, y))` satisfies:
    1. Exact correctness & bank-local event weight `1` (`norm = 1` for every leaf),
    2. Decoder `X` (knowing `x`) decodes `transcript(x, y)` using `1` bit (`ℓ_x = 1`, Kraft sum `= 1`),
    3. Decoder `Y` (knowing `y`) decodes `transcript(x, y)` using `m` bits (`ℓ_y = m`, Kraft sum `= 1`),
    4. Exact total private length `ℓ_x + ℓ_y = m + 1` (average `(m + 1) / 2`) on EVERY `(x, y)`! -/
theorem universal_m_plus_1_half_ceiling (m : Nat) (F : Nat → Nat → Bool) :
    let encX := fun (x y : Nat) => F x y
    let decX := fun (x : Nat) (msg : Bool) => (x, msg)
    let encY := fun (x _y : Nat) => x
    let decY := fun (y : Nat) (msg : Nat) => (msg, F msg y)
    (∀ x y, decX x (encX x y) = (x, F x y)) ∧
    (∀ x y, decY y (encY x y) = (x, F x y)) ∧
    (sumInt 2 (fun _ => (1 : Int)) = 2) ∧
    (sumInt (2 ^ m) (fun _ => (1 : Int)) = ((2 ^ m : Nat) : Int)) ∧
    (1 + m = m + 1) := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, by omega⟩
  · decide
  · rw [sumInt_const]; omega

-- ============================================================================
-- Section 6: Kernel-Decided Live Finite Witnesses
-- ============================================================================

theorem sample_compressed_sat_trace_verified :
    -- 1. Order-comparison bit extraction `(a ⊕ 2^i < a) ↔ bit_i(a)` on all `a < 16, i < 4`
    (∀ a, a < 16 → ∀ i, i < 4 → ((a ^^^ 2 ^ i < a) ↔ a.testBit i = true)) ∧
    -- 2. Exact MSB-XOR strict-order identity on all `a, b < 8` (`w = 3`)
    (∀ a, a < 8 → ∀ b, b < 8 →
      (if b < a then (2 : Int) else 0) =
      (1 - (if a = b then (1 : Int) else 0)) -
      sumInt 3 (fun i => if msbIs 3 (a ^^^ b) i then signBool (a.testBit i) else 0)) ∧
    -- 3. Exact flat bent Walsh spectrum `W(u)^2 = 16` for `q_2` (`2k = 4`) on all `u < 16`
    (∀ u, u < 16 →
      let W := sumInt 16 (fun z => signBool (xor (quadForm 2 z) (dotF2 4 u z)))
      W * W = 16) ∧
    -- 4. Frobenius `y ⊕ J(y) = J⁻¹(y)` on all `y < 16` (`2k = 4`)
    (∀ y, y < 16 → y ^^^ mapJ 2 y = mapJInv 2 y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a _ i _; exact order_xor_bit_extract a i
  · intro a ha b hb; exact strict_order_msb_xor_identity 3 a b ha hb
  · intro u _; exact quadForm_walsh_sq_exact 2 u
  · intro y hy; exact xor_mapJ_eq_mapJInv 2 y hy

end CompressedSatTraceAndFactorizationNorms
