/-
  RouteAValiantDepthReductionAndMobiusRigidity.lean
  Batch 201 (Wave 34 Moonshot #1 — Original Route A Non-Subadditive Investigation)

  Pure Lean 4.19.0 core formalization (zero external dependencies, zero
  non-constructive choice, zero extra postulates) proving four connected
  theorems at the heart of Route A's non-subadditive frontier:

    1. **Exact Integer Binomial Theorem & Chernoff Tail Bounds:**
       `∑_{j=0}^d C(d,j) a^j b^{d-j} = (a+b)^d`, exact integer lower-tail bound
       `a^k b^{d-k} ∑_{j≤k} C(d,j) ≤ (a+b)^d`, and exact integer weighted
       upper-tail bound `p^k ∑_{j≥k} C(d,j) q^{d-j} ≤ (p+q)^d`.

    2. **Valiant's Constructive Bit-Transition DAG Depth-Reduction Theorem:**
       Exact `msbDiff` and `dropBlock` bit-deletion compression: for any DAG
       with vertex levels `< 2^k` and `q * s ≤ k` (`q, s ≥ 1`), there
       constructively exists a block of `s` bit positions whose cut set `C`
       satisfies `q * |C| ≤ |E|` AND every surviving edge strictly compresses
       into `[0, 2^{k-s})`!

    3. **Valiant's Linear-Circuit-to-Rigidity Bridge & Constructive Rigid-Matrix
       Existence Over `𝔽_2`:**
       - Every fan-in-2 XOR circuit of depth `< 2^k` with `|E| < q * (r + 1)`
         edges computes an `N × N` `𝔽_2`-matrix `M = L ⊕ R` with
         `rank_{𝔽_2}(L) ≤ r` and per-row sparsity `rowNnz(R) ≤ 2^{2^{k-s}}`.
       - Conversely, any `(r, 2^{2^{k-s}})`-row-rigid `𝔽_2`-matrix requires
         `≥ q * (r + 1)` edges at depth `< 2^k`.
       - Constructive finite counting existence: whenever
         `2^{2 N r} * (∑_{j≤s} C(N,j))^N < 2^{N^2}`, an `(r, s)`-row-rigid
         `N × N` `𝔽_2`-matrix constructively exists!

    4. **ORIGINAL ROUTE A DISCOVERY — Exact `𝔽_2` Möbius-Cutoff Non-Rigidity
       of ALL Symmetric Inner-Product Matrices (Including `[⟨x, y⟩ ≡ 0 (mod 3)]`):**
       From the exact `𝔽_2` Möbius diagonalization
       `M_g(x, y) = ⨁_{S ⊆ x ∩ y} mobiusF2 g |S|`, truncating at weight `k`
       constructs `M_g = L_k ⊕ R_k` with:
         - `rank_{𝔽_2}(L_k) ≤ ∑_{j=0}^k C(d, j)`,
         - `R_k(x, y) = false` whenever `|x ∧ y| ≤ k`, and
         - `totalNnz(R_k) ≤ ∑_{j=k+1}^d C(d, j) * 3^{d - j}`!
       Exact zero-float exponential separations:
         - At `d = 5m, k = 2m` (`N = 32^m`, `N^2 = 1024^m`):
           `108^m * rank(L_{2m}) ≤ 3125^m` (`rank < 29^m`) AND
           `4^m * totalNnz(R_{2m}) ≤ 3125^m` (`nnz < 782^m`)!
         - At `d = 2m, k = m` (`N = 4^m`, `N^2 = 16^m`):
           `totalNnz(R_m) ≤ 12^m = N^{1.7925}`!
-/

namespace RouteAValiantMobiusRigidity

-- ============================================================================
-- SECTION 0: Shared Primitives, Exact Binomial Theorem, & Integer Chernoff Bounds
-- ============================================================================

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_add (f g : Nat → Nat) :
    ∀ n, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n
  | 0 => rfl
  | n + 1 => by
      simp only [sumRange, sumRange_add f g n]
      omega

theorem sumRange_const (c : Nat) :
    ∀ n, sumRange (fun _ => c) n = n * c
  | 0 => by simp [sumRange]
  | n + 1 => by
      simp only [sumRange, sumRange_const c n, Nat.succ_mul]

theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) :
    ∀ n, sumRange (fun i => c * f i) n = c * sumRange f n
  | 0 => by simp [sumRange]
  | n + 1 => by
      simp only [sumRange, sumRange_mul_left c f n, Nat.mul_add]

theorem sumRange_mul_right (c : Nat) (f : Nat → Nat) :
    ∀ n, sumRange (fun i => f i * c) n = sumRange f n * c
  | 0 => by simp [sumRange]
  | n + 1 => by
      simp only [sumRange, sumRange_mul_right c f n, Nat.add_mul]

theorem sumRange_mono {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange f n ≤ sumRange g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [sumRange]
      exact Nat.add_le_add
        (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h n (Nat.lt_succ_self n))

theorem sumRange_congr {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumRange]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumRange_le_of_le (f : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    sumRange f m ≤ sumRange f n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      simp only [sumRange]
      omega

theorem sumRange_shift (f : Nat → Nat) (n : Nat) :
    sumRange f (n + 1) = f 0 + sumRange (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
      change sumRange f (n + 1) + f (n + 1) = f 0 + (sumRange (fun i => f (i + 1)) n + f (n + 1))
      rw [ih]
      omega

def finSum (n : Nat) (f : Fin n → Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => finSum m (fun i => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

def finXor (n : Nat) (f : Fin n → Bool) : Bool :=
  match n with
  | 0 => false
  | m + 1 => xor (finXor m (fun i => f i.castSucc)) (f ⟨m, Nat.lt_succ_self m⟩)

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSum, ih]

theorem finSum_one (n : Nat) : finSum n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSum, ih]

theorem div_le_div_right_pure {a b c : Nat} (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
    by_cases hle : a / c ≤ b / c
    · exact hle
    · exfalso
      have hgt : b / c + 1 ≤ a / c := Nat.lt_of_not_ge hle
      have ha := Nat.div_add_mod a c
      have hb := Nat.div_add_mod b c
      have hmb : b % c < c := Nat.mod_lt b hcpos
      have hmul : c * (b / c + 1) ≤ c * (a / c) := Nat.mul_le_mul_left c hgt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      simp only [finSum]
      exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem finXor_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    finXor n f = finXor n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finXor]
      rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finXor_false (n : Nat) : finXor n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finXor, ih]

theorem finXor_xor {n : Nat} (f g : Fin n → Bool) :
    finXor n (fun i => xor (f i) (g i)) = xor (finXor n f) (finXor n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finXor]
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      cases finXor n (fun i => f i.castSucc) <;>
        cases finXor n (fun i => g i.castSucc) <;>
        cases f ⟨n, Nat.lt_succ_self n⟩ <;>
        cases g ⟨n, Nat.lt_succ_self n⟩ <;> rfl

theorem finXor_and_left {n : Nat} (b : Bool) (f : Fin n → Bool) :
    finXor n (fun i => b && f i) = (b && finXor n f) := by
  cases b with
  | false =>
      simp only [Bool.false_and]
      exact finXor_false n
  | true =>
      simp only [Bool.true_and]

theorem finXor_swap {m n : Nat} (f : Fin m → Fin n → Bool) :
    finXor m (fun i => finXor n (fun j => f i j)) =
    finXor n (fun j => finXor m (fun i => f i j)) := by
  induction m with
  | zero =>
      simp only [finXor]
      exact (finXor_false n).symm
  | succ m ih =>
      simp only [finXor]
      rw [ih (fun i j => f i.castSucc j)]
      rw [← finXor_xor]

theorem pow_mono_base {a b : Nat} (h : a ≤ b) : ∀ e, a ^ e ≤ b ^ e
  | 0 => Nat.le_refl 1
  | e + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul (pow_mono_base h e) h

theorem pow_mono_exp {p : Nat} (hp : 1 ≤ p) {i j : Nat} (hij : i ≤ j) :
    p ^ i ≤ p ^ j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      rw [Nat.pow_succ]
      have h1 : p ^ m * 1 ≤ p ^ m * p := Nat.mul_le_mul_left (p ^ m) hp
      omega

theorem pow_pos_of_pos {b : Nat} (hb : 0 < b) : ∀ e, 0 < b ^ e
  | 0 => Nat.zero_lt_one
  | e + 1 => by
      rw [Nat.pow_succ]
      exact Nat.mul_pos (pow_pos_of_pos hb e) hb

theorem pow2_pos (e : Nat) : 0 < 2 ^ e :=
  pow_pos_of_pos (by decide) e

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt : ∀ n k, n < k → binom n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
      simp only [binom]
      rw [binom_eq_zero_of_lt n k (by omega), binom_eq_zero_of_lt n (k + 1) (by omega)]

theorem binom_self : ∀ n, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [binom, binom_self n, binom_eq_zero_of_lt n (n + 1) (Nat.lt_succ_self n)]

/-- Exact Binomial Theorem in pure core Lean: `∑_{j=0}^d C(d,j) a^j b^{d-j} = (a+b)^d`. -/
theorem binom_theorem (a b : Nat) :
    ∀ d, sumRange (fun j => binom d j * a ^ j * b ^ (d - j)) (d + 1) = (a + b) ^ d
  | 0 => by simp [sumRange, binom]
  | d + 1 => by
      have ih := binom_theorem a b d
      rw [sumRange_shift]
      simp only [binom, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.sub_zero]
      -- Split sumRange over j = 0..d of (binom d j + binom d (j+1)) * a^(j+1) * b^(d - j)
      have hsplit :
          sumRange (fun j => (binom d j + binom d (j + 1)) * a ^ (j + 1) * b ^ (d + 1 - (j + 1))) (d + 1) =
          sumRange (fun j => binom d j * a ^ (j + 1) * b ^ (d - j)) (d + 1) +
          sumRange (fun j => binom d (j + 1) * a ^ (j + 1) * b ^ (d - j)) (d + 1) := by
        rw [← sumRange_add]
        apply sumRange_congr
        intro j _
        have hsub : d + 1 - (j + 1) = d - j := Nat.succ_sub_succ d j
        rw [hsub, Nat.add_mul, Nat.add_mul]
      rw [hsplit]
      -- First sum = a * (a + b)^d
      have hfirst :
          sumRange (fun j => binom d j * a ^ (j + 1) * b ^ (d - j)) (d + 1) =
          a * (a + b) ^ d := by
        rw [← ih, ← sumRange_mul_left]
        apply sumRange_congr
        intro j _
        rw [Nat.pow_succ]
        rw [Nat.mul_comm (a ^ j) a, ← Nat.mul_assoc (binom d j) a (a ^ j),
            Nat.mul_comm (binom d j) a, Nat.mul_assoc a (binom d j) (a ^ j),
            Nat.mul_assoc a (binom d j * a ^ j) (b ^ (d - j))]
      -- Second sum + b^(d+1) = b * (a + b)^d
      have hsecond :
          b ^ (d + 1) + sumRange (fun j => binom d (j + 1) * a ^ (j + 1) * b ^ (d - j)) (d + 1) =
          b * (a + b) ^ d := by
        have hdrop :
            sumRange (fun j => binom d (j + 1) * a ^ (j + 1) * b ^ (d - j)) (d + 1) =
            sumRange (fun j => binom d (j + 1) * a ^ (j + 1) * b ^ (d - j)) d := by
          simp only [sumRange, binom_eq_zero_of_lt d (d + 1) (Nat.lt_succ_self d),
            Nat.zero_mul, Nat.add_zero]
        rw [hdrop, ← ih, ← sumRange_mul_left, sumRange_shift]
        simp only [binom, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.sub_zero]
        have hhead : b ^ (d + 1) = b * b ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hhead]
        congr 1
        apply sumRange_congr
        intro j hj
        have hpowb : b * b ^ (d - (j + 1)) = b ^ (d - j) := by
          have heq : d - j = (d - (j + 1)) + 1 := by omega
          rw [heq, Nat.pow_succ, Nat.mul_comm]
        rw [← hpowb]
        rw [Nat.mul_left_comm (binom d (j + 1) * a ^ (j + 1)) b (b ^ (d - (j + 1)))]
      rw [hfirst]
      have hrhs : (a + b) ^ (d + 1) = a * (a + b) ^ d + b * (a + b) ^ d := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.add_mul]
      omega

/--
  Exact Integer Lower-Tail Chernoff Bound:
  For ALL `k ≤ d` and `a ≤ b`:
    `a ^ k * b ^ (d - k) * (∑_{j=0}^k C(d, j)) ≤ (a + b) ^ d`.
-/
theorem binom_lower_tail_bound (d k a b : Nat) (hk : k ≤ d) (hab : a ≤ b) :
    a ^ k * b ^ (d - k) * sumRange (fun j => binom d j) (k + 1) ≤ (a + b) ^ d := by
  rw [← sumRange_mul_left, ← binom_theorem a b d]
  have h1 :
      sumRange (fun j => a ^ k * b ^ (d - k) * binom d j) (k + 1) ≤
      sumRange (fun j => binom d j * a ^ j * b ^ (d - j)) (k + 1) := by
    apply sumRange_mono
    intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ hj
    have hpow_ab : a ^ (k - j) ≤ b ^ (k - j) := pow_mono_base hab (k - j)
    have hak : a ^ k = a ^ j * a ^ (k - j) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hbd : b ^ (d - j) = b ^ (k - j) * b ^ (d - k) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hcore : a ^ k * b ^ (d - k) ≤ a ^ j * b ^ (d - j) := by
      rw [hak, hbd, Nat.mul_assoc (a ^ j) (a ^ (k - j)) (b ^ (d - k))]
      exact Nat.mul_le_mul_left (a ^ j) (Nat.mul_le_mul_right (b ^ (d - k)) hpow_ab)
    calc
      a ^ k * b ^ (d - k) * binom d j
        = binom d j * (a ^ k * b ^ (d - k)) := Nat.mul_comm _ _
      _ ≤ binom d j * (a ^ j * b ^ (d - j)) := Nat.mul_le_mul_left _ hcore
      _ = binom d j * a ^ j * b ^ (d - j) := (Nat.mul_assoc _ _ _).symm
  exact Nat.le_trans h1 (sumRange_le_of_le _ (Nat.succ_le_succ hk))

/--
  Exact Integer Weighted Upper-Tail Chernoff Bound:
  For ALL `k ≤ d` and `1 ≤ p`:
    `p ^ k * (∑_{j=k}^d C(d, j) * q^{d - j}) ≤ (p + q) ^ d`.
-/
theorem binom_upper_tail_weighted_bound (d k p q : Nat) (hp : 1 ≤ p) :
    p ^ k * sumRange (fun j => if k ≤ j then binom d j * q ^ (d - j) else 0) (d + 1) ≤
      (p + q) ^ d := by
  rw [← sumRange_mul_left, ← binom_theorem p q d]
  apply sumRange_mono
  intro j _
  by_cases hkj : k ≤ j
  · rw [if_pos hkj]
    have hpow : p ^ k ≤ p ^ j := pow_mono_exp hp hkj
    calc
      p ^ k * (binom d j * q ^ (d - j))
        = binom d j * p ^ k * q ^ (d - j) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (p ^ k) (binom d j)]
      _ ≤ binom d j * p ^ j * q ^ (d - j) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
  · rw [if_neg hkj, Nat.mul_zero]
    exact Nat.zero_le _

/-- Strict-inequality upper-tail corollary (`j > k` is bounded by `j ≥ k`). -/
theorem binom_strict_upper_tail_weighted_bound (d k p q : Nat) (hp : 1 ≤ p) :
    p ^ k * sumRange (fun j => if k < j then binom d j * q ^ (d - j) else 0) (d + 1) ≤
      (p + q) ^ d := by
  have hle :
      sumRange (fun j => if k < j then binom d j * q ^ (d - j) else 0) (d + 1) ≤
      sumRange (fun j => if k ≤ j then binom d j * q ^ (d - j) else 0) (d + 1) := by
    apply sumRange_mono
    intro j _
    by_cases hlt : k < j
    · rw [if_pos hlt, if_pos (Nat.le_of_lt hlt)]
      exact Nat.le_refl _
    · rw [if_neg hlt]
      exact Nat.zero_le _
  exact Nat.le_trans (Nat.mul_le_mul_left (p ^ k) hle)
    (binom_upper_tail_weighted_bound d k p q hp)

/-- Concrete Exponential Rank Bound at `d = 5m, k = 2m`: `108^m * ∑_{j≤2m} C(5m,j) ≤ 3125^m`. -/
theorem lower_tail_5m_2m (m : Nat) :
    108 ^ m * sumRange (fun j => binom (5 * m) j) (2 * m + 1) ≤ 3125 ^ m := by
  have h := binom_lower_tail_bound (5 * m) (2 * m) 2 3 (by omega) (by decide)
  have hbase : 2 ^ (2 * m) * 3 ^ (5 * m - 2 * m) = 108 ^ m := by
    have hsub : 5 * m - 2 * m = 3 * m := by omega
    rw [hsub, Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  have hrhs : (2 + 3) ^ (5 * m) = 3125 ^ m := by
    rw [Nat.pow_mul]
  rw [hbase, hrhs] at h
  exact h

/-- Concrete Exponential Sparsity Bound at `d = 5m, k = 2m`: `4^m * ∑_{j>2m} C(5m,j) 3^{5m-j} ≤ 3125^m`. -/
theorem upper_tail_5m_2m (m : Nat) :
    4 ^ m * sumRange (fun j => if 2 * m < j then binom (5 * m) j * 3 ^ (5 * m - j) else 0)
      (5 * m + 1) ≤ 3125 ^ m := by
  have h := binom_strict_upper_tail_weighted_bound (5 * m) (2 * m) 2 3 (by decide)
  have hbase : 2 ^ (2 * m) = 4 ^ m := by rw [Nat.pow_mul]
  have hrhs : (2 + 3) ^ (5 * m) = 3125 ^ m := by rw [Nat.pow_mul]
  rw [hbase, hrhs] at h
  exact h

/-- Sharp Half-Cut Sparsity Bound at `d = 2m, k = m`: `∑_{j>m} C(2m,j) 3^{2m-j} ≤ 12^m` (vs `N^2 = 16^m`). -/
theorem upper_tail_2m_m (m : Nat) :
    sumRange (fun j => if m < j then binom (2 * m) j * 3 ^ (2 * m - j) else 0)
      (2 * m + 1) ≤ 12 ^ m := by
  have h := binom_strict_upper_tail_weighted_bound (2 * m) m 3 3 (by decide)
  have hrhs : (3 + 3) ^ (2 * m) = 3 ^ m * 12 ^ m := by
    rw [Nat.pow_mul, ← Nat.mul_pow]
  rw [hrhs] at h
  exact Nat.le_of_mul_le_mul_left h (pow_pos_of_pos (by decide) m)


-- ============================================================================
-- SECTION 1: Valiant's Constructive Bit-Transition DAG Depth-Reduction Theorem
-- ============================================================================

section ValiantDepthReduction

/-- Highest bit index `< k` where `a` and `b` differ. -/
def msbDiff : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
      if (a / 2 ^ k) % 2 ≠ (b / 2 ^ k) % 2 then k else msbDiff k a b

theorem msbDiff_lt : ∀ k a b, 0 < k → msbDiff k a b < k
  | 0, _, _, h => by omega
  | 1, a, b, _ => by
      simp only [msbDiff]
      split <;> omega
  | k + 2, a, b, _ => by
      simp only [msbDiff]
      by_cases h : (a / 2 ^ (k + 1)) % 2 ≠ (b / 2 ^ (k + 1)) % 2
      · rw [if_pos h]
        exact Nat.lt_succ_self (k + 1)
      · rw [if_neg h]
        exact Nat.lt_succ_of_lt (msbDiff_lt (k + 1) a b (Nat.zero_lt_succ k))

theorem div_pow2_succ (x j : Nat) : x / 2 ^ (j + 1) = (x / 2 ^ j) / 2 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem div_pow2_eq_of_lt {a b k : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a / 2 ^ k = b / 2 ^ k := by
  rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]

theorem mod_pow2_lt_iff {a b j : Nat}
    (hdiv : a / 2 ^ j = b / 2 ^ j) :
    a < b ↔ a % 2 ^ j < b % 2 ^ j := by
  have ha := Nat.div_add_mod a (2 ^ j)
  have hb := Nat.div_add_mod b (2 ^ j)
  rw [hdiv] at ha
  omega

/--
  Exact MSB-Difference Specification:
  If `a < b < 2^k`, let `m = msbDiff k a b`. Then:
    (1) `m < k`,
    (2) `a / 2^(m + 1) = b / 2^(m + 1)`, and
    (3) `(a / 2^m) % 2 = 0` and `(b / 2^m) % 2 = 1`.
-/
theorem msbDiff_spec :
    ∀ k a b, a < b → b < 2 ^ k →
      let m := msbDiff k a b
      m < k ∧ a / 2 ^ (m + 1) = b / 2 ^ (m + 1) ∧
      (a / 2 ^ m) % 2 = 0 ∧ (b / 2 ^ m) % 2 = 1
  | 0, a, b, hab, hb => by simp at hb; omega
  | k + 1, a, b, hab, hb => by
      dsimp only [msbDiff]
      have ha : a < 2 ^ (k + 1) := Nat.lt_trans hab hb
      have hdiv_top : a / 2 ^ (k + 1) = b / 2 ^ (k + 1) := div_pow2_eq_of_lt ha hb
      by_cases hbit : (a / 2 ^ k) % 2 ≠ (b / 2 ^ k) % 2
      · rw [if_pos hbit]
        have ha2 : a / 2 ^ k < 2 := by
          have hp := pow2_pos k
          have : a < 2 ^ k * 2 := by rw [← Nat.pow_succ]; exact ha
          exact (Nat.div_lt_iff_lt_mul hp).2 (by omega)
        have hb2 : b / 2 ^ k < 2 := by
          have hp := pow2_pos k
          have : b < 2 ^ k * 2 := by rw [← Nat.pow_succ]; exact hb
          exact (Nat.div_lt_iff_lt_mul hp).2 (by omega)
        have hle : a / 2 ^ k ≤ b / 2 ^ k := div_le_div_right_pure (Nat.le_of_lt hab)
        have ham : (a / 2 ^ k) % 2 = a / 2 ^ k := Nat.mod_eq_of_lt ha2
        have hbm : (b / 2 ^ k) % 2 = b / 2 ^ k := Nat.mod_eq_of_lt hb2
        refine ⟨Nat.lt_succ_self k, hdiv_top, ?_, ?_⟩ <;> omega
      · rw [if_neg hbit]
        have heq_bit : (a / 2 ^ k) % 2 = (b / 2 ^ k) % 2 := by
          by_cases h1 : (a / 2 ^ k) % 2 = (b / 2 ^ k) % 2
          · exact h1
          · exact False.elim (hbit h1)
        have ha2 : a / 2 ^ k < 2 := by
          have hp := pow2_pos k
          have : a < 2 ^ k * 2 := by rw [← Nat.pow_succ]; exact ha
          exact (Nat.div_lt_iff_lt_mul hp).2 (by omega)
        have hb2 : b / 2 ^ k < 2 := by
          have hp := pow2_pos k
          have : b < 2 ^ k * 2 := by rw [← Nat.pow_succ]; exact hb
          exact (Nat.div_lt_iff_lt_mul hp).2 (by omega)
        have ham : (a / 2 ^ k) % 2 = a / 2 ^ k := Nat.mod_eq_of_lt ha2
        have hbm : (b / 2 ^ k) % 2 = b / 2 ^ k := Nat.mod_eq_of_lt hb2
        have hdiv_k : a / 2 ^ k = b / 2 ^ k := by omega
        have hmod_lt : a % 2 ^ k < b % 2 ^ k := (mod_pow2_lt_iff hdiv_k).1 hab
        have hbmod : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (pow2_pos k)
        have hmsb_mod : ∀ t x y, t ≤ k → msbDiff t x y = msbDiff t (x % 2 ^ k) (y % 2 ^ k) := by
          intro t
          induction t with
          | zero => intro _ _ _; rfl
          | succ t iht =>
              intro x y htk
              simp only [msbDiff]
              have hdiv_mod : ∀ z, ((z % 2 ^ k) / 2 ^ t) % 2 = (z / 2 ^ t) % 2 := by
                intro z
                have hk_split : 2 ^ k = 2 ^ (t + 1) * 2 ^ (k - (t + 1)) := by
                  rw [← Nat.pow_add]; congr 1; omega
                have hdiv_split : 2 ^ (t + 1) = 2 ^ t * 2 := Nat.pow_succ 2 t
                have h1 : (z % 2 ^ k) % 2 ^ (t + 1) = z % 2 ^ (t + 1) := by
                  rw [hk_split]
                  exact Nat.mod_mul_right_mod z (2 ^ (t + 1)) (2 ^ (k - (t + 1)))
                have h2 : ∀ u, (u / 2 ^ t) % 2 = (u % (2 ^ t * 2)) / 2 ^ t := by
                  intro u
                  have hp := pow2_pos t
                  have hd := Nat.div_add_mod u (2 ^ t)
                  have hd2 := Nat.div_add_mod (u / 2 ^ t) 2
                  have hlt_m : u % 2 ^ t < 2 ^ t := Nat.mod_lt u hp
                  have hmod_eq : u % (2 ^ t * 2) = 2 ^ t * ((u / 2 ^ t) % 2) + u % 2 ^ t := by
                    have hstep : 2 ^ t * (u / 2 ^ t) + u % 2 ^ t =
                        2 ^ t * (2 * ((u / 2 ^ t) / 2) + (u / 2 ^ t) % 2) + u % 2 ^ t :=
                      congrArg (fun v => 2 ^ t * v + u % 2 ^ t) hd2.symm
                    have hrepr : u = (2 ^ t * 2) * ((u / 2 ^ t) / 2) +
                        (2 ^ t * ((u / 2 ^ t) % 2) + u % 2 ^ t) := by
                      calc
                        u = 2 ^ t * (u / 2 ^ t) + u % 2 ^ t := hd.symm
                        _ = 2 ^ t * (2 * ((u / 2 ^ t) / 2) + (u / 2 ^ t) % 2) + u % 2 ^ t := hstep
                        _ = (2 ^ t * 2) * ((u / 2 ^ t) / 2) +
                              (2 ^ t * ((u / 2 ^ t) % 2) + u % 2 ^ t) := by
                              rw [Nat.mul_add, Nat.mul_assoc (2 ^ t) 2, Nat.add_assoc]
                    have hrem_lt : 2 ^ t * ((u / 2 ^ t) % 2) + u % 2 ^ t < 2 ^ t * 2 := by
                      have hm2 : (u / 2 ^ t) % 2 < 2 := Nat.mod_lt _ (by decide)
                      have hle1 : (u / 2 ^ t) % 2 ≤ 1 := by omega
                      have hmul : 2 ^ t * ((u / 2 ^ t) % 2) ≤ 2 ^ t * 1 :=
                        Nat.mul_le_mul_left _ hle1
                      omega
                    conv => lhs; rw [hrepr]
                    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
                  rw [hmod_eq, Nat.mul_add_div hp, Nat.div_eq_of_lt hlt_m, Nat.add_zero]
                rw [h2 (z % 2 ^ k), h2 z, ← hdiv_split, h1]
              rw [hdiv_mod x, hdiv_mod y]
              split
              · rfl
              · exact iht x y (Nat.le_of_lt htk)
        have ih := msbDiff_spec k (a % 2 ^ k) (b % 2 ^ k) hmod_lt hbmod
        dsimp only at ih
        rw [← hmsb_mod k a b (Nat.le_refl k)] at ih
        rcases ih with ⟨hm_lt, hm_div, hm_a, hm_b⟩
        have hlift_div : ∀ r z, r ≤ k →
            z / 2 ^ r = (z / 2 ^ k) * 2 ^ (k - r) + (z % 2 ^ k) / 2 ^ r := by
          intro r z hrk
          have hpow : 2 ^ k = 2 ^ r * 2 ^ (k - r) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hrepr : z = 2 ^ r * ((z / 2 ^ k) * 2 ^ (k - r)) + z % 2 ^ k := by
            have hd := Nat.div_add_mod z (2 ^ k)
            calc
              z = 2 ^ k * (z / 2 ^ k) + z % 2 ^ k := hd.symm
              _ = (2 ^ r * 2 ^ (k - r)) * (z / 2 ^ k) + z % 2 ^ k := by rw [hpow]
              _ = 2 ^ r * ((z / 2 ^ k) * 2 ^ (k - r)) + z % 2 ^ k := by
                    rw [Nat.mul_assoc (2 ^ r), Nat.mul_comm (2 ^ (k - r)) (z / 2 ^ k)]
          conv => lhs; rw [hrepr]
          rw [Nat.mul_add_div (pow2_pos r)]
        have hdiv_m1 : a / 2 ^ (msbDiff k a b + 1) = b / 2 ^ (msbDiff k a b + 1) := by
          rw [hlift_div (msbDiff k a b + 1) a hm_lt,
              hlift_div (msbDiff k a b + 1) b hm_lt,
              hdiv_k, hm_div]
        have hbit_m : ∀ z, (z / 2 ^ msbDiff k a b) % 2 = ((z % 2 ^ k) / 2 ^ msbDiff k a b) % 2 := by
          intro z
          rw [hlift_div (msbDiff k a b) z (Nat.le_of_lt hm_lt)]
          have h2div : 2 ^ (k - msbDiff k a b) = 2 * 2 ^ (k - msbDiff k a b - 1) := by
            have heq : k - msbDiff k a b = (k - msbDiff k a b - 1) + 1 := by omega
            conv => lhs; rw [heq]
            rw [Nat.pow_succ, Nat.mul_comm]
          have heq2 : (z / 2 ^ k) * 2 ^ (k - msbDiff k a b) =
              2 * ((z / 2 ^ k) * 2 ^ (k - msbDiff k a b - 1)) := by
            rw [h2div, Nat.mul_left_comm]
          rw [heq2, Nat.mul_add_mod]
        refine ⟨Nat.lt_succ_of_lt hm_lt, hdiv_m1, ?_, ?_⟩
        · rw [hbit_m a]; exact hm_a
        · rw [hbit_m b]; exact hm_b

/--
  Valiant Block Bit-Deletion Map:
  Deletes the contiguous block of `s` bits `[lo, lo + s)` from `x`.
-/
def dropBlock (lo s x : Nat) : Nat :=
  (x / 2 ^ (lo + s)) * 2 ^ lo + (x % 2 ^ lo)

theorem dropBlock_lt (lo s k x : Nat) (hlos : lo + s ≤ k) (hx : x < 2 ^ k) :
    dropBlock lo s x < 2 ^ (k - s) := by
  unfold dropBlock
  have hpow1 : 2 ^ k = 2 ^ (lo + s) * 2 ^ (k - (lo + s)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv_lt : x / 2 ^ (lo + s) < 2 ^ (k - (lo + s)) := by
    rw [hpow1] at hx
    exact (Nat.div_lt_iff_lt_mul (pow2_pos (lo + s))).2 (by rw [Nat.mul_comm]; exact hx)
  have hmod_lt : x % 2 ^ lo < 2 ^ lo := Nat.mod_lt x (pow2_pos lo)
  have hpow2 : 2 ^ (k - (lo + s)) * 2 ^ lo = 2 ^ (k - s) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hmul_le : (x / 2 ^ (lo + s) + 1) * 2 ^ lo ≤ 2 ^ (k - (lo + s)) * 2 ^ lo :=
    Nat.mul_le_mul_right (2 ^ lo) hdiv_lt
  rw [Nat.add_mul, Nat.one_mul, hpow2] at hmul_le
  omega

/--
  KEY VALIANT COMPRESSION LEMMA (`dropBlock_strict_mono`):
  If `a < b < 2^k` and `msbDiff k a b` lies OUTSIDE `[lo, lo + s)`, then
  `dropBlock lo s a < dropBlock lo s b`!
-/
theorem dropBlock_strict_mono (lo s k a b : Nat)
    (hab : a < b) (hb : b < 2 ^ k)
    (hout : msbDiff k a b < lo ∨ lo + s ≤ msbDiff k a b) :
    dropBlock lo s a < dropBlock lo s b := by
  have hspec := msbDiff_spec k a b hab hb
  dsimp only at hspec
  rcases hspec with ⟨hm_lt, hm_div, hm_a, hm_b⟩
  let m := msbDiff k a b
  unfold dropBlock
  rcases hout with hlow | hhigh
  · -- Case 1: m < lo, so m + 1 ≤ lo ≤ lo + s.
    -- Thus a / 2^lo = b / 2^lo and a / 2^(lo+s) = b / 2^(lo+s),
    -- while a % 2^lo < b % 2^lo!
    have hdiv_ge : ∀ r, m + 1 ≤ r → a / 2 ^ r = b / 2 ^ r := by
      intro r hr
      have hpow : 2 ^ r = 2 ^ (m + 1) * 2 ^ (r - (m + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hm_div]
    have hdiv_lo : a / 2 ^ lo = b / 2 ^ lo := hdiv_ge lo hlow
    have hdiv_hi : a / 2 ^ (lo + s) = b / 2 ^ (lo + s) := hdiv_ge (lo + s) (by omega)
    have hmod_lt : a % 2 ^ lo < b % 2 ^ lo := (mod_pow2_lt_iff hdiv_lo).1 hab
    rw [hdiv_hi]
    omega
  · have hdiv_strict : a / 2 ^ (lo + s) < b / 2 ^ (lo + s) := by
      have hle : a / 2 ^ (lo + s) ≤ b / 2 ^ (lo + s) :=
        div_le_div_right_pure (Nat.le_of_lt hab)
      have hne : a / 2 ^ (lo + s) ≠ b / 2 ^ (lo + s) := by
        intro heq
        have hpow : 2 ^ m = 2 ^ (lo + s) * 2 ^ (m - (lo + s)) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hdiv_m : a / 2 ^ msbDiff k a b = b / 2 ^ msbDiff k a b := by
          change a / 2 ^ m = b / 2 ^ m
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, heq]
        rw [hdiv_m] at hm_a
        omega
      omega
    have hmod_lt : a % 2 ^ lo < 2 ^ lo := Nat.mod_lt a (pow2_pos lo)
    have hmul : (a / 2 ^ (lo + s) + 1) * 2 ^ lo ≤ (b / 2 ^ (lo + s)) * 2 ^ lo :=
      Nat.mul_le_mul_right (2 ^ lo) hdiv_strict
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

/-- Constructive Pigeonhole Minimum over `sumRange f q ≤ S`: `∃ b < q, q * f b ≤ S`. -/
theorem exists_small_bucket_aux (f : Nat → Nat) :
    ∀ q, 0 < q → ∃ b, b < q ∧ q * f b ≤ sumRange f q
  | 0, h => by omega
  | 1, _ => ⟨0, Nat.zero_lt_one, by simp [sumRange]⟩
  | q + 2, _ => by
      rcases exists_small_bucket_aux f (q + 1) (Nat.zero_lt_succ q) with ⟨b0, hb0_lt, hb0_le⟩
      by_cases hcmp : f (q + 1) ≤ f b0
      · refine ⟨q + 1, Nat.lt_succ_self (q + 1), ?_⟩
        change (q + 2) * f (q + 1) ≤ sumRange f (q + 1) + f (q + 1)
        have hmul : (q + 1) * f (q + 1) ≤ (q + 1) * f b0 := Nat.mul_le_mul_left (q + 1) hcmp
        have hexp : (q + 2) * f (q + 1) = (q + 1) * f (q + 1) + f (q + 1) :=
          Nat.succ_mul (q + 1) (f (q + 1))
        omega
      · refine ⟨b0, Nat.lt_succ_of_lt hb0_lt, ?_⟩
        change (q + 2) * f b0 ≤ sumRange f (q + 1) + f (q + 1)
        have hgt : f b0 ≤ f (q + 1) := Nat.le_of_lt (Nat.lt_of_not_ge hcmp)
        have hexp : (q + 2) * f b0 = (q + 1) * f b0 + f b0 := Nat.succ_mul (q + 1) (f b0)
        omega

/-- Count of edges falling in bit-block `b` (`[b*s, (b+1)*s)`). -/
def blockCutEdges (k s b : Nat) (edges : List (Nat × Nat)) : List (Nat × Nat) :=
  edges.filter (fun e => decide (b * s ≤ msbDiff k e.1 e.2 ∧ msbDiff k e.1 e.2 < (b + 1) * s))

theorem sum_blockCutEdges_le (k s q : Nat) (edges : List (Nat × Nat)) :
    sumRange (fun b => (blockCutEdges k s b edges).length) q ≤ edges.length := by
  induction edges with
  | nil =>
      simp only [blockCutEdges, List.filter, List.length_nil]
      have h0 := sumRange_const 0 q
      simpa using h0
  | cons e es ih =>
      have hstep :
          sumRange (fun b => (blockCutEdges k s b (e :: es)).length) q =
          sumRange (fun b =>
            (if b * s ≤ msbDiff k e.1 e.2 ∧ msbDiff k e.1 e.2 < (b + 1) * s then 1 else 0) +
            (blockCutEdges k s b es).length) q := by
        apply sumRange_congr
        intro b _
        unfold blockCutEdges
        simp only [List.filter]
        by_cases hb : b * s ≤ msbDiff k e.1 e.2 ∧ msbDiff k e.1 e.2 < (b + 1) * s
        · rw [decide_eq_true hb, if_pos hb]
          simp only [List.length_cons]
          omega
        · rw [decide_eq_false hb, if_neg hb]
          simp
      rw [hstep, sumRange_add]
      simp only [List.length_cons]
      -- At most 1 block b < q contains m = msbDiff k e.1 e.2!
      have hatmost1 : ∀ m n, sumRange (fun b => if b * s ≤ m ∧ m < (b + 1) * s then 1 else 0) n ≤ 1 := by
        intro m n
        induction n with
        | zero => simp [sumRange]
        | succ n ihn =>
            simp only [sumRange]
            by_cases hn : n * s ≤ m ∧ m < (n + 1) * s
            · rw [if_pos hn]
              have hzero : sumRange (fun b => if b * s ≤ m ∧ m < (b + 1) * s then 1 else 0) n = 0 := by
                have hcon :
                    sumRange (fun b => if b * s ≤ m ∧ m < (b + 1) * s then 1 else 0) n =
                    sumRange (fun _ => 0) n := by
                  apply sumRange_congr
                  intro b hbn
                  have hle : (b + 1) * s ≤ n * s := Nat.mul_le_mul_right s hbn
                  have hnot : ¬ (b * s ≤ m ∧ m < (b + 1) * s) := by omega
                  rw [if_neg hnot]
                rw [hcon, sumRange_const, Nat.mul_zero]
              omega
            · rw [if_neg hn]
              omega
      have h1 := hatmost1 (msbDiff k e.1 e.2) q
      omega

/--
  VALIANT'S CONSTRUCTIVE MULTI-BIT DEPTH-REDUCTION THEOREM:
  For ANY layered DAG with edges `edges` (`u < v < 2^k`) and ANY `q ≥ 1, s ≥ 1`
  with `q * s ≤ k`, there constructively exists a block index `b < q` such that:
    1. `q * (blockCutEdges k s b edges).length ≤ edges.length` (`|C| ≤ |E| / q`), AND
    2. For EVERY edge `(u, v) ∈ edges` NOT in `blockCutEdges k s b edges`, the
       compressed level function `lvl' x := dropBlock (b * s) s x` satisfies
       `lvl' u < lvl' v ∧ lvl' v < 2 ^ (k - s)`!
-/
theorem valiant_block_depth_reduction (k q s : Nat) (hq : 0 < q) (hqs : q * s ≤ k)
    (edges : List (Nat × Nat))
    (hvalid : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < 2 ^ k) :
    ∃ b, b < q ∧
      q * (blockCutEdges k s b edges).length ≤ edges.length ∧
      ∀ e ∈ edges,
        ¬ (b * s ≤ msbDiff k e.1 e.2 ∧ msbDiff k e.1 e.2 < (b + 1) * s) →
        dropBlock (b * s) s e.1 < dropBlock (b * s) s e.2 ∧
        dropBlock (b * s) s e.2 < 2 ^ (k - s) := by
  rcases exists_small_bucket_aux (fun b => (blockCutEdges k s b edges).length) q hq with
    ⟨b, hbq, hble⟩
  have hsum := sum_blockCutEdges_le k s q edges
  refine ⟨b, hbq, Nat.le_trans hble hsum, ?_⟩
  intro e he hout
  rcases hvalid e he with ⟨hlt, hlt2⟩
  have hbs : b * s + s ≤ k := by
    have h1 : (b + 1) * s ≤ q * s := Nat.mul_le_mul_right s hbq
    rw [Nat.succ_mul] at h1
    omega
  have hout' : msbDiff k e.1 e.2 < b * s ∨ b * s + s ≤ msbDiff k e.1 e.2 := by
    rw [Nat.succ_mul] at hout
    omega
  exact ⟨dropBlock_strict_mono (b * s) s k e.1 e.2 hlt hlt2 hout',
         dropBlock_lt (b * s) s k e.2 hbs hlt2⟩

end ValiantDepthReduction


-- ============================================================================
-- SECTION 2: Valiant's Linear-Circuit-to-Rigidity Bridge Over `𝔽_2`
-- ============================================================================

section ValiantLinearCircuitRigidity

/-- `N × N` binary matrix over `𝔽_2`. -/
abbrev F2Mat (N : Nat) := Fin N → Fin N → Bool

/-- Explicit rank-`≤ r` outer-product sum `⨁_{t < r} U t i && V t j` over `𝔽_2`. -/
def f2OuterSum (N r : Nat) (U V : Fin r → Fin N → Bool) : F2Mat N :=
  fun i j => finXor r (fun t => U t i && V t j)

/-- `M` has `𝔽_2`-rank at most `r`. -/
def HasF2RankLe (N : Nat) (M : F2Mat N) (r : Nat) : Prop :=
  ∃ U V : Fin r → Fin N → Bool, ∀ i j, M i j = f2OuterSum N r U V i j

/-- Number of nonzeros in row `i` of `M`. -/
def rowNnz (N : Nat) (M : F2Mat N) (i : Fin N) : Nat :=
  finSum N (fun j => if M i j then 1 else 0)

/-- Total nonzeros across all entries of `M`. -/
def totalNnz (N : Nat) (M : F2Mat N) : Nat :=
  finSum N (fun i => rowNnz N M i)

/-- `(r, s)`-row-rigidity over `𝔽_2`: no rank-`≤ r` perturbation leaves every row `s`-sparse. -/
def IsRowRigid (N : Nat) (M : F2Mat N) (r s : Nat) : Prop :=
  ∀ L R : F2Mat N,
    (∀ i j, M i j = xor (L i j) (R i j)) →
    HasF2RankLe N L r →
    ∃ i : Fin N, s < rowNnz N R i

/--
  Layered fan-in-2 XOR DAG computing an `N × N` linear map over `𝔽_2`:
  - `V` vertices indexed by `Fin V`, assigned topological levels `lvl v < 2^k`.
  - Each vertex is either an input wire `input j` or a fan-in-2 XOR gate
    `xor2 u1 u2` with strictly increasing levels `lvl u1 < lvl v` and `lvl u2 < lvl v`.
  - Output `i : Fin N` is read from vertex `outNode i : Fin V`.
-/
inductive XorGateSpec (N V : Nat) where
  | input (j : Fin N)
  | xor2 (u1 u2 : Fin V)

structure F2XorCircuit (N V k : Nat) where
  lvl : Fin V → Nat
  spec : Fin V → XorGateSpec N V
  outNode : Fin N → Fin V
  lvl_lt : ∀ v, lvl v < 2 ^ k
  dag_u1 : ∀ v u1 u2, spec v = XorGateSpec.xor2 u1 u2 → lvl u1 < lvl v
  dag_u2 : ∀ v u1 u2, spec v = XorGateSpec.xor2 u1 u2 → lvl u2 < lvl v

/-- Exact linear functional computed by vertex `v` evaluated on basis vector `e_j` (by fuel on level). -/
def evalBasisAux {N V k : Nat} (C : F2XorCircuit N V k) :
    Nat → Fin V → Fin N → Bool
  | 0, _, _ => false
  | fuel + 1, v, j =>
      match C.spec v with
      | XorGateSpec.input j0 => decide (j0 = j)
      | XorGateSpec.xor2 u1 u2 =>
          xor (evalBasisAux C fuel u1 j) (evalBasisAux C fuel u2 j)

theorem evalBasisAux_eq_of_lvl_lt {N V k : Nat} (C : F2XorCircuit N V k) :
    ∀ f1 f2 v j, C.lvl v < f1 → C.lvl v < f2 →
      evalBasisAux C f1 v j = evalBasisAux C f2 v j
  | 0, _, v, _, h1, _ => by omega
  | _, 0, v, _, _, h2 => by omega
  | f1 + 1, f2 + 1, v, j, h1, h2 => by
      simp only [evalBasisAux]
      cases hs : C.spec v with
      | input j0 => rfl
      | xor2 u1 u2 =>
          dsimp only
          have hu1 := C.dag_u1 v u1 u2 hs
          have hu2 := C.dag_u2 v u1 u2 hs
          rw [evalBasisAux_eq_of_lvl_lt C f1 f2 u1 j (by omega) (by omega),
              evalBasisAux_eq_of_lvl_lt C f1 f2 u2 j (by omega) (by omega)]

def evalBasis {N V k : Nat} (C : F2XorCircuit N V k) (v : Fin V) (j : Fin N) : Bool :=
  evalBasisAux C (2 ^ k) v j

theorem evalBasis_eq {N V k : Nat} (C : F2XorCircuit N V k) (v : Fin V) (j : Fin N) :
    evalBasis C v j =
      match C.spec v with
      | XorGateSpec.input j0 => decide (j0 = j)
      | XorGateSpec.xor2 u1 u2 => xor (evalBasis C u1 j) (evalBasis C u2 j) := by
  unfold evalBasis
  have hpos := pow2_pos k
  have hlt := C.lvl_lt v
  cases hpow : 2 ^ k with
  | zero => omega
  | succ m =>
      simp only [evalBasisAux]
      cases hs : C.spec v with
      | input j0 => rfl
      | xor2 u1 u2 =>
          dsimp only
          have hu1 := C.dag_u1 v u1 u2 hs
          have hu2 := C.dag_u2 v u1 u2 hs
          rw [evalBasisAux_eq_of_lvl_lt C m (m + 1) u1 j (by omega) (by omega),
              evalBasisAux_eq_of_lvl_lt C m (m + 1) u2 j (by omega) (by omega)]
          rfl

/-- Matrix computed by the XOR circuit `C`. -/
def circuitMatrix {N V k : Nat} (C : F2XorCircuit N V k) : F2Mat N :=
  fun i j => evalBasis C (C.outNode i) j

/--
  Given an edge-cut predicate `isCut : Nat → Nat → Bool` on level pairs `(lvl u, lvl v)`,
  define the residual linear functional `evalRes` (dropping cut edges!).
-/
def evalResAux {N V k : Nat} (C : F2XorCircuit N V k) (isCut : Nat → Nat → Bool) :
    Nat → Fin V → Fin N → Bool
  | 0, _, _ => false
  | fuel + 1, v, j =>
      match C.spec v with
      | XorGateSpec.input j0 => decide (j0 = j)
      | XorGateSpec.xor2 u1 u2 =>
          let b1 := if isCut (C.lvl u1) (C.lvl v) then false else evalResAux C isCut fuel u1 j
          let b2 := if isCut (C.lvl u2) (C.lvl v) then false else evalResAux C isCut fuel u2 j
          xor b1 b2

theorem evalResAux_eq_of_lvl_lt {N V k : Nat} (C : F2XorCircuit N V k) (isCut : Nat → Nat → Bool) :
    ∀ f1 f2 v j, C.lvl v < f1 → C.lvl v < f2 →
      evalResAux C isCut f1 v j = evalResAux C isCut f2 v j
  | 0, _, v, _, h1, _ => by omega
  | _, 0, v, _, _, h2 => by omega
  | f1 + 1, f2 + 1, v, j, h1, h2 => by
      simp only [evalResAux]
      cases hs : C.spec v with
      | input j0 => rfl
      | xor2 u1 u2 =>
          dsimp only
          have hu1 := C.dag_u1 v u1 u2 hs
          have hu2 := C.dag_u2 v u1 u2 hs
          rw [evalResAux_eq_of_lvl_lt C isCut f1 f2 u1 j (by omega) (by omega),
              evalResAux_eq_of_lvl_lt C isCut f1 f2 u2 j (by omega) (by omega)]

def evalRes {N V k : Nat} (C : F2XorCircuit N V k) (isCut : Nat → Nat → Bool)
    (v : Fin V) (j : Fin N) : Bool :=
  evalResAux C isCut (2 ^ k) v j

theorem evalRes_eq {N V k : Nat} (C : F2XorCircuit N V k) (isCut : Nat → Nat → Bool)
    (v : Fin V) (j : Fin N) :
    evalRes C isCut v j =
      match C.spec v with
      | XorGateSpec.input j0 => decide (j0 = j)
      | XorGateSpec.xor2 u1 u2 =>
          xor (if isCut (C.lvl u1) (C.lvl v) then false else evalRes C isCut u1 j)
              (if isCut (C.lvl u2) (C.lvl v) then false else evalRes C isCut u2 j) := by
  unfold evalRes
  have hpos := pow2_pos k
  have hlt := C.lvl_lt v
  cases hpow : 2 ^ k with
  | zero => omega
  | succ m =>
      simp only [evalResAux]
      cases hs : C.spec v with
      | input j0 => rfl
      | xor2 u1 u2 =>
          dsimp only
          have hu1 := C.dag_u1 v u1 u2 hs
          have hu2 := C.dag_u2 v u1 u2 hs
          rw [evalResAux_eq_of_lvl_lt C isCut m (m + 1) u1 j (by omega) (by omega),
              evalResAux_eq_of_lvl_lt C isCut m (m + 1) u2 j (by omega) (by omega)]
          rfl

/--
  Support (Sparsity) Bound for Residual DAG under Compressed Levels `lvl'`:
  If every surviving (non-cut) edge `(u, v)` satisfies `lvl' u < lvl' v`, then
  for every vertex `v`, the number of inputs `j : Fin N` with `evalRes v j = true`
  is AT MOST `2 ^ (lvl' v)`!
-/
theorem finSum_indicator_decide_eq {N : Nat} (j0 : Fin N) :
    finSum N (fun j => if decide (j0 = j) then 1 else 0) = 1 := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero j0.val j0.isLt)
  | succ N ih =>
      simp only [finSum]
      rcases j0 with ⟨v, hv⟩
      by_cases hlt : v < N
      · have hlast : ¬ (⟨v, hv⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := by
          intro h; cases h; omega
        rw [decide_eq_false hlast]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        have hcongr :
            finSum N (fun i => if decide ((⟨v, hv⟩ : Fin (N + 1)) = i.castSucc) then 1 else 0) =
            finSum N (fun i => if decide ((⟨v, hlt⟩ : Fin N) = i) then 1 else 0) := by
          apply finSum_congr
          intro i
          by_cases heq : (⟨v, hlt⟩ : Fin N) = i
          · subst heq
            have h1 : (⟨v, hv⟩ : Fin (N + 1)) = (⟨v, hlt⟩ : Fin N).castSucc := rfl
            rw [decide_eq_true h1, decide_eq_true rfl]
          · have h1 : ¬ (⟨v, hv⟩ : Fin (N + 1)) = i.castSucc := by
              intro h; apply heq; cases i; cases h; rfl
            rw [decide_eq_false h1, decide_eq_false heq]
        rw [hcongr, ih ⟨v, hlt⟩]
      · have hveq : v = N := by omega
        subst hveq
        rw [decide_eq_true rfl]
        simp only [↓reduceIte]
        have hzero :
            finSum v (fun i => if decide ((⟨v, hv⟩ : Fin (v + 1)) = i.castSucc) then 1 else 0) = 0 := by
          have hcongr :
              finSum v (fun i => if decide ((⟨v, hv⟩ : Fin (v + 1)) = i.castSucc) then 1 else 0) =
              finSum v (fun _ => 0) := by
            apply finSum_congr
            intro i
            have hne : ¬ (⟨v, hv⟩ : Fin (v + 1)) = i.castSucc := by
              intro h; have heq := congrArg Fin.val h; simp at heq; have := i.isLt; omega
            rw [decide_eq_false hne]
            rfl
          rw [hcongr, finSum_zero]
        omega

theorem evalRes_support_le_pow2 {N V k : Nat} (C : F2XorCircuit N V k)
    (isCut : Nat → Nat → Bool) (lvl' : Fin V → Nat)
    (hmono1 : ∀ v u1 u2, C.spec v = XorGateSpec.xor2 u1 u2 →
      isCut (C.lvl u1) (C.lvl v) = false → lvl' u1 < lvl' v)
    (hmono2 : ∀ v u1 u2, C.spec v = XorGateSpec.xor2 u1 u2 →
      isCut (C.lvl u2) (C.lvl v) = false → lvl' u2 < lvl' v) :
    ∀ D v, lvl' v ≤ D →
      finSum N (fun j => if evalRes C isCut v j then 1 else 0) ≤ 2 ^ D := by
  intro D
  induction D with
  | zero =>
      intro v hv
      have hv0 : lvl' v = 0 := by omega
      have hcongr :
          finSum N (fun j => if evalRes C isCut v j then 1 else 0) =
          finSum N (fun j =>
            if (match C.spec v with
                | XorGateSpec.input j0 => decide (j0 = j)
                | XorGateSpec.xor2 u1 u2 =>
                    xor (if isCut (C.lvl u1) (C.lvl v) then false else evalRes C isCut u1 j)
                        (if isCut (C.lvl u2) (C.lvl v) then false else evalRes C isCut u2 j))
            then 1 else 0) :=
        finSum_congr (fun j => by rw [evalRes_eq])
      rw [hcongr]
      cases hs : C.spec v with
      | input j0 =>
          rw [finSum_indicator_decide_eq j0]
          exact Nat.le_refl 1
      | xor2 u1 u2 =>
          -- Neither incoming edge can be non-cut, since lvl' v = 0!
          have hc1 : isCut (C.lvl u1) (C.lvl v) = true := by
            cases hc : isCut (C.lvl u1) (C.lvl v) with
            | true => rfl
            | false =>
                have := hmono1 v u1 u2 hs hc
                omega
          have hc2 : isCut (C.lvl u2) (C.lvl v) = true := by
            cases hc : isCut (C.lvl u2) (C.lvl v) with
            | true => rfl
            | false =>
                have := hmono2 v u1 u2 hs hc
                omega
          simp only [hc1, hc2, ↓reduceIte, Bool.xor_self, Bool.false_eq_true]
          rw [finSum_zero]
          exact Nat.zero_le 1
  | succ D ih =>
      intro v hv
      have hcongr :
          finSum N (fun j => if evalRes C isCut v j then 1 else 0) =
          finSum N (fun j =>
            if (match C.spec v with
                | XorGateSpec.input j0 => decide (j0 = j)
                | XorGateSpec.xor2 u1 u2 =>
                    xor (if isCut (C.lvl u1) (C.lvl v) then false else evalRes C isCut u1 j)
                        (if isCut (C.lvl u2) (C.lvl v) then false else evalRes C isCut u2 j))
            then 1 else 0) :=
        finSum_congr (fun j => by rw [evalRes_eq])
      rw [hcongr]
      cases hs : C.spec v with
      | input j0 =>
          rw [finSum_indicator_decide_eq j0]
          exact pow2_pos (D + 1)
      | xor2 u1 u2 =>
          dsimp only
          have hsubadd :
              finSum N (fun j =>
                if xor (if isCut (C.lvl u1) (C.lvl v) then false else evalRes C isCut u1 j)
                       (if isCut (C.lvl u2) (C.lvl v) then false else evalRes C isCut u2 j)
                then 1 else 0) ≤
              finSum N (fun j =>
                (if (if isCut (C.lvl u1) (C.lvl v) then false else evalRes C isCut u1 j) then 1 else 0) +
                (if (if isCut (C.lvl u2) (C.lvl v) then false else evalRes C isCut u2 j) then 1 else 0)) := by
            apply finSum_le
            intro j
            cases (if isCut (C.lvl u1) (C.lvl v) then false else evalRes C isCut u1 j) <;>
              cases (if isCut (C.lvl u2) (C.lvl v) then false else evalRes C isCut u2 j) <;>
              simp
          rw [finSum_add] at hsubadd
          have hb1 :
              finSum N (fun j =>
                if (if isCut (C.lvl u1) (C.lvl v) then false else evalRes C isCut u1 j)
                then 1 else 0) ≤ 2 ^ D := by
            cases hc1 : isCut (C.lvl u1) (C.lvl v) with
            | true =>
                simp only [↓reduceIte, Bool.false_eq_true]
                rw [finSum_zero]; exact Nat.zero_le _
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hlt1 := hmono1 v u1 u2 hs hc1
                exact ih u1 (by omega)
          have hb2 :
              finSum N (fun j =>
                if (if isCut (C.lvl u2) (C.lvl v) then false else evalRes C isCut u2 j)
                then 1 else 0) ≤ 2 ^ D := by
            cases hc2 : isCut (C.lvl u2) (C.lvl v) with
            | true =>
                simp only [↓reduceIte, Bool.false_eq_true]
                rw [finSum_zero]; exact Nat.zero_le _
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hlt2 := hmono2 v u1 u2 hs hc2
                exact ih u2 (by omega)
          have hpow : 2 ^ (D + 1) = 2 ^ D + 2 ^ D := by
            rw [Nat.pow_succ, Nat.mul_two]
          omega

/-- List all directed edges of `C` as vertex-index pairs `(u, v)` (at most 2 per gate). -/
def circuitEdgesAux {N V k : Nat} (C : F2XorCircuit N V k) :
    (n : Nat) → (h : n ≤ V) → List (Fin V × Fin V)
  | 0, _ => []
  | n + 1, h =>
      let v : Fin V := ⟨n, h⟩
      let rest := circuitEdgesAux C n (Nat.le_of_lt h)
      match C.spec v with
      | XorGateSpec.input _ => rest
      | XorGateSpec.xor2 u1 u2 => (u1, v) :: (u2, v) :: rest

def circuitEdges {N V k : Nat} (C : F2XorCircuit N V k) : List (Fin V × Fin V) :=
  circuitEdgesAux C V (Nat.le_refl V)

theorem mem_circuitEdgesAux_iff {N V k : Nat} (C : F2XorCircuit N V k) :
    ∀ n (hn : n ≤ V) (u v : Fin V),
      (u, v) ∈ circuitEdgesAux C n hn ↔
        v.val < n ∧ ∃ u1 u2, C.spec v = XorGateSpec.xor2 u1 u2 ∧ (u = u1 ∨ u = u2)
  | 0, _, _, _ => by
      simp [circuitEdgesAux]
  | n + 1, hn, u, v => by
      simp only [circuitEdgesAux]
      have ih := mem_circuitEdgesAux_iff C n (Nat.le_of_lt hn) u v
      cases hs : C.spec ⟨n, hn⟩ with
      | input j0 =>
          rw [ih]
          constructor
          · rintro ⟨hlt, u1, u2, hsp, hor⟩
            exact ⟨Nat.lt_succ_of_lt hlt, u1, u2, hsp, hor⟩
          · rintro ⟨hlt, u1, u2, hsp, hor⟩
            have hne : v.val ≠ n := by
              intro heq
              have hveq : v = ⟨n, hn⟩ := by cases v; simp at heq; subst heq; rfl
              rw [hveq, hs] at hsp
              cases hsp
            exact ⟨by omega, u1, u2, hsp, hor⟩
      | xor2 a1 a2 =>
          simp only [List.mem_cons]
          rw [ih]
          constructor
          · rintro (h1 | h2 | ⟨hlt, u1, u2, hsp, hor⟩)
            · cases h1
              exact ⟨Nat.lt_succ_self n, u, a2, hs, Or.inl rfl⟩
            · cases h2
              exact ⟨Nat.lt_succ_self n, a1, u, hs, Or.inr rfl⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, u1, u2, hsp, hor⟩
          · rintro ⟨hlt, u1, u2, hsp, hor⟩
            by_cases hvn : v.val = n
            · have hveq : v = ⟨n, hn⟩ := by cases v; simp at hvn; subst hvn; rfl
              subst hveq
              rw [hs] at hsp
              cases hsp
              rcases hor with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨by omega, u1, u2, hsp, hor⟩)

theorem mem_circuitEdges_of_xor2 {N V k : Nat} (C : F2XorCircuit N V k)
    (v u1 u2 : Fin V) (hs : C.spec v = XorGateSpec.xor2 u1 u2) :
    (u1, v) ∈ circuitEdges C ∧ (u2, v) ∈ circuitEdges C := by
  unfold circuitEdges
  rw [mem_circuitEdgesAux_iff, mem_circuitEdgesAux_iff]
  exact ⟨⟨v.isLt, u1, u2, hs, Or.inl rfl⟩, ⟨v.isLt, u1, u2, hs, Or.inr rfl⟩⟩

theorem circuitEdges_valid_levels {N V k : Nat} (C : F2XorCircuit N V k) :
    ∀ e ∈ circuitEdges C, C.lvl e.1 < C.lvl e.2 ∧ C.lvl e.2 < 2 ^ k := by
  intro e he
  rcases e with ⟨u, v⟩
  unfold circuitEdges at he
  rw [mem_circuitEdgesAux_iff] at he
  rcases he with ⟨_, u1, u2, hs, hor⟩
  rcases hor with rfl | rfl
  · exact ⟨C.dag_u1 v u u2 hs, C.lvl_lt v⟩
  · exact ⟨C.dag_u2 v u1 u hs, C.lvl_lt v⟩

/--
  Cut-Edge Linear Dependence Coefficient:
  Given a list `cuts` of cut edges `(u, v)` (length `r`), for each vertex `w`
  and cut index `t : Fin r`, `cutCoeffAux` tracks whether the value of `cuts[t].1`
  propagates along non-cut residual paths into `w` (mod 2).
-/
def finGet {α : Type} : (L : List α) → Fin L.length → α
  | a :: _, ⟨0, _⟩ => a
  | _ :: xs, ⟨m + 1, hm⟩ => finGet xs ⟨m, Nat.lt_of_succ_lt_succ hm⟩

theorem exists_finGet_of_mem {α : Type} :
    ∀ (L : List α) (x : α), x ∈ L → ∃ t : Fin L.length, finGet L t = x
  | [], _, h => by cases h
  | a :: xs, x, h => by
      cases h with
      | head => exact ⟨⟨0, Nat.zero_lt_succ xs.length⟩, rfl⟩
      | tail _ hmem =>
          rcases exists_finGet_of_mem xs x hmem with ⟨⟨m, hm⟩, hget⟩
          exact ⟨⟨m + 1, Nat.succ_lt_succ hm⟩, hget⟩

theorem finXor_single_true {r : Nat} (t0 : Fin r) (val : Fin r → Bool) :
    finXor r (fun t => decide (t = t0) && val t) = val t0 := by
  induction r with
  | zero => exact False.elim (Nat.not_lt_zero t0.val t0.isLt)
  | succ r ih =>
      simp only [finXor]
      rcases t0 with ⟨v, hv⟩
      by_cases hlt : v < r
      · have hne : ¬ (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = ⟨v, hv⟩ := by
          intro h; cases h; omega
        rw [decide_eq_false hne, Bool.false_and, Bool.xor_false]
        have hcongr :
            finXor r (fun t => decide (t.castSucc = (⟨v, hv⟩ : Fin (r + 1))) && val t.castSucc) =
            finXor r (fun t => decide (t = ⟨v, hlt⟩) && val t.castSucc) := by
          apply finXor_congr
          intro t
          by_cases heq : t = ⟨v, hlt⟩
          · subst heq
            have h1 : (⟨v, hlt⟩ : Fin r).castSucc = ⟨v, hv⟩ := rfl
            rw [decide_eq_true h1, decide_eq_true rfl]
          · have h1 : ¬ t.castSucc = (⟨v, hv⟩ : Fin (r + 1)) := by
              intro h; apply heq; cases t; cases h; rfl
            rw [decide_eq_false h1, decide_eq_false heq]
        rw [hcongr, ih ⟨v, hlt⟩ (fun t => val t.castSucc)]
        rfl
      · have hveq : v = r := by omega
        subst hveq
        rw [decide_eq_true rfl, Bool.true_and]
        have hzero :
            finXor v (fun t => decide (t.castSucc = (⟨v, hv⟩ : Fin (v + 1))) && val t.castSucc) =
            false := by
          have hcongr :
              finXor v (fun t => decide (t.castSucc = (⟨v, hv⟩ : Fin (v + 1))) && val t.castSucc) =
              finXor v (fun _ => false) := by
            apply finXor_congr
            intro t
            have hne : ¬ t.castSucc = (⟨v, hv⟩ : Fin (v + 1)) := by
              intro h; have heq := congrArg Fin.val h; simp at heq; have := t.isLt; omega
            rw [decide_eq_false hne, Bool.false_and]
          rw [hcongr, finXor_false]
        rw [hzero, Bool.false_xor]

/--
  Constructive Cut-Edge Low-Rank Factorization Lemma:
  Given ANY cut list `cuts : List (Fin V × Fin V)` covering every edge `(u, v)`
  of `C` with `isCut (C.lvl u) (C.lvl v) = true`, EVERY vertex `v` satisfies
    `evalBasis C v j = xor (evalRes C isCut v j) (finXor cuts.length (fun t => U v t && evalBasis C (finGet cuts t).1 j))`!
  Proved by fuel induction on `C.lvl v` (ZERO choice, 100% constructive!).
-/
theorem cut_edge_low_rank_decomposition {N V k : Nat} (C : F2XorCircuit N V k)
    (isCut : Nat → Nat → Bool)
    (cuts : List (Fin V × Fin V))
    (hcover : ∀ v u1 u2, C.spec v = XorGateSpec.xor2 u1 u2 →
      (isCut (C.lvl u1) (C.lvl v) = true → (u1, v) ∈ cuts) ∧
      (isCut (C.lvl u2) (C.lvl v) = true → (u2, v) ∈ cuts)) :
    ∀ fuel v, C.lvl v < fuel →
      ∃ uCoeff : Fin cuts.length → Bool,
        ∀ j : Fin N,
          evalBasis C v j =
            xor (evalRes C isCut v j)
                (finXor cuts.length (fun t => uCoeff t && evalBasis C (finGet cuts t).1 j)) := by
  intro fuel
  induction fuel with
  | zero => intro v hv; omega
  | succ fuel ih =>
      intro v hv
      cases hs : C.spec v with
      | input j0 =>
          refine ⟨fun _ => false, fun j => ?_⟩
          rw [evalBasis_eq, evalRes_eq, hs]
          have h0 : finXor cuts.length (fun t => false && evalBasis C (finGet cuts t).1 j) = false := by
            have hcon :
                finXor cuts.length (fun t => false && evalBasis C (finGet cuts t).1 j) =
                finXor cuts.length (fun _ => false) :=
              finXor_congr (fun _ => Bool.false_and _)
            rw [hcon, finXor_false]
          rw [h0, Bool.xor_false]
      | xor2 u1 u2 =>
          have hu1 := C.dag_u1 v u1 u2 hs
          have hu2 := C.dag_u2 v u1 u2 hs
          rcases hcover v u1 u2 hs with ⟨hcov1, hcov2⟩
          -- Handle branch 1 (cut or non-cut)
          have hbr1 : ∃ c1 : Fin cuts.length → Bool, ∀ j : Fin N,
              evalBasis C u1 j =
                xor (if isCut (C.lvl u1) (C.lvl v) then false else evalRes C isCut u1 j)
                    (finXor cuts.length (fun t => c1 t && evalBasis C (finGet cuts t).1 j)) := by
            cases hc1 : isCut (C.lvl u1) (C.lvl v) with
            | true =>
                rcases exists_finGet_of_mem cuts (u1, v) (hcov1 hc1) with ⟨t1, ht1⟩
                refine ⟨fun t => decide (t = t1), fun j => ?_⟩
                simp only [↓reduceIte, Bool.false_xor]
                rw [finXor_single_true t1 (fun t => evalBasis C (finGet cuts t).1 j), ht1]
            | false =>
                rcases ih u1 (by omega) with ⟨c1, hc1_eq⟩
                refine ⟨c1, fun j => ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact hc1_eq j
          -- Handle branch 2 (cut or non-cut)
          have hbr2 : ∃ c2 : Fin cuts.length → Bool, ∀ j : Fin N,
              evalBasis C u2 j =
                xor (if isCut (C.lvl u2) (C.lvl v) then false else evalRes C isCut u2 j)
                    (finXor cuts.length (fun t => c2 t && evalBasis C (finGet cuts t).1 j)) := by
            cases hc2 : isCut (C.lvl u2) (C.lvl v) with
            | true =>
                rcases exists_finGet_of_mem cuts (u2, v) (hcov2 hc2) with ⟨t2, ht2⟩
                refine ⟨fun t => decide (t = t2), fun j => ?_⟩
                simp only [↓reduceIte, Bool.false_xor]
                rw [finXor_single_true t2 (fun t => evalBasis C (finGet cuts t).1 j), ht2]
            | false =>
                rcases ih u2 (by omega) with ⟨c2, hc2_eq⟩
                refine ⟨c2, fun j => ?_⟩
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact hc2_eq j
          rcases hbr1 with ⟨c1, h1⟩
          rcases hbr2 with ⟨c2, h2⟩
          refine ⟨fun t => xor (c1 t) (c2 t), fun j => ?_⟩
          rw [evalBasis_eq, evalRes_eq, hs]
          dsimp only
          rw [h1 j, h2 j]
          have hfx :
              finXor cuts.length (fun t => xor (c1 t) (c2 t) && evalBasis C (finGet cuts t).1 j) =
              xor (finXor cuts.length (fun t => c1 t && evalBasis C (finGet cuts t).1 j))
                  (finXor cuts.length (fun t => c2 t && evalBasis C (finGet cuts t).1 j)) := by
            rw [← finXor_xor]
            apply finXor_congr
            intro t
            cases c1 t <;> cases c2 t <;> cases evalBasis C (finGet cuts t).1 j <;> rfl
          rw [hfx]
          cases (if isCut (C.lvl u1) (C.lvl v) then false else evalRes C isCut u1 j) <;>
            cases (if isCut (C.lvl u2) (C.lvl v) then false else evalRes C isCut u2 j) <;>
            cases finXor cuts.length (fun t => c1 t && evalBasis C (finGet cuts t).1 j) <;>
            cases finXor cuts.length (fun t => c2 t && evalBasis C (finGet cuts t).1 j) <;> rfl

/-- Constructive tuple assembly over `Fin n` (zero nonconstructive choice!). -/
theorem fin_choice_constructive {α : Type} :
    ∀ (n : Nat) (P : Fin n → α → Prop),
      (∀ i : Fin n, ∃ a, P i a) → ∃ f : Fin n → α, ∀ i : Fin n, P i (f i)
  | 0, _, _ => ⟨fun i => False.elim (Nat.not_lt_zero i.val i.isLt),
                fun i => False.elim (Nat.not_lt_zero i.val i.isLt)⟩
  | n + 1, P, h => by
      rcases fin_choice_constructive n (fun i => P i.castSucc) (fun i => h i.castSucc) with
        ⟨f, hf⟩
      rcases h ⟨n, Nat.lt_succ_self n⟩ with ⟨aLast, haLast⟩
      refine ⟨fun i => if hi : i.val < n then f ⟨i.val, hi⟩ else aLast, fun i => ?_⟩
      rcases i with ⟨v, hv⟩
      dsimp only
      by_cases hi : v < n
      · rw [dif_pos hi]
        exact hf ⟨v, hi⟩
      · rw [dif_neg hi]
        have hvn : v = n := by omega
        subst hvn
        exact haLast

theorem length_filter_map_eq {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ L : List α, (L.filter (fun x => p (f x))).length = ((L.map f).filter p).length
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.filter]
      cases p (f x) <;> simp [length_filter_map_eq f p xs]

/--
  VALIANT'S 1977 LINEAR-CIRCUIT-TO-RIGIDITY THEOREM (END-TO-END PURE LEAN 4):
  Let `C` be ANY fan-in-2 `𝔽_2` XOR circuit of depth `< 2^k` computing an `N × N`
  matrix `M`. For ANY `q ≥ 1, s ≥ 1` with `q * s ≤ k`:
  if `M` is `(r, 2 ^ (2 ^ (k - s)))`-row-rigid over `𝔽_2`, then `C` MUST have
    `q * (r + 1) ≤ (circuitEdges C).length`!
-/
theorem valiant_rigidity_circuit_lower_bound {N V k : Nat} (C : F2XorCircuit N V k)
    (q s r : Nat) (hq : 0 < q) (hqs : q * s ≤ k)
    (hrigid : IsRowRigid N (circuitMatrix C) r (2 ^ (2 ^ (k - s)))) :
    q * (r + 1) ≤ (circuitEdges C).length := by
  by_cases hge : q * (r + 1) ≤ (circuitEdges C).length
  · exact hge
  · exfalso
    have hlt_edges : (circuitEdges C).length < q * (r + 1) := Nat.lt_of_not_ge hge
    let lvlEdges := (circuitEdges C).map (fun e => (C.lvl e.1, C.lvl e.2))
    have hvalid : ∀ e ∈ lvlEdges, e.1 < e.2 ∧ e.2 < 2 ^ k := by
      intro e he
      rcases List.mem_map.1 he with ⟨e0, he0, rfl⟩
      exact circuitEdges_valid_levels C e0 he0
    rcases valiant_block_depth_reduction k q s hq hqs lvlEdges hvalid with
      ⟨b, hbq, hcut_le, hsurv⟩
    let isCut : Nat → Nat → Bool := fun a c =>
      decide (b * s ≤ msbDiff k a c ∧ msbDiff k a c < (b + 1) * s)
    let cutVerts := (circuitEdges C).filter (fun e => isCut (C.lvl e.1) (C.lvl e.2))
    -- Show cutVerts.length = (blockCutEdges k s b lvlEdges).length ≤ r!
    have hlen_eq : cutVerts.length = (blockCutEdges k s b lvlEdges).length :=
      length_filter_map_eq (fun e : Fin V × Fin V => (C.lvl e.1, C.lvl e.2))
        (fun e => decide (b * s ≤ msbDiff k e.1 e.2 ∧ msbDiff k e.1 e.2 < (b + 1) * s))
        (circuitEdges C)
    have hlen_map : lvlEdges.length = (circuitEdges C).length := List.length_map _
    have hcut_r : cutVerts.length ≤ r := by
      have h1 : q * cutVerts.length ≤ (circuitEdges C).length := by
        rw [hlen_eq, ← hlen_map]; exact hcut_le
      have h2 : q * cutVerts.length < q * (r + 1) := Nat.lt_of_le_of_lt h1 hlt_edges
      have h3 : cutVerts.length < r + 1 :=
        Nat.lt_of_mul_lt_mul_left h2
      omega
    -- Apply cut_edge_low_rank_decomposition!
    have hcov : ∀ v u1 u2, C.spec v = XorGateSpec.xor2 u1 u2 →
        (isCut (C.lvl u1) (C.lvl v) = true → (u1, v) ∈ cutVerts) ∧
        (isCut (C.lvl u2) (C.lvl v) = true → (u2, v) ∈ cutVerts) := by
      intro v u1 u2 hs
      rcases mem_circuitEdges_of_xor2 C v u1 u2 hs with ⟨h1, h2⟩
      exact ⟨fun hc => List.mem_filter.2 ⟨h1, hc⟩,
             fun hc => List.mem_filter.2 ⟨h2, hc⟩⟩
    have hout_ex : ∀ i : Fin N, ∃ uCoeff : Fin cutVerts.length → Bool,
        ∀ j : Fin N,
          evalBasis C (C.outNode i) j =
            xor (evalRes C isCut (C.outNode i) j)
                (finXor cutVerts.length (fun t => uCoeff t && evalBasis C (finGet cutVerts t).1 j)) :=
      fun i => cut_edge_low_rank_decomposition C isCut cutVerts hcov (2 ^ k) (C.outNode i)
        (C.lvl_lt (C.outNode i))
    rcases fin_choice_constructive N _ hout_ex with ⟨Uraw, hUraw⟩
    -- Pad Uraw and Vraw from cutVerts.length to r!
    let U : Fin r → Fin N → Bool := fun t i =>
      if ht : t.val < cutVerts.length then Uraw i ⟨t.val, ht⟩ else false
    let Vm : Fin r → Fin N → Bool := fun t j =>
      if ht : t.val < cutVerts.length then evalBasis C (finGet cutVerts ⟨t.val, ht⟩).1 j else false
    let L : F2Mat N := f2OuterSum N r U Vm
    let R : F2Mat N := fun i j => evalRes C isCut (C.outNode i) j
    have hpad_xor : ∀ (m r : Nat) (h : m ≤ r) (f : Fin m → Bool),
        finXor r (fun t => if ht : t.val < m then f ⟨t.val, ht⟩ else false) = finXor m f := by
      intro m r h f
      induction r with
      | zero =>
          have hm0 : m = 0 := by omega
          subst hm0; rfl
      | succ r ihr =>
          by_cases hmr : m ≤ r
          · simp only [finXor]
            have hnot : ¬ (r < m) := by omega
            rw [dif_neg hnot, Bool.xor_false]
            exact ihr hmr
          · have hmeq : m = r + 1 := by omega
            subst hmeq
            apply finXor_congr
            intro t
            rw [dif_pos t.isLt]
    have hsplit : ∀ i j, circuitMatrix C i j = xor (L i j) (R i j) := by
      intro i j
      unfold circuitMatrix L R f2OuterSum
      have heq := hUraw i j
      have hpad :
          finXor r (fun t => U t i && Vm t j) =
          finXor cutVerts.length (fun t => Uraw i t && evalBasis C (finGet cutVerts t).1 j) := by
        have hcongr :
            finXor r (fun t => U t i && Vm t j) =
            finXor r (fun t => if ht : t.val < cutVerts.length then
              Uraw i ⟨t.val, ht⟩ && evalBasis C (finGet cutVerts ⟨t.val, ht⟩).1 j else false) := by
          apply finXor_congr
          intro t
          dsimp only [U, Vm]
          by_cases ht : t.val < cutVerts.length
          · rw [dif_pos ht, dif_pos ht, dif_pos ht]
          · rw [dif_neg ht, dif_neg ht, dif_neg ht, Bool.false_and]
        rw [hcongr]
        exact hpad_xor cutVerts.length r hcut_r
          (fun t => Uraw i t && evalBasis C (finGet cutVerts t).1 j)
      rw [hpad, heq]
      cases evalRes C isCut (C.outNode i) j <;>
        cases finXor cutVerts.length (fun t => Uraw i t && evalBasis C (finGet cutVerts t).1 j) <;> rfl
    have hrank : HasF2RankLe N L r := ⟨U, Vm, fun _ _ => rfl⟩
    -- Apply rigidity to get an output row i with > 2^(2^(k-s)) nonzeros in R!
    rcases hrigid L R hsplit hrank with ⟨i, hrow_gt⟩
    -- Contradict via evalRes_support_le_pow2 with compressed levels lvl' v := dropBlock (b*s) s (C.lvl v)!
    let lvl' : Fin V → Nat := fun v => dropBlock (b * s) s (C.lvl v)
    have hmono1 : ∀ v u1 u2, C.spec v = XorGateSpec.xor2 u1 u2 →
        isCut (C.lvl u1) (C.lvl v) = false → lvl' u1 < lvl' v := by
      intro v u1 u2 hs hnc
      have hmem_e := (mem_circuitEdges_of_xor2 C v u1 u2 hs).1
      have hmem_l : (C.lvl u1, C.lvl v) ∈ lvlEdges :=
        List.mem_map.2 ⟨(u1, v), hmem_e, rfl⟩
      have hnot : ¬ (b * s ≤ msbDiff k (C.lvl u1) (C.lvl v) ∧
                     msbDiff k (C.lvl u1) (C.lvl v) < (b + 1) * s) := by
        intro hp
        have ht : isCut (C.lvl u1) (C.lvl v) = true := decide_eq_true hp
        rw [ht] at hnc; cases hnc
      exact (hsurv (C.lvl u1, C.lvl v) hmem_l hnot).1
    have hmono2 : ∀ v u1 u2, C.spec v = XorGateSpec.xor2 u1 u2 →
        isCut (C.lvl u2) (C.lvl v) = false → lvl' u2 < lvl' v := by
      intro v u1 u2 hs hnc
      have hmem_e := (mem_circuitEdges_of_xor2 C v u1 u2 hs).2
      have hmem_l : (C.lvl u2, C.lvl v) ∈ lvlEdges :=
        List.mem_map.2 ⟨(u2, v), hmem_e, rfl⟩
      have hnot : ¬ (b * s ≤ msbDiff k (C.lvl u2) (C.lvl v) ∧
                     msbDiff k (C.lvl u2) (C.lvl v) < (b + 1) * s) := by
        intro hp
        have ht : isCut (C.lvl u2) (C.lvl v) = true := decide_eq_true hp
        rw [ht] at hnc; cases hnc
      exact (hsurv (C.lvl u2, C.lvl v) hmem_l hnot).1
    have hbs : b * s + s ≤ k := by
      have h1 : (b + 1) * s ≤ q * s := Nat.mul_le_mul_right s hbq
      rw [Nat.succ_mul] at h1
      omega
    have hlvl_le : lvl' (C.outNode i) ≤ 2 ^ (k - s) :=
      Nat.le_of_lt (dropBlock_lt (b * s) s k (C.lvl (C.outNode i)) hbs (C.lvl_lt (C.outNode i)))
    have hrow_le := evalRes_support_le_pow2 C isCut lvl' hmono1 hmono2
      (2 ^ (k - s)) (C.outNode i) hlvl_le
    unfold rowNnz R at hrow_gt
    omega

end ValiantLinearCircuitRigidity


-- ============================================================================
-- SECTION 3: Constructive Finite Counting Existence of Rigid `𝔽_2` Matrices
-- ============================================================================

section ConstructiveRigidMatrixExistence

/-- Constructive finite pigeonhole: any list of `< M` elements misses some `x : Fin M`. -/
def memNatList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (x = y) || memNatList x ys

theorem memNatList_eq_true_iff (x : Nat) :
    ∀ L : List Nat, memNatList x L = true ↔ x ∈ L
  | [] => by simp [memNatList]
  | y :: ys => by
      simp only [memNatList, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
      rw [memNatList_eq_true_iff x ys]

theorem length_filter_ne_lt (M : Nat) :
    ∀ (L : List Nat), M ∈ L → (L.filter (fun y => decide (y ≠ M))).length < L.length
  | [], h => by cases h
  | y :: ys, h => by
      simp only [List.filter, List.length_cons]
      by_cases hy : y = M
      · subst hy
        have hd : decide (y ≠ y) = false := decide_eq_false (fun hc => hc rfl)
        simp only [hd]
        have hfl : (ys.filter (fun z => decide (z ≠ y))).length ≤ ys.length :=
          List.length_filter_le _ _
        omega
      · have hd : decide (y ≠ M) = true := decide_eq_true hy
        rw [hd, List.length_cons]
        cases h with
        | head => exact False.elim (hy rfl)
        | tail _ htail =>
            have := length_filter_ne_lt M ys htail
            omega

theorem count_mem_range_le_length :
    ∀ (M : Nat) (L : List Nat),
      sumRange (fun x => if memNatList x L then 1 else 0) M ≤ L.length
  | 0, _ => Nat.zero_le _
  | M + 1, L => by
      simp only [sumRange]
      by_cases hm : memNatList M L = true
      · rw [if_pos hm]
        let L' := L.filter (fun y => decide (y ≠ M))
        have hlen_lt : L'.length < L.length :=
          length_filter_ne_lt M L ((memNatList_eq_true_iff M L).1 hm)
        have hcongr :
            sumRange (fun x => if memNatList x L then 1 else 0) M =
            sumRange (fun x => if memNatList x L' then 1 else 0) M := by
          apply sumRange_congr
          intro x hx
          have hiff : memNatList x L = true ↔ memNatList x L' = true := by
            rw [memNatList_eq_true_iff, memNatList_eq_true_iff]
            constructor
            · intro hxl
              exact List.mem_filter.2 ⟨hxl, decide_eq_true (by omega)⟩
            · intro hxl'
              exact (List.mem_filter.1 hxl').1
          by_cases h1 : memNatList x L = true
          · rw [if_pos h1, if_pos (hiff.1 h1)]
          · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.2 h2))]
        rw [hcongr]
        have hrec := count_mem_range_le_length M L'
        omega
      · rw [if_neg hm, Nat.add_zero]
        exact count_mem_range_le_length M L

theorem exists_absent_below (M : Nat) (L : List Nat) (h : L.length < M) :
    ∃ x, x < M ∧ x ∉ L := by
  have hsum := count_mem_range_le_length M L
  have hlt : sumRange (fun x => if memNatList x L then 1 else 0) M < M :=
    Nat.lt_of_le_of_lt hsum h
  have hfind : ∀ n, sumRange (fun x => if memNatList x L then 1 else 0) n < n →
      ∃ x, x < n ∧ x ∉ L := by
    intro n
    induction n with
    | zero => intro h0; omega
    | succ n ih =>
        intro hn
        simp only [sumRange] at hn
        by_cases hm : memNatList n L = true
        · rw [if_pos hm] at hn
          rcases ih (by omega) with ⟨x, hxn, hxnot⟩
          exact ⟨x, Nat.lt_succ_of_lt hxn, hxnot⟩
        · refine ⟨n, Nat.lt_succ_self n, ?_⟩
          intro hmem
          exact hm ((memNatList_eq_true_iff n L).2 hmem)
  exact hfind M hlt

/-- Exact binary encoding of Boolean vectors `Fin n → Bool` into `[0, 2^n)`. -/
def encodeVec : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f =>
      encodeVec n (fun i => f i.castSucc) +
        (if f ⟨n, Nat.lt_succ_self n⟩ then 2 ^ n else 0)

def decodeVec (n : Nat) (x : Nat) : Fin n → Bool :=
  fun i => decide ((x / 2 ^ i.val) % 2 = 1)

theorem encodeVec_lt : ∀ n (f : Fin n → Bool), encodeVec n f < 2 ^ n
  | 0, _ => Nat.zero_lt_one
  | n + 1, f => by
      simp only [encodeVec]
      have ih := encodeVec_lt n (fun i => f i.castSucc)
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
      cases f ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega

theorem decodeVec_encodeVec :
    ∀ n (f : Fin n → Bool) (i : Fin n), decodeVec n (encodeVec n f) i = f i
  | 0, _, i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | n + 1, f, i => by
      unfold decodeVec
      simp only [encodeVec]
      rcases i with ⟨v, hv⟩
      have hlt_lo := encodeVec_lt n (fun j => f j.castSucc)
      by_cases hvn : v < n
      · have hpow : 2 ^ n = 2 ^ v * 2 ^ (n - v) := by
          rw [← Nat.pow_add]; congr 1; omega
        have hpos : 1 ≤ n - v := by omega
        have h2div : 2 ^ (n - v) = 2 * 2 ^ (n - v - 1) := by
          have heq : n - v = (n - v - 1) + 1 := by omega
          conv => lhs; rw [heq]
          rw [Nat.pow_succ, Nat.mul_comm]
        have hih := decodeVec_encodeVec n (fun j => f j.castSucc) ⟨v, hvn⟩
        unfold decodeVec at hih
        have hval : f (⟨v, hvn⟩ : Fin n).castSucc = f ⟨v, hv⟩ := rfl
        rw [hval] at hih
        rcases Bool.eq_false_or_eq_true (f ⟨n, Nat.lt_succ_self n⟩) with hfn | hfn
        · simp only [hfn, ↓reduceIte]
          have hadd : (encodeVec n (fun j => f j.castSucc) + 2 ^ n) / 2 ^ v =
              encodeVec n (fun j => f j.castSucc) / 2 ^ v + 2 ^ (n - v) := by
            rw [hpow, Nat.add_mul_div_left _ _ (pow2_pos v)]
          have hmod : ((encodeVec n (fun j => f j.castSucc) + 2 ^ n) / 2 ^ v) % 2 =
              (encodeVec n (fun j => f j.castSucc) / 2 ^ v) % 2 := by
            rw [hadd, h2div, Nat.add_mul_mod_self_left]
          exact (congrArg (fun z => decide (z = 1)) hmod).trans hih
        · simp only [hfn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hih
      · have hveq : v = n := by omega
        subst hveq
        rcases Bool.eq_false_or_eq_true (f ⟨v, hv⟩) with hfn | hfn
        · simp only [hfn, ↓reduceIte]
          have hdiv : (encodeVec v (fun j => f j.castSucc) + 2 ^ v) / 2 ^ v = 1 := by
            have h1 : encodeVec v (fun j => f j.castSucc) + 2 ^ v =
                encodeVec v (fun j => f j.castSucc) + 2 ^ v * 1 := by simp
            rw [h1, Nat.add_mul_div_left _ _ (pow2_pos v), Nat.div_eq_of_lt hlt_lo]
          exact congrArg (fun z => decide (z % 2 = 1)) hdiv
        · simp only [hfn, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          have hdiv : encodeVec v (fun j => f j.castSucc) / 2 ^ v = 0 :=
            Nat.div_eq_of_lt hlt_lo
          exact congrArg (fun z => decide (z % 2 = 1)) hdiv

theorem encodeVec_inj {n : Nat} {f g : Fin n → Bool}
    (h : encodeVec n f = encodeVec n g) : ∀ i, f i = g i := by
  intro i
  rw [← decodeVec_encodeVec n f i, ← decodeVec_encodeVec n g i, h]

/-- Encode an `N × N` matrix row-by-row into `[0, 2^(N * N))`. -/
def encodeMatRows (N : Nat) : (m : Nat) → (Fin m → Fin N → Bool) → Nat
  | 0, _ => 0
  | m + 1, R =>
      encodeMatRows N m (fun i => R i.castSucc) * 2 ^ N +
        encodeVec N (R ⟨m, Nat.lt_succ_self m⟩)

theorem encodeMatRows_lt (N : Nat) :
    ∀ m (R : Fin m → Fin N → Bool), encodeMatRows N m R < 2 ^ (m * N)
  | 0, _ => by simp [encodeMatRows]
  | m + 1, R => by
      simp only [encodeMatRows]
      have ih := encodeMatRows_lt N m (fun i => R i.castSucc)
      have hv := encodeVec_lt N (R ⟨m, Nat.lt_succ_self m⟩)
      have hpow : 2 ^ ((m + 1) * N) = 2 ^ (m * N) * 2 ^ N := by
        rw [Nat.succ_mul, Nat.pow_add]
      have hmul : (encodeMatRows N m (fun i => R i.castSucc) + 1) * 2 ^ N ≤ 2 ^ (m * N) * 2 ^ N :=
        Nat.mul_le_mul_right (2 ^ N) ih
      rw [Nat.add_mul, Nat.one_mul, ← hpow] at hmul
      omega

theorem encodeMatRows_inj (N : Nat) :
    ∀ m (A B : Fin m → Fin N → Bool),
      encodeMatRows N m A = encodeMatRows N m B → ∀ i j, A i j = B i j
  | 0, _, _, _, i, _ => False.elim (Nat.not_lt_zero i.val i.isLt)
  | m + 1, A, B, heq, i, j => by
      simp only [encodeMatRows] at heq
      have hltA := encodeVec_lt N (A ⟨m, Nat.lt_succ_self m⟩)
      have hltB := encodeVec_lt N (B ⟨m, Nat.lt_succ_self m⟩)
      have hpos := pow2_pos N
      have hmodA : (encodeMatRows N m (fun k => A k.castSucc) * 2 ^ N +
          encodeVec N (A ⟨m, Nat.lt_succ_self m⟩)) % 2 ^ N =
          encodeVec N (A ⟨m, Nat.lt_succ_self m⟩) := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hltA]
      have hmodB : (encodeMatRows N m (fun k => B k.castSucc) * 2 ^ N +
          encodeVec N (B ⟨m, Nat.lt_succ_self m⟩)) % 2 ^ N =
          encodeVec N (B ⟨m, Nat.lt_succ_self m⟩) := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hltB]
      have hlast : encodeVec N (A ⟨m, Nat.lt_succ_self m⟩) =
          encodeVec N (B ⟨m, Nat.lt_succ_self m⟩) := by
        rw [← hmodA, heq, hmodB]
      have hdivA : (encodeMatRows N m (fun k => A k.castSucc) * 2 ^ N +
          encodeVec N (A ⟨m, Nat.lt_succ_self m⟩)) / 2 ^ N =
          encodeMatRows N m (fun k => A k.castSucc) := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hltA, Nat.add_zero]
      have hdivB : (encodeMatRows N m (fun k => B k.castSucc) * 2 ^ N +
          encodeVec N (B ⟨m, Nat.lt_succ_self m⟩)) / 2 ^ N =
          encodeMatRows N m (fun k => B k.castSucc) := by
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hltB, Nat.add_zero]
      have hpref : encodeMatRows N m (fun k => A k.castSucc) =
          encodeMatRows N m (fun k => B k.castSucc) := by
        rw [← hdivA, heq, hdivB]
      rcases i with ⟨v, hv⟩
      by_cases hvm : v < m
      · exact encodeMatRows_inj N m (fun k => A k.castSucc) (fun k => B k.castSucc) hpref
          ⟨v, hvm⟩ j
      · have hveq : v = m := by omega
        subst hveq
        exact encodeVec_inj hlast j

def encodeMat (N : Nat) (M : F2Mat N) : Nat :=
  encodeMatRows N N M

def decodeMatRows (N : Nat) : (m : Nat) → Nat → (Fin m → Fin N → Bool)
  | 0, _, i => False.elim (Nat.not_lt_zero i.val i.isLt)
  | m + 1, x, i =>
      if hi : i.val < m then
        decodeMatRows N m (x / 2 ^ N) ⟨i.val, hi⟩
      else
        decodeVec N (x % 2 ^ N)

theorem encodeMatRows_decodeMatRows (N : Nat) :
    ∀ m x, x < 2 ^ (m * N) → encodeMatRows N m (decodeMatRows N m x) = x
  | 0, x, hx => by simp at hx; subst hx; rfl
  | m + 1, x, hx => by
      simp only [encodeMatRows]
      have hpow : 2 ^ ((m + 1) * N) = 2 ^ (m * N) * 2 ^ N := by
        rw [Nat.succ_mul, Nat.pow_add]
      have hdiv_lt : x / 2 ^ N < 2 ^ (m * N) := by
        rw [hpow] at hx
        exact (Nat.div_lt_iff_lt_mul (pow2_pos N)).2 hx
      have hpref_eq :
          (fun i : Fin m => decodeMatRows N (m + 1) x i.castSucc) =
          decodeMatRows N m (x / 2 ^ N) := by
        funext i
        change (if hi : i.val < m then decodeMatRows N m (x / 2 ^ N) ⟨i.val, hi⟩
                else decodeVec N (x % 2 ^ N)) = decodeMatRows N m (x / 2 ^ N) i
        rw [dif_pos i.isLt]
      have hlast_eq :
          decodeMatRows N (m + 1) x ⟨m, Nat.lt_succ_self m⟩ = decodeVec N (x % 2 ^ N) := by
        unfold decodeMatRows
        rw [dif_neg (Nat.lt_irrefl m)]
      rw [hpref_eq, hlast_eq, encodeMatRows_decodeMatRows N m (x / 2 ^ N) hdiv_lt]
      have hmod_lt : x % 2 ^ N < 2 ^ N := Nat.mod_lt x (pow2_pos N)
      have hdec_enc : ∀ n y, y < 2 ^ n → encodeVec n (decodeVec n y) = y := by
        intro n
        induction n with
        | zero => intro y hy; simp at hy; subst hy; rfl
        | succ n ihn =>
            intro y hy
            simp only [encodeVec]
            have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ, Nat.mul_two]
            have hmod_n : y % 2 ^ n < 2 ^ n := Nat.mod_lt y (pow2_pos n)
            have hpref_vec :
                (fun i : Fin n => decodeVec (n + 1) y i.castSucc) =
                decodeVec n (y % 2 ^ n) := by
              funext i
              unfold decodeVec
              have hdiv_mod : ((y % 2 ^ n) / 2 ^ i.val) % 2 = (y / 2 ^ i.val) % 2 := by
                have hp : 2 ^ n = 2 ^ i.val * 2 ^ (n - i.val) := by
                  rw [← Nat.pow_add]; congr 1; omega
                have h2d : 2 ^ (n - i.val) = 2 * 2 ^ (n - i.val - 1) := by
                  have heq : n - i.val = (n - i.val - 1) + 1 := by omega
                  conv => lhs; rw [heq]
                  rw [Nat.pow_succ, Nat.mul_comm]
                have hrepr : y = 2 ^ i.val * ((y / 2 ^ n) * 2 ^ (n - i.val)) + y % 2 ^ n := by
                  have hd := Nat.div_add_mod y (2 ^ n)
                  calc
                    y = 2 ^ n * (y / 2 ^ n) + y % 2 ^ n := hd.symm
                    _ = (2 ^ i.val * 2 ^ (n - i.val)) * (y / 2 ^ n) + y % 2 ^ n := by rw [hp]
                    _ = 2 ^ i.val * ((y / 2 ^ n) * 2 ^ (n - i.val)) + y % 2 ^ n := by
                          rw [Nat.mul_assoc (2 ^ i.val), Nat.mul_comm (2 ^ (n - i.val)) (y / 2 ^ n)]
                conv => rhs; rw [hrepr]
                rw [Nat.mul_add_div (pow2_pos i.val)]
                have heq2 : (y / 2 ^ n) * 2 ^ (n - i.val) =
                    2 * ((y / 2 ^ n) * 2 ^ (n - i.val - 1)) := by
                  rw [h2d, Nat.mul_left_comm]
                rw [heq2, Nat.mul_add_mod]
              exact congrArg (fun z => decide (z = 1)) hdiv_mod.symm
            rw [hpref_vec, ihn (y % 2 ^ n) hmod_n]
            unfold decodeVec
            have hd := Nat.div_add_mod y (2 ^ n)
            have hq2 : y / 2 ^ n < 2 := by
              have hlt' : y < 2 * 2 ^ n := by omega
              exact (Nat.div_lt_iff_lt_mul (pow2_pos n)).2 hlt'
            by_cases hq : y / 2 ^ n = 1
            · rw [hq] at hd ⊢
              simp only [Nat.mul_one] at hd
              simp only [show (1 % 2 = 1) from rfl, decide_true, ↓reduceIte]
              omega
            · have hq0 : y / 2 ^ n = 0 :=
                Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hq2) hq))
              rw [hq0] at hd ⊢
              simp only [Nat.mul_zero, Nat.zero_add] at hd
              simp only [Nat.zero_mod, Nat.zero_ne_one, decide_false, Bool.false_eq_true,
                ↓reduceIte, Nat.add_zero]
              omega
      rw [hdec_enc N (x % 2 ^ N) hmod_lt]
      have hd := Nat.div_add_mod x (2 ^ N)
      rw [Nat.mul_comm]
      exact hd

/-- Enumerate ALL bit-vectors of length `n` with Hamming weight `≤ s`! -/
def sparseVecs : (n s : Nat) → List (Fin n → Bool)
  | 0, _ => [fun i => False.elim (Nat.not_lt_zero i.val i.isLt)]
  | _ + 1, 0 => [fun _ => false]
  | n + 1, s + 1 =>
      (sparseVecs n (s + 1)).map (fun f i =>
        if hi : i.val < n then f ⟨i.val, hi⟩ else false) ++
      (sparseVecs n s).map (fun f i =>
        if hi : i.val < n then f ⟨i.val, hi⟩ else true)

theorem sparseVecs_length :
    ∀ n s, (sparseVecs n s).length = sumRange (fun j => binom n j) (s + 1)
  | 0, s => by
      simp only [sparseVecs, List.length_cons, List.length_nil]
      rw [sumRange_shift]
      simp only [binom]
      rw [sumRange_const, Nat.mul_zero]
  | n + 1, 0 => by simp [sparseVecs, sumRange, binom]
  | n + 1, s + 1 => by
      simp only [sparseVecs, List.length_append, List.length_map,
        sparseVecs_length n (s + 1), sparseVecs_length n s]
      rw [sumRange_shift (fun j => binom (n + 1) j) (s + 1)]
      rw [sumRange_shift (fun j => binom n j) (s + 1)]
      simp only [binom]
      have hadd :
          sumRange (fun j => binom n j + binom n (j + 1)) (s + 1) =
          sumRange (fun j => binom n j) (s + 1) + sumRange (fun j => binom n (j + 1)) (s + 1) :=
        sumRange_add _ _ (s + 1)
      rw [hadd]
      omega

theorem mem_sparseVecs_of_weight_le :
    ∀ n s (f : Fin n → Bool),
      finSum n (fun j => if f j then 1 else 0) ≤ s → f ∈ sparseVecs n s
  | 0, _, f, _ => by
      simp only [sparseVecs, List.mem_cons]
      left
      funext i
      exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | n + 1, 0, f, hwt => by
      simp only [sparseVecs, List.mem_cons]
      left
      funext i
      have hall0 : ∀ j : Fin (n + 1), f j = false := by
        have hlem : ∀ m (g : Fin m → Bool),
            finSum m (fun j => if g j then 1 else 0) = 0 → ∀ j, g j = false := by
          intro m
          induction m with
          | zero => intro _ _ j; exact False.elim (Nat.not_lt_zero j.val j.isLt)
          | succ m ihm =>
              intro g hg j
              simp only [finSum] at hg
              have hlast : g ⟨m, Nat.lt_succ_self m⟩ = false := by
                cases hg_last : g ⟨m, Nat.lt_succ_self m⟩ with
                | false => rfl
                | true => rw [hg_last] at hg; simp at hg
              rw [hlast] at hg
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hg
              rcases j with ⟨v, hv⟩
              by_cases hvm : v < m
              · exact ihm (fun k => g k.castSucc) hg ⟨v, hvm⟩
              · have hveq : v = m := by omega
                subst hveq; exact hlast
        exact hlem (n + 1) f (by omega)
      exact hall0 i
  | n + 1, s + 1, f, hwt => by
      simp only [sparseVecs, List.mem_append, List.mem_map]
      simp only [finSum] at hwt
      cases hlast : f ⟨n, Nat.lt_succ_self n⟩ with
      | false =>
          rw [hlast] at hwt
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hwt
          left
          refine ⟨fun i => f i.castSucc,
            mem_sparseVecs_of_weight_le n (s + 1) (fun i => f i.castSucc) hwt, ?_⟩
          funext i
          rcases i with ⟨v, hv⟩
          by_cases hvn : v < n
          · rw [dif_pos hvn]; rfl
          · rw [dif_neg hvn]
            have hveq : v = n := by omega
            subst hveq; exact hlast.symm
      | true =>
          rw [hlast] at hwt
          simp at hwt
          right
          refine ⟨fun i => f i.castSucc,
            mem_sparseVecs_of_weight_le n s (fun i => f i.castSucc) hwt, ?_⟩
          funext i
          rcases i with ⟨v, hv⟩
          by_cases hvn : v < n
          · rw [dif_pos hvn]; rfl
          · rw [dif_neg hvn]
            have hveq : v = n := by omega
            subst hveq; exact hlast.symm

/-- Enumerate ALL `m × N` matrices whose rows belong to a finite list `rowPool`. -/
def allRowTuples {α : Type} (rowPool : List α) : (m : Nat) → List (Fin m → α)
  | 0 => [fun i => False.elim (Nat.not_lt_zero i.val i.isLt)]
  | m + 1 =>
      (allRowTuples rowPool m).flatMap (fun prev =>
        rowPool.map (fun row i => if hi : i.val < m then prev ⟨i.val, hi⟩ else row))

theorem length_flatMap_const {α β : Type} (k : Nat) (f : α → List β)
    (hf : ∀ a, (f a).length = k) :
    ∀ L : List α, (L.flatMap f).length = L.length * k
  | [] => by simp
  | a :: as => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        hf a, length_flatMap_const k f hf as, Nat.succ_mul]
      omega

theorem allRowTuples_length {α : Type} (rowPool : List α) :
    ∀ m, (allRowTuples rowPool m).length = rowPool.length ^ m
  | 0 => rfl
  | m + 1 => by
      simp only [allRowTuples]
      rw [length_flatMap_const rowPool.length _ (fun _ => List.length_map _)]
      rw [allRowTuples_length rowPool m, Nat.pow_succ]

theorem mem_allRowTuples {α : Type} (rowPool : List α) :
    ∀ m (M : Fin m → α), (∀ i, M i ∈ rowPool) → M ∈ allRowTuples rowPool m
  | 0, M, _ => by
      simp only [allRowTuples, List.mem_cons]
      left
      funext i
      exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | m + 1, M, hM => by
      simp only [allRowTuples, List.mem_flatMap, List.mem_map]
      refine ⟨fun i => M i.castSucc,
        mem_allRowTuples rowPool m (fun i => M i.castSucc) (fun i => hM i.castSucc),
        M ⟨m, Nat.lt_succ_self m⟩, hM ⟨m, Nat.lt_succ_self m⟩, ?_⟩
      funext i
      rcases i with ⟨v, hv⟩
      by_cases hvm : v < m
      · rw [dif_pos hvm]; rfl
      · rw [dif_neg hvm]
        have hveq : v = m := by omega
        subst hveq; rfl

/--
  CONSTRUCTIVE EXISTENCE OF RIGID `𝔽_2` MATRICES (ZERO CHOICE!):
  If `2 ^ (2 * N * r) * (∑_{j=0}^s C(N, j)) ^ N < 2 ^ (N * N)`, then there
  constructively exists an `N × N` `𝔽_2`-matrix `M` that is `(r, s)`-row-rigid!
-/
theorem exists_rigid_f2_matrix_of_counting (N r s : Nat)
    (hcount : 2 ^ (2 * N * r) * (sumRange (fun j => binom N j) (s + 1)) ^ N < 2 ^ (N * N)) :
    ∃ M : F2Mat N, IsRowRigid N M r s := by
  let allVecsN := sparseVecs N N
  have hallVecsN_len : allVecsN.length = 2 ^ N := by
    dsimp only [allVecsN]
    rw [sparseVecs_length]
    have hbt := binom_theorem 1 1 N
    have hcongr :
        sumRange (fun j => binom N j) (N + 1) =
        sumRange (fun j => binom N j * 1 ^ j * 1 ^ (N - j)) (N + 1) := by
      apply sumRange_congr
      intro j _
      simp
    rw [hcongr, hbt]
  let allFactorMats := allRowTuples allVecsN r
  let allRankLePairs := allFactorMats.flatMap (fun U =>
    allFactorMats.map (fun V => f2OuterSum N r U V))
  let allSparseMats := allRowTuples (sparseVecs N s) N
  let allNonRigidCodes : List Nat := allRankLePairs.flatMap (fun L =>
    allSparseMats.map (fun R => encodeMat N (fun i j => xor (L i j) (R i j))))
  have hlen_factors : allFactorMats.length = 2 ^ (N * r) := by
    dsimp only [allFactorMats]
    rw [allRowTuples_length, hallVecsN_len, ← Nat.pow_mul]
  have hlen_rank : allRankLePairs.length = 2 ^ (2 * N * r) := by
    dsimp only [allRankLePairs]
    rw [length_flatMap_const allFactorMats.length _ (fun _ => List.length_map _)]
    rw [hlen_factors, ← Nat.pow_add]
    congr 1
    have h1 : 2 * N * r = N * r + N * r := by
      rw [Nat.two_mul, Nat.add_mul]
    omega
  have hlen_sparse : allSparseMats.length = (sumRange (fun j => binom N j) (s + 1)) ^ N := by
    dsimp only [allSparseMats]
    rw [allRowTuples_length, sparseVecs_length]
  have hlen_codes :
      allNonRigidCodes.length = 2 ^ (2 * N * r) * (sumRange (fun j => binom N j) (s + 1)) ^ N := by
    dsimp only [allNonRigidCodes]
    rw [length_flatMap_const allSparseMats.length _ (fun _ => List.length_map _)]
    rw [hlen_rank, hlen_sparse]
  rcases exists_absent_below (2 ^ (N * N)) allNonRigidCodes (by rw [hlen_codes]; exact hcount) with
    ⟨code, hcode_lt, hcode_absent⟩
  let M : F2Mat N := decodeMatRows N N code
  refine ⟨M, ?_⟩
  intro L R hsplit ⟨U, V, hUV⟩
  -- Suppose for contradiction every row of R had weight ≤ s
  by_cases hex : ∃ i : Fin N, s < rowNnz N R i
  · exact hex
  · exfalso
    have hrow_le : ∀ i : Fin N, rowNnz N R i ≤ s := by
      intro i
      by_cases hi : rowNnz N R i ≤ s
      · exact hi
      · exact False.elim (hex ⟨i, Nat.lt_of_not_ge hi⟩)
    -- Show U ∈ allFactorMats, V ∈ allFactorMats, R ∈ allSparseMats!
    have hvec_wt_le : ∀ f : Fin N → Bool, finSum N (fun j => if f j then 1 else 0) ≤ N := by
      intro f
      have h1 : finSum N (fun j => if f j then 1 else 0) ≤ finSum N (fun _ => 1) :=
        finSum_le (fun j => by cases f j <;> simp)
      rw [finSum_one] at h1
      exact h1
    have hUmem : U ∈ allFactorMats :=
      mem_allRowTuples allVecsN r U (fun t => mem_sparseVecs_of_weight_le N N (U t) (hvec_wt_le (U t)))
    have hVmem : V ∈ allFactorMats :=
      mem_allRowTuples allVecsN r V (fun t => mem_sparseVecs_of_weight_le N N (V t) (hvec_wt_le (V t)))
    have hLmem : f2OuterSum N r U V ∈ allRankLePairs := by
      dsimp only [allRankLePairs]
      exact List.mem_flatMap.2 ⟨U, hUmem, List.mem_map.2 ⟨V, hVmem, rfl⟩⟩
    have hRmem : R ∈ allSparseMats :=
      mem_allRowTuples (sparseVecs N s) N R (fun i => mem_sparseVecs_of_weight_le N s (R i) (hrow_le i))
    have hcode_eq : encodeMat N (fun i j => xor (f2OuterSum N r U V i j) (R i j)) = code := by
      have hmat_eq : (fun i j => xor (f2OuterSum N r U V i j) (R i j)) = M := by
        funext i j
        rw [hsplit i j, hUV i j]
      rw [hmat_eq]
      unfold encodeMat M
      exact encodeMatRows_decodeMatRows N N code hcode_lt
    have hmem_code : code ∈ allNonRigidCodes := by
      rw [← hcode_eq]
      dsimp only [allNonRigidCodes]
      exact List.mem_flatMap.2 ⟨f2OuterSum N r U V, hLmem, List.mem_map.2 ⟨R, hRmem, rfl⟩⟩
    exact hcode_absent hmem_code

end ConstructiveRigidMatrixExistence


-- ============================================================================
-- SECTION 4: ORIGINAL ROUTE A DISCOVERY — Exact `𝔽_2` Möbius-Cutoff
--            Non-Rigidity of ALL Symmetric Inner-Product Matrices
--            (Including `[⟨x, y⟩ ≡ 0 (mod 3)]`!)
-- ============================================================================

section MobiusCutoffNonRigidity

theorem sumRange_eq_finSum (f : Nat → Nat) :
    ∀ n, sumRange f n = finSum n (fun i => f i.val)
  | 0 => rfl
  | n + 1 => by simp [sumRange, finSum, sumRange_eq_finSum f n]

theorem finXor_eq_of_len_eq :
    ∀ {m n : Nat} (_ : m = n) (f : Fin m → Bool) (g : Fin n → Bool),
      (∀ (i : Nat) (hm : i < m) (hn : i < n), f ⟨i, hm⟩ = g ⟨i, hn⟩) →
      finXor m f = finXor n g
  | _, _, rfl, _, _, hfg => finXor_congr (fun i => hfg i.val i.isLt i.isLt)

/-- Exact `d`-bit vector type `Fin d → Bool`. -/
abbrev BitVec (d : Nat) := Fin d → Bool

def popcountVec (d : Nat) (v : BitVec d) : Nat :=
  finSum d (fun i => if v i then 1 else 0)

def andVec {d : Nat} (x y : BitVec d) : BitVec d :=
  fun i => x i && y i

def submaskVec : (d : Nat) → BitVec d → BitVec d → Bool
  | 0, _, _ => true
  | d + 1, s, x =>
      submaskVec d (fun i => s i.castSucc) (fun i => x i.castSucc) &&
      (!(s ⟨d, Nat.lt_succ_self d⟩) || x ⟨d, Nat.lt_succ_self d⟩)

theorem submaskVec_and {d : Nat} (s x y : BitVec d) :
    (submaskVec d s x && submaskVec d s y) = submaskVec d s (andVec x y) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [submaskVec]
      have h1 := ih (fun i => s i.castSucc) (fun i => x i.castSucc) (fun i => y i.castSucc)
      have hand_eq : (fun i : Fin d => andVec x y i.castSucc) =
          andVec (fun i => x i.castSucc) (fun i => y i.castSucc) := rfl
      rw [hand_eq, ← h1]
      unfold andVec
      cases submaskVec d (fun i => s i.castSucc) (fun i => x i.castSucc) <;>
        cases submaskVec d (fun i => s i.castSucc) (fun i => y i.castSucc) <;>
        cases s ⟨d, Nat.lt_succ_self d⟩ <;>
        cases x ⟨d, Nat.lt_succ_self d⟩ <;>
        cases y ⟨d, Nat.lt_succ_self d⟩ <;> rfl

theorem popcountVec_le_of_submask :
    ∀ (d : Nat) (s x : BitVec d), submaskVec d s x = true → popcountVec d s ≤ popcountVec d x
  | 0, _, _, _ => Nat.le_refl 0
  | d + 1, s, x, hsub => by
      simp only [submaskVec, Bool.and_eq_true] at hsub
      rcases hsub with ⟨hlo, hhi⟩
      have ih := popcountVec_le_of_submask d (fun i => s i.castSucc) (fun i => x i.castSucc) hlo
      unfold popcountVec at ih ⊢
      dsimp only at ih
      simp only [finSum]
      cases hs : s ⟨d, Nat.lt_succ_self d⟩ <;> cases hx : x ⟨d, Nat.lt_succ_self d⟩
      · simp; exact ih
      · simp; omega
      · rw [hs, hx] at hhi; cases hhi
      · simp; omega

/-- Exact `𝔽_2` Möbius transform of a symmetric weight predicate `g : Nat → Bool`. -/
def mobiusF2 (g : Nat → Bool) : Nat → Bool
  | 0 => g 0
  | k + 1 => xor (mobiusF2 g k) (mobiusF2 (fun n => g (n + 1)) k)

/-- Sum over all `2^d` bit-vectors via `Fin (2^d)` and `decodeVec d`. -/
def vecXor (d : Nat) (f : BitVec d → Bool) : Bool :=
  finXor (2 ^ d) (fun idx => f (decodeVec d idx.val))

def vecNatSum (d : Nat) (f : BitVec d → Nat) : Nat :=
  finSum (2 ^ d) (fun idx => f (decodeVec d idx.val))

theorem finXor_split_half (n : Nat) (f : Fin (n + n) → Bool) :
    finXor (n + n) f =
      xor (finXor n (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n n)⟩))
          (finXor n (fun i => f ⟨n + i.val, by omega⟩)) := by
  have hgen : ∀ m (g : Fin (n + m) → Bool),
      finXor (n + m) g =
        xor (finXor n (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩))
            (finXor m (fun i => g ⟨n + i.val, by omega⟩)) := by
    intro m
    induction m with
    | zero =>
        intro g
        simp only [finXor, Bool.xor_false]
        rfl
    | succ m ihm =>
        intro g
        have hstepL : finXor (n + (m + 1)) g =
            xor (finXor (n + m) (fun i => g i.castSucc))
                (g ⟨n + m, Nat.lt_succ_self (n + m)⟩) := rfl
        have hstepR : finXor (m + 1) (fun i => g ⟨n + i.val, by omega⟩) =
            xor (finXor m (fun i => g ⟨n + i.val, by omega⟩))
                (g ⟨n + m, Nat.lt_succ_self (n + m)⟩) := rfl
        rw [hstepL, hstepR, ihm (fun i => g i.castSucc)]
        have h1 : (fun i : Fin n => g (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩ : Fin (n + m)).castSucc) =
            (fun i : Fin n => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n (m + 1))⟩) := rfl
        have h2 : (fun i : Fin m => g (⟨n + i.val, by omega⟩ : Fin (n + m)).castSucc) =
            (fun i : Fin m => g ⟨n + i.val, by omega⟩) := rfl
        rw [h1, h2]
        cases finXor n (fun i => g ⟨i.val, _⟩) <;>
          cases finXor m (fun i => g ⟨n + i.val, _⟩) <;>
          cases g ⟨n + m, _⟩ <;> rfl
  exact hgen n f

theorem finSum_split_half (n : Nat) (f : Fin (n + n) → Nat) :
    finSum (n + n) f =
      finSum n (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n n)⟩) +
      finSum n (fun i => f ⟨n + i.val, by omega⟩) := by
  have hgen : ∀ m (g : Fin (n + m) → Nat),
      finSum (n + m) g =
        finSum n (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩) +
        finSum m (fun i => g ⟨n + i.val, by omega⟩) := by
    intro m
    induction m with
    | zero => intro g; simp [finSum]
    | succ m ihm =>
        intro g
        have hstepL : finSum (n + (m + 1)) g =
            finSum (n + m) (fun i => g i.castSucc) +
            g ⟨n + m, Nat.lt_succ_self (n + m)⟩ := rfl
        have hstepR : finSum (m + 1) (fun i => g ⟨n + i.val, by omega⟩) =
            finSum m (fun i => g ⟨n + i.val, by omega⟩) +
            g ⟨n + m, Nat.lt_succ_self (n + m)⟩ := rfl
        rw [hstepL, hstepR, ihm (fun i => g i.castSucc)]
        have h1 : (fun i : Fin n => g (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩ : Fin (n + m)).castSucc) =
            (fun i : Fin n => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n (m + 1))⟩) := rfl
        have h2 : (fun i : Fin m => g (⟨n + i.val, by omega⟩ : Fin (n + m)).castSucc) =
            (fun i : Fin m => g ⟨n + i.val, by omega⟩) := rfl
        rw [h1, h2]
        omega
  exact hgen n f

/-- Extend a `d`-bit vector by appending top bit `b` at coordinate `d`. -/
def snocBit {d : Nat} (v : BitVec d) (b : Bool) : BitVec (d + 1) :=
  fun i => if hi : i.val < d then v ⟨i.val, hi⟩ else b

theorem decodeVec_succ_lo (d : Nat) (idx : Fin (2 ^ d)) :
    decodeVec (d + 1) idx.val = snocBit (decodeVec d idx.val) false := by
  funext i
  unfold decodeVec snocBit
  rcases i with ⟨v, hv⟩
  by_cases hvd : v < d
  · rw [dif_pos hvd]
  · rw [dif_neg hvd]
    have hveq : v = d := by omega
    subst hveq
    rw [Nat.div_eq_of_lt idx.isLt]
    rfl

theorem decodeVec_succ_hi (d : Nat) (idx : Fin (2 ^ d)) :
    decodeVec (d + 1) (2 ^ d + idx.val) = snocBit (decodeVec d idx.val) true := by
  funext i
  unfold decodeVec snocBit
  rcases i with ⟨v, hv⟩
  by_cases hvd : v < d
  · rw [dif_pos hvd]
    have hpow : 2 ^ d = 2 ^ v * 2 ^ (d - v) := by rw [← Nat.pow_add]; congr 1; omega
    have h2d : 2 ^ (d - v) = 2 * 2 ^ (d - v - 1) := by
      have heq : d - v = (d - v - 1) + 1 := by omega
      conv => lhs; rw [heq]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : ∀ a, (2 ^ d + a) / 2 ^ v = 2 ^ (d - v) + a / 2 ^ v := fun a => by
      rw [hpow, Nat.mul_add_div (pow2_pos v)]
    have hmod : ((2 ^ d + idx.val) / 2 ^ v) % 2 = (idx.val / 2 ^ v) % 2 := by
      rw [hdiv idx.val, h2d, Nat.mul_add_mod]
    exact congrArg (fun z => decide (z = 1)) hmod
  · rw [dif_neg hvd]
    have hveq : v = d := by omega
    subst hveq
    have hdiv : (2 ^ v + idx.val) / 2 ^ v = 1 := by
      have h1 : 2 ^ v + idx.val = 2 ^ v * 1 + idx.val := by simp
      rw [h1, Nat.mul_add_div (pow2_pos v), Nat.div_eq_of_lt idx.isLt]
    rw [hdiv]
    rfl

theorem vecXor_succ (d : Nat) (f : BitVec (d + 1) → Bool) :
    vecXor (d + 1) f =
      xor (vecXor d (fun v => f (snocBit v false)))
          (vecXor d (fun v => f (snocBit v true))) := by
  unfold vecXor
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
  have hcast :
      finXor (2 ^ (d + 1)) (fun idx => f (decodeVec (d + 1) idx.val)) =
      finXor (2 ^ d + 2 ^ d) (fun idx => f (decodeVec (d + 1) idx.val)) := by
    rw [hpow]
  rw [hcast, finXor_split_half]
  congr 1
  · apply finXor_congr; intro idx; rw [decodeVec_succ_lo]
  · apply finXor_congr; intro idx; rw [decodeVec_succ_hi]

theorem vecNatSum_succ (d : Nat) (f : BitVec (d + 1) → Nat) :
    vecNatSum (d + 1) f =
      vecNatSum d (fun v => f (snocBit v false)) +
      vecNatSum d (fun v => f (snocBit v true)) := by
  unfold vecNatSum
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
  have hcast :
      finSum (2 ^ (d + 1)) (fun idx => f (decodeVec (d + 1) idx.val)) =
      finSum (2 ^ d + 2 ^ d) (fun idx => f (decodeVec (d + 1) idx.val)) := by
    rw [hpow]
  rw [hcast, finSum_split_half]
  congr 1
  · apply finSum_congr; intro idx; rw [decodeVec_succ_lo]
  · apply finSum_congr; intro idx; rw [decodeVec_succ_hi]

theorem popcountVec_snoc {d : Nat} (v : BitVec d) (b : Bool) :
    popcountVec (d + 1) (snocBit v b) = popcountVec d v + (if b then 1 else 0) := by
  unfold popcountVec
  simp only [finSum]
  have hpref :
      finSum d (fun i => if snocBit v b i.castSucc then 1 else 0) =
      finSum d (fun i => if v i then 1 else 0) := by
    apply finSum_congr
    intro i
    unfold snocBit
    have hi : i.castSucc.val < d := i.isLt
    rw [dif_pos hi]; rfl
  have hlast : snocBit v b ⟨d, Nat.lt_succ_self d⟩ = b := by
    unfold snocBit
    rw [dif_neg (Nat.lt_irrefl d)]
  rw [hpref, hlast]

theorem submaskVec_snoc {d : Nat} (s x : BitVec d) (bs bx : Bool) :
    submaskVec (d + 1) (snocBit s bs) (snocBit x bx) =
      (submaskVec d s x && (!bs || bx)) := by
  simp only [submaskVec]
  have hpref_s : (fun i : Fin d => snocBit s bs i.castSucc) = s := by
    funext i; unfold snocBit; have hi : i.castSucc.val < d := i.isLt; rw [dif_pos hi]; rfl
  have hpref_x : (fun i : Fin d => snocBit x bx i.castSucc) = x := by
    funext i; unfold snocBit; have hi : i.castSucc.val < d := i.isLt; rw [dif_pos hi]; rfl
  have hlast_s : snocBit s bs ⟨d, Nat.lt_succ_self d⟩ = bs := by
    unfold snocBit; rw [dif_neg (Nat.lt_irrefl d)]
  have hlast_x : snocBit x bx ⟨d, Nat.lt_succ_self d⟩ = bx := by
    unfold snocBit; rw [dif_neg (Nat.lt_irrefl d)]
  rw [hpref_s, hpref_x, hlast_s, hlast_x]

theorem snocBit_eta {d : Nat} (x : BitVec (d + 1)) :
    x = snocBit (fun i => x i.castSucc) (x ⟨d, Nat.lt_succ_self d⟩) := by
  funext i
  unfold snocBit
  rcases i with ⟨v, hv⟩
  by_cases hvd : v < d
  · rw [dif_pos hvd]; rfl
  · rw [dif_neg hvd]
    have hveq : v = d := by omega
    subst hveq; rfl

/--
  EXACT `𝔽_2` MÖBIUS INVERSION ON THE BOOLEAN HYPERCUBE:
  For EVERY `d`, EVERY predicate `g : Nat → Bool`, and EVERY `z : BitVec d`:
    `g (popcountVec d z) = ⨁_{S ∈ {0,1}^d} (mobiusF2 g (popcountVec d S) && submaskVec d S z)`.
-/
theorem mobiusF2_hypercube_inversion :
    ∀ (d : Nat) (g : Nat → Bool) (z : BitVec d),
      vecXor d (fun s => mobiusF2 g (popcountVec d s) && submaskVec d s z) =
      g (popcountVec d z)
  | 0, g, z => by
      unfold vecXor popcountVec submaskVec mobiusF2
      simp [finXor, finSum]
  | d + 1, g, z => by
      rw [vecXor_succ]
      let zlo : BitVec d := fun i => z i.castSucc
      let zhi : Bool := z ⟨d, Nat.lt_succ_self d⟩
      have hz_eq : z = snocBit zlo zhi := snocBit_eta z
      rw [hz_eq, popcountVec_snoc]
      -- Simplify the bs = false half and the bs = true half!
      have hlo :
          vecXor d (fun s => mobiusF2 g (popcountVec (d + 1) (snocBit s false)) &&
                             submaskVec (d + 1) (snocBit s false) (snocBit zlo zhi)) =
          g (popcountVec d zlo) := by
        have hcongr :
            vecXor d (fun s => mobiusF2 g (popcountVec (d + 1) (snocBit s false)) &&
                               submaskVec (d + 1) (snocBit s false) (snocBit zlo zhi)) =
            vecXor d (fun s => mobiusF2 g (popcountVec d s) && submaskVec d s zlo) := by
          unfold vecXor
          apply finXor_congr
          intro idx
          dsimp only
          rw [popcountVec_snoc, submaskVec_snoc]
          simp
        rw [hcongr, mobiusF2_hypercube_inversion d g zlo]
      cases hzhi : zhi with
      | false =>
          rw [hzhi] at hlo
          have hhi :
              vecXor d (fun s => mobiusF2 g (popcountVec (d + 1) (snocBit s true)) &&
                                 submaskVec (d + 1) (snocBit s true) (snocBit zlo false)) =
              false := by
            unfold vecXor
            have hcongr :
                finXor (2 ^ d) (fun idx =>
                  mobiusF2 g (popcountVec (d + 1) (snocBit (decodeVec d idx.val) true)) &&
                  submaskVec (d + 1) (snocBit (decodeVec d idx.val) true) (snocBit zlo false)) =
                finXor (2 ^ d) (fun _ => false) := by
              apply finXor_congr
              intro idx
              rw [submaskVec_snoc]
              simp
            rw [hcongr, finXor_false]
          rw [hlo, hhi, Bool.xor_false]
          simp
      | true =>
          rw [hzhi] at hlo
          have hhi :
              vecXor d (fun s => mobiusF2 g (popcountVec (d + 1) (snocBit s true)) &&
                                 submaskVec (d + 1) (snocBit s true) (snocBit zlo true)) =
              xor (g (popcountVec d zlo)) (g (popcountVec d zlo + 1)) := by
            have hcongr :
                vecXor d (fun s => mobiusF2 g (popcountVec (d + 1) (snocBit s true)) &&
                                   submaskVec (d + 1) (snocBit s true) (snocBit zlo true)) =
                xor (vecXor d (fun s => mobiusF2 g (popcountVec d s) && submaskVec d s zlo))
                    (vecXor d (fun s => mobiusF2 (fun n => g (n + 1)) (popcountVec d s) &&
                                        submaskVec d s zlo)) := by
              unfold vecXor
              rw [← finXor_xor]
              apply finXor_congr
              intro idx
              dsimp only
              rw [popcountVec_snoc, submaskVec_snoc]
              simp only [↓reduceIte, Bool.not_true, Bool.false_or, Bool.and_true, mobiusF2]
              cases mobiusF2 g (popcountVec d (decodeVec d idx.val)) <;>
                cases mobiusF2 (fun n => g (n + 1)) (popcountVec d (decodeVec d idx.val)) <;>
                cases submaskVec d (decodeVec d idx.val) zlo <;> rfl
            rw [hcongr, mobiusF2_hypercube_inversion d g zlo,
                mobiusF2_hypercube_inversion d (fun n => g (n + 1)) zlo]
          rw [hlo, hhi]
          simp only [↓reduceIte]
          cases g (popcountVec d zlo) <;> cases g (popcountVec d zlo + 1) <;> rfl

/-- Exact Combinatorial Count of `d`-bit vectors of Hamming weight `j`: `C(d, j)`. -/
theorem count_vec_weight_eq_binom :
    ∀ d j, vecNatSum d (fun v => if popcountVec d v = j then 1 else 0) = binom d j
  | 0, j => by
      unfold vecNatSum popcountVec
      simp only [Nat.pow_zero, finSum]
      cases j with
      | zero => rfl
      | succ j => rfl
  | d + 1, j => by
      rw [vecNatSum_succ]
      have hlo :
          vecNatSum d (fun v => if popcountVec (d + 1) (snocBit v false) = j then 1 else 0) =
          binom d j := by
        have hcon :
            vecNatSum d (fun v => if popcountVec (d + 1) (snocBit v false) = j then 1 else 0) =
            vecNatSum d (fun v => if popcountVec d v = j then 1 else 0) := by
          unfold vecNatSum; apply finSum_congr; intro idx; dsimp only; rw [popcountVec_snoc]; simp
        rw [hcon, count_vec_weight_eq_binom d j]
      cases j with
      | zero =>
          have hhi :
              vecNatSum d (fun v => if popcountVec (d + 1) (snocBit v true) = 0 then 1 else 0) = 0 := by
            unfold vecNatSum
            have hcon :
                finSum (2 ^ d) (fun idx =>
                  if popcountVec (d + 1) (snocBit (decodeVec d idx.val) true) = 0 then 1 else 0) =
                finSum (2 ^ d) (fun _ => 0) := by
              apply finSum_congr; intro idx; dsimp only; rw [popcountVec_snoc]; simp
            rw [hcon, finSum_zero]
          rw [hlo, hhi]
          simp [binom]
      | succ j =>
          have hhi :
              vecNatSum d (fun v => if popcountVec (d + 1) (snocBit v true) = j + 1 then 1 else 0) =
              binom d j := by
            have hcon :
                vecNatSum d (fun v => if popcountVec (d + 1) (snocBit v true) = j + 1 then 1 else 0) =
                vecNatSum d (fun v => if popcountVec d v = j then 1 else 0) := by
              unfold vecNatSum; apply finSum_congr; intro idx; dsimp only; rw [popcountVec_snoc]; simp
            rw [hcon, count_vec_weight_eq_binom d j]
          rw [hlo, hhi]
          simp only [binom]
          omega

/--
  EXACT COMBINATORIAL INTERSECTION-WEIGHT COUNT:
  The number of pairs `(x, y) ∈ {0,1}^d × {0,1}^d` with `|x ∧ y| = j` equals
    `C(d, j) * 3 ^ (d - j)`!
-/
theorem count_pairs_and_weight_eq :
    ∀ d j,
      vecNatSum d (fun x => vecNatSum d (fun y =>
        if popcountVec d (andVec x y) = j then 1 else 0)) =
      binom d j * 3 ^ (d - j)
  | 0, j => by
      unfold vecNatSum popcountVec
      simp only [Nat.pow_zero, finSum]
      cases j with
      | zero => rfl
      | succ j => simp [binom]
  | d + 1, j => by
      rw [vecNatSum_succ]
      have hsub_and : ∀ (x y : BitVec d) (bx by_ : Bool),
          andVec (snocBit x bx) (snocBit y by_) = snocBit (andVec x y) (bx && by_) := by
        intro x y bx by_
        funext i
        unfold andVec snocBit
        rcases i with ⟨v, hv⟩
        by_cases hvd : v < d
        · rw [dif_pos hvd, dif_pos hvd, dif_pos hvd]
        · rw [dif_neg hvd, dif_neg hvd, dif_neg hvd]
      -- Expand inner vecNatSum on both x-branches:
      have hterm0 : ∀ bx by_, (bx && by_) = false →
          vecNatSum d (fun x => vecNatSum d (fun y =>
            if popcountVec (d + 1) (andVec (snocBit x bx) (snocBit y by_)) = j then 1 else 0)) =
          binom d j * 3 ^ (d - j) := by
        intro bx by_ hfalse
        have hcon :
            vecNatSum d (fun x => vecNatSum d (fun y =>
              if popcountVec (d + 1) (andVec (snocBit x bx) (snocBit y by_)) = j then 1 else 0)) =
            vecNatSum d (fun x => vecNatSum d (fun y =>
              if popcountVec d (andVec x y) = j then 1 else 0)) := by
          unfold vecNatSum
          apply finSum_congr; intro ix
          apply finSum_congr; intro iy
          dsimp only
          rw [hsub_and, popcountVec_snoc, hfalse]
          simp
        rw [hcon, count_pairs_and_weight_eq d j]
      have hsplit_x0 :
          vecNatSum d (fun x => vecNatSum (d + 1) (fun y =>
            if popcountVec (d + 1) (andVec (snocBit x false) y) = j then 1 else 0)) =
          2 * (binom d j * 3 ^ (d - j)) := by
        have hcon :
            vecNatSum d (fun x => vecNatSum (d + 1) (fun y =>
              if popcountVec (d + 1) (andVec (snocBit x false) y) = j then 1 else 0)) =
            vecNatSum d (fun x => vecNatSum d (fun y =>
              if popcountVec (d + 1) (andVec (snocBit x false) (snocBit y false)) = j then 1 else 0)) +
            vecNatSum d (fun x => vecNatSum d (fun y =>
              if popcountVec (d + 1) (andVec (snocBit x false) (snocBit y true)) = j then 1 else 0)) := by
          unfold vecNatSum
          rw [← finSum_add]
          apply finSum_congr; intro ix
          exact vecNatSum_succ d (fun y =>
            if popcountVec (d + 1) (andVec (snocBit (decodeVec d ix.val) false) y) = j then 1 else 0)
        rw [hcon, hterm0 false false rfl, hterm0 false true rfl]
        omega
      have hsplit_x1 :
          vecNatSum d (fun x => vecNatSum (d + 1) (fun y =>
            if popcountVec (d + 1) (andVec (snocBit x true) y) = j then 1 else 0)) =
          binom d j * 3 ^ (d - j) +
          vecNatSum d (fun x => vecNatSum d (fun y =>
            if popcountVec d (andVec x y) + 1 = j then 1 else 0)) := by
        have hcon :
            vecNatSum d (fun x => vecNatSum (d + 1) (fun y =>
              if popcountVec (d + 1) (andVec (snocBit x true) y) = j then 1 else 0)) =
            vecNatSum d (fun x => vecNatSum d (fun y =>
              if popcountVec (d + 1) (andVec (snocBit x true) (snocBit y false)) = j then 1 else 0)) +
            vecNatSum d (fun x => vecNatSum d (fun y =>
              if popcountVec (d + 1) (andVec (snocBit x true) (snocBit y true)) = j then 1 else 0)) := by
          unfold vecNatSum
          rw [← finSum_add]
          apply finSum_congr; intro ix
          exact vecNatSum_succ d (fun y =>
            if popcountVec (d + 1) (andVec (snocBit (decodeVec d ix.val) true) y) = j then 1 else 0)
        rw [hcon, hterm0 true false rfl]
        congr 1
        unfold vecNatSum
        apply finSum_congr; intro ix
        apply finSum_congr; intro iy
        dsimp only
        rw [hsub_and, popcountVec_snoc]
        simp
      rw [hsplit_x0, hsplit_x1]
      cases j with
      | zero =>
          have h0 : vecNatSum d (fun x => vecNatSum d (fun y =>
              if popcountVec d (andVec x y) + 1 = 0 then 1 else 0)) = 0 := by
            unfold vecNatSum
            have hcon :
                finSum (2 ^ d) (fun ix => finSum (2 ^ d) (fun iy =>
                  if popcountVec d (andVec (decodeVec d ix.val) (decodeVec d iy.val)) + 1 = 0 then 1 else 0)) =
                finSum (2 ^ d) (fun _ => 0) := by
              apply finSum_congr; intro ix
              have hinner :
                  finSum (2 ^ d) (fun iy =>
                    if popcountVec d (andVec (decodeVec d ix.val) (decodeVec d iy.val)) + 1 = 0 then 1 else 0) =
                  finSum (2 ^ d) (fun _ => 0) :=
                finSum_congr (fun _ => by simp)
              rw [hinner, finSum_zero]
            rw [hcon, finSum_zero]
          rw [h0]
          simp only [binom, Nat.one_mul, Nat.sub_zero, Nat.pow_succ]
          omega
      | succ j =>
          have hshift :
              vecNatSum d (fun x => vecNatSum d (fun y =>
                if popcountVec d (andVec x y) + 1 = j + 1 then 1 else 0)) =
              binom d j * 3 ^ (d - j) := by
            have hcon :
                vecNatSum d (fun x => vecNatSum d (fun y =>
                  if popcountVec d (andVec x y) + 1 = j + 1 then 1 else 0)) =
                vecNatSum d (fun x => vecNatSum d (fun y =>
                  if popcountVec d (andVec x y) = j then 1 else 0)) := by
              unfold vecNatSum
              apply finSum_congr; intro ix
              apply finSum_congr; intro iy
              simp
            rw [hcon, count_pairs_and_weight_eq d j]
          rw [hshift]
          simp only [binom, Nat.succ_sub_succ]
          by_cases hjd : j + 1 ≤ d
          · have hpow3 : 3 ^ (d - j) = 3 * 3 ^ (d - (j + 1)) := by
              have heq : d - j = (d - (j + 1)) + 1 := by omega
              rw [heq, Nat.pow_succ, Nat.mul_comm]
            rw [Nat.add_mul, hpow3]
            have hassoc : binom d (j + 1) * (3 * 3 ^ (d - (j + 1))) =
                3 * (binom d (j + 1) * 3 ^ (d - (j + 1))) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (binom d (j + 1)) 3, Nat.mul_assoc]
            rw [hassoc]
            omega
          · have hzero : binom d (j + 1) = 0 := binom_eq_zero_of_lt d (j + 1) (by omega)
            rw [hzero]
            simp

/-- The `2^d × 2^d` symmetric inner-product matrix `M_g(x, y) = g(|x ∧ y|)`. -/
def symIpMat (d : Nat) (g : Nat → Bool) : F2Mat (2 ^ d) :=
  fun x y => g (popcountVec d (andVec (decodeVec d x.val) (decodeVec d y.val)))

/-- Weight-`≤ k` Möbius truncation `L_k` and weight-`> k` residual `R_k`. -/
def mobiusLowMat (d k : Nat) (g : Nat → Bool) : F2Mat (2 ^ d) :=
  fun x y =>
    vecXor d (fun s =>
      decide (popcountVec d s ≤ k) &&
      mobiusF2 g (popcountVec d s) &&
      submaskVec d s (decodeVec d x.val) &&
      submaskVec d s (decodeVec d y.val))

def mobiusHighMat (d k : Nat) (g : Nat → Bool) : F2Mat (2 ^ d) :=
  fun x y =>
    vecXor d (fun s =>
      decide (k < popcountVec d s) &&
      mobiusF2 g (popcountVec d s) &&
      submaskVec d s (decodeVec d x.val) &&
      submaskVec d s (decodeVec d y.val))

/-- Exact Reconstruction: `symIpMat d g = mobiusLowMat d k g ⊕ mobiusHighMat d k g`. -/
theorem mobius_truncation_reconstructs (d k : Nat) (g : Nat → Bool)
    (x y : Fin (2 ^ d)) :
    symIpMat d g x y = xor (mobiusLowMat d k g x y) (mobiusHighMat d k g x y) := by
  unfold symIpMat mobiusLowMat mobiusHighMat
  rw [← mobiusF2_hypercube_inversion d g (andVec (decodeVec d x.val) (decodeVec d y.val))]
  unfold vecXor
  rw [← finXor_xor]
  apply finXor_congr
  intro idx
  dsimp only
  rw [← submaskVec_and (decodeVec d idx.val) (decodeVec d x.val) (decodeVec d y.val)]
  by_cases hle : popcountVec d (decodeVec d idx.val) ≤ k
  · have hnot : ¬ (k < popcountVec d (decodeVec d idx.val)) := by omega
    rw [decide_eq_true hle, decide_eq_false hnot]
    simp [Bool.and_assoc]
  · have hgt : k < popcountVec d (decodeVec d idx.val) := Nat.lt_of_not_ge hle
    rw [decide_eq_false hle, decide_eq_true hgt]
    simp [Bool.and_assoc]

/--
  Exact Support-Vanishing Lemma:
  Whenever `|x ∧ y| ≤ k`, EVERY `S ⊆ x ∩ y` has `|S| ≤ k`, so `mobiusHighMat d k g x y = false`!
-/
theorem mobiusHighMat_vanishes_of_and_le (d k : Nat) (g : Nat → Bool)
    (x y : Fin (2 ^ d))
    (hle : popcountVec d (andVec (decodeVec d x.val) (decodeVec d y.val)) ≤ k) :
    mobiusHighMat d k g x y = false := by
  unfold mobiusHighMat vecXor
  have hcongr :
      finXor (2 ^ d) (fun idx =>
        decide (k < popcountVec d (decodeVec d idx.val)) &&
        mobiusF2 g (popcountVec d (decodeVec d idx.val)) &&
        submaskVec d (decodeVec d idx.val) (decodeVec d x.val) &&
        submaskVec d (decodeVec d idx.val) (decodeVec d y.val)) =
      finXor (2 ^ d) (fun _ => false) := by
    apply finXor_congr
    intro idx
    by_cases hgt : k < popcountVec d (decodeVec d idx.val)
    · have hnot_sub : submaskVec d (decodeVec d idx.val)
          (andVec (decodeVec d x.val) (decodeVec d y.val)) = false := by
        cases hsub : submaskVec d (decodeVec d idx.val)
            (andVec (decodeVec d x.val) (decodeVec d y.val)) with
        | false => rfl
        | true =>
            have hpc := popcountVec_le_of_submask d _ _ hsub
            omega
      have hand := submaskVec_and (decodeVec d idx.val) (decodeVec d x.val) (decodeVec d y.val)
      rw [Bool.and_assoc, Bool.and_assoc, hand, hnot_sub]
      simp
    · rw [decide_eq_false hgt]
      simp
  rw [hcongr, finXor_false]

/--
  Exact Total-Sparsity Bound on `mobiusHighMat d k g`:
    `totalNnz (2 ^ d) (mobiusHighMat d k g) ≤ ∑_{j = k + 1}^d C(d, j) * 3 ^ (d - j)`.
-/
theorem mobiusHighMat_totalNnz_le (d k : Nat) (g : Nat → Bool) :
    totalNnz (2 ^ d) (mobiusHighMat d k g) ≤
      sumRange (fun j => if k < j then binom d j * 3 ^ (d - j) else 0) (d + 1) := by
  -- First bound totalNnz by number of pairs (x, y) with |x ∧ y| > k
  have hstep1 :
      totalNnz (2 ^ d) (mobiusHighMat d k g) ≤
      vecNatSum d (fun x => vecNatSum d (fun y =>
        if k < popcountVec d (andVec x y) then 1 else 0)) := by
    unfold totalNnz rowNnz vecNatSum
    apply finSum_le; intro x
    apply finSum_le; intro y
    dsimp only
    by_cases hgt : k < popcountVec d (andVec (decodeVec d x.val) (decodeVec d y.val))
    · rw [if_pos hgt]
      cases mobiusHighMat d k g x y <;> simp
    · rw [if_neg hgt]
      have hfalse := mobiusHighMat_vanishes_of_and_le d k g x y (Nat.le_of_not_gt hgt)
      rw [hfalse]
      simp
  -- Second decompose indicator (k < w) into ∑_{j=0}^d (if k < j ∧ w = j then 1 else 0)
  have hwt_le_d : ∀ v : BitVec d, popcountVec d v ≤ d := by
    intro v
    unfold popcountVec
    have h1 : finSum d (fun i => if v i then 1 else 0) ≤ finSum d (fun _ => 1) :=
      finSum_le (fun i => by cases v i <;> simp)
    rw [finSum_one] at h1
    exact h1
  have hind_decomp : ∀ w, w ≤ d →
      (if k < w then 1 else 0) =
      sumRange (fun j => if k < j then (if w = j then 1 else 0) else 0) (d + 1) := by
    intro w hw
    have hgen : ∀ n,
        sumRange (fun j => if k < j then (if w = j then 1 else 0) else 0) n =
        if k < w ∧ w < n then 1 else 0 := by
      intro n
      induction n with
      | zero => simp [sumRange]
      | succ n ihn =>
          simp only [sumRange, ihn]
          by_cases hwn : w = n
          · subst hwn
            by_cases hkw : k < w
            · rw [if_neg (fun h => Nat.lt_irrefl w h.2), if_pos hkw, if_pos rfl,
                  if_pos ⟨hkw, Nat.lt_succ_self w⟩]
            · rw [if_neg (fun h => hkw h.1), if_neg hkw, if_neg (fun h => hkw h.1)]
          · by_cases hkw : k < w ∧ w < n
            · have h1 : (if k < n then (if w = n then 1 else 0) else 0) = 0 := by
                by_cases hkn : k < n
                · rw [if_pos hkn, if_neg hwn]
                · rw [if_neg hkn]
              rw [h1, if_pos hkw, if_pos ⟨hkw.1, Nat.lt_succ_of_lt hkw.2⟩]
            · have h1 : (if k < n then (if w = n then 1 else 0) else 0) = 0 := by
                by_cases hkn : k < n
                · rw [if_pos hkn, if_neg hwn]
                · rw [if_neg hkn]
              have h2 : ¬ (k < w ∧ w < n + 1) := by omega
              rw [h1, if_neg hkw, if_neg h2]
    rw [hgen (d + 1)]
    by_cases hkw : k < w
    · rw [if_pos hkw, if_pos ⟨hkw, Nat.lt_succ_of_le hw⟩]
    · rw [if_neg hkw, if_neg (fun h => hkw h.1)]
  -- Swap sumRange outside vecNatSum twice!
  have hswap_fin : ∀ m n (f : Fin m → Nat → Nat),
      finSum m (fun i => sumRange (f i) n) = sumRange (fun j => finSum m (fun i => f i j)) n := by
    intro m n f
    induction n with
    | zero =>
        simp only [sumRange, finSum_zero]
    | succ n ihn =>
        simp only [sumRange]
        rw [finSum_add, ihn]
  have hstep2 :
      vecNatSum d (fun x => vecNatSum d (fun y =>
        if k < popcountVec d (andVec x y) then 1 else 0)) =
      sumRange (fun j => if k < j then binom d j * 3 ^ (d - j) else 0) (d + 1) := by
    unfold vecNatSum
    have hcon1 :
        finSum (2 ^ d) (fun ix => finSum (2 ^ d) (fun iy =>
          if k < popcountVec d (andVec (decodeVec d ix.val) (decodeVec d iy.val)) then 1 else 0)) =
        finSum (2 ^ d) (fun ix => finSum (2 ^ d) (fun iy =>
          sumRange (fun j => if k < j then
            (if popcountVec d (andVec (decodeVec d ix.val) (decodeVec d iy.val)) = j then 1 else 0)
            else 0) (d + 1))) := by
      apply finSum_congr; intro ix
      apply finSum_congr; intro iy
      exact hind_decomp _ (hwt_le_d _)
    rw [hcon1]
    have hcon2 :
        finSum (2 ^ d) (fun ix => finSum (2 ^ d) (fun iy =>
          sumRange (fun j => if k < j then
            (if popcountVec d (andVec (decodeVec d ix.val) (decodeVec d iy.val)) = j then 1 else 0)
            else 0) (d + 1))) =
        sumRange (fun j => finSum (2 ^ d) (fun ix => finSum (2 ^ d) (fun iy =>
          if k < j then
            (if popcountVec d (andVec (decodeVec d ix.val) (decodeVec d iy.val)) = j then 1 else 0)
            else 0))) (d + 1) := by
      have hinner :
          finSum (2 ^ d) (fun ix => finSum (2 ^ d) (fun iy =>
            sumRange (fun j => if k < j then
              (if popcountVec d (andVec (decodeVec d ix.val) (decodeVec d iy.val)) = j then 1 else 0)
              else 0) (d + 1))) =
          finSum (2 ^ d) (fun ix => sumRange (fun j => finSum (2 ^ d) (fun iy =>
            if k < j then
              (if popcountVec d (andVec (decodeVec d ix.val) (decodeVec d iy.val)) = j then 1 else 0)
              else 0)) (d + 1)) := by
        apply finSum_congr; intro ix
        exact hswap_fin (2 ^ d) (d + 1) _
      rw [hinner, hswap_fin (2 ^ d) (d + 1)]
    rw [hcon2]
    apply sumRange_congr
    intro j _
    by_cases hkj : k < j
    · rw [if_pos hkj]
      have hcon3 :
          finSum (2 ^ d) (fun ix => finSum (2 ^ d) (fun iy =>
            if k < j then
              (if popcountVec d (andVec (decodeVec d ix.val) (decodeVec d iy.val)) = j then 1 else 0)
            else 0)) =
          vecNatSum d (fun x => vecNatSum d (fun y =>
            if popcountVec d (andVec x y) = j then 1 else 0)) := by
        unfold vecNatSum
        apply finSum_congr; intro ix
        apply finSum_congr; intro iy
        rw [if_pos hkj]
      rw [hcon3, count_pairs_and_weight_eq d j]
    · rw [if_neg hkj]
      have h0 :
          finSum (2 ^ d) (fun ix => finSum (2 ^ d) (fun iy =>
            if k < j then
              (if popcountVec d (andVec (decodeVec d ix.val) (decodeVec d iy.val)) = j then 1 else 0)
            else 0)) = 0 := by
        have hcon3 :
            finSum (2 ^ d) (fun ix => finSum (2 ^ d) (fun iy =>
              if k < j then
                (if popcountVec d (andVec (decodeVec d ix.val) (decodeVec d iy.val)) = j then 1 else 0)
              else 0)) =
            finSum (2 ^ d) (fun _ => 0) := by
          apply finSum_congr; intro ix
          rw [finSum_congr (fun _ => if_neg hkj), finSum_zero]
        rw [hcon3, finSum_zero]
      exact h0
  rw [← hstep2]
  exact hstep1

/--
  Exact Rank Bound on `mobiusLowMat d k g`:
  Listing all indices `idx : Fin (2 ^ d)` with `popcountVec d (decodeVec d idx.val) ≤ k`
  yields a list of length EXACTLY `∑_{j=0}^k C(d, j)`, proving
    `HasF2RankLe (2 ^ d) (mobiusLowMat d k g) (sumRange (fun j => binom d j) (k + 1))`!
-/
def activeLowIndices (d k : Nat) : (n : Nat) → List Nat
  | 0 => []
  | n + 1 =>
      let rest := activeLowIndices d k n
      if popcountVec d (decodeVec d n) ≤ k then n :: rest else rest

theorem activeLowIndices_length (d k : Nat) :
    ∀ n, (activeLowIndices d k n).length =
      sumRange (fun m => if popcountVec d (decodeVec d m) ≤ k then 1 else 0) n
  | 0 => rfl
  | n + 1 => by
      simp only [activeLowIndices, sumRange]
      by_cases h : popcountVec d (decodeVec d n) ≤ k
      · rw [if_pos h, if_pos h, List.length_cons, activeLowIndices_length d k n]
      · rw [if_neg h, if_neg h, Nat.add_zero, activeLowIndices_length d k n]

theorem activeLowIndices_full_length (d k : Nat) :
    (activeLowIndices d k (2 ^ d)).length = sumRange (fun j => binom d j) (k + 1) := by
  rw [activeLowIndices_length]
  -- Rewrite sumRange over 2^d into vecNatSum
  have hEq :
      sumRange (fun m => if popcountVec d (decodeVec d m) ≤ k then 1 else 0) (2 ^ d) =
      vecNatSum d (fun v => if popcountVec d v ≤ k then 1 else 0) :=
    sumRange_eq_finSum (fun m => if popcountVec d (decodeVec d m) ≤ k then 1 else 0) (2 ^ d)
  rw [hEq]
  -- Decompose (popcount ≤ k) into ∑_{j=0}^k (popcount = j)!
  have hind : ∀ w,
      (if w ≤ k then 1 else 0) = sumRange (fun j => if w = j then 1 else 0) (k + 1) := by
    intro w
    have hgen : ∀ n, sumRange (fun j => if w = j then 1 else 0) n = if w < n then 1 else 0 := by
      intro n
      induction n with
      | zero => simp [sumRange]
      | succ n ihn =>
          simp only [sumRange, ihn]
          by_cases hwn : w = n
          · subst hwn
            rw [if_pos rfl, if_neg (Nat.lt_irrefl w), if_pos (Nat.lt_succ_self w)]
          · by_cases hlt : w < n
            · rw [if_neg hwn, if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
            · rw [if_neg hwn, if_neg hlt, if_neg (by omega)]
    rw [hgen (k + 1)]
    by_cases hwk : w ≤ k
    · rw [if_pos hwk, if_pos (Nat.lt_succ_of_le hwk)]
    · rw [if_neg hwk, if_neg (by omega)]
  have hswap : ∀ m n (f : Fin m → Nat → Nat),
      finSum m (fun i => sumRange (f i) n) = sumRange (fun j => finSum m (fun i => f i j)) n := by
    intro m n f
    induction n with
    | zero =>
        simp only [sumRange, finSum_zero]
    | succ n ihn =>
        simp only [sumRange]
        rw [finSum_add, ihn]
  unfold vecNatSum
  have hcon :
      finSum (2 ^ d) (fun idx => if popcountVec d (decodeVec d idx.val) ≤ k then 1 else 0) =
      finSum (2 ^ d) (fun idx =>
        sumRange (fun j => if popcountVec d (decodeVec d idx.val) = j then 1 else 0) (k + 1)) :=
    finSum_congr (fun idx => hind _)
  rw [hcon, hswap (2 ^ d) (k + 1)]
  apply sumRange_congr
  intro j _
  exact count_vec_weight_eq_binom d j

theorem finXor_activeLowIndices (d k : Nat) (term : Nat → Bool) :
    ∀ n,
      finXor (activeLowIndices d k n).length (fun t => term (finGet (activeLowIndices d k n) t)) =
      finXor n (fun idx => decide (popcountVec d (decodeVec d idx.val) ≤ k) && term idx.val)
  | 0 => rfl
  | n + 1 => by
      simp only [activeLowIndices, finXor]
      by_cases h : popcountVec d (decodeVec d n) ≤ k
      · rw [if_pos h, decide_eq_true h, Bool.true_and]
        have hih := finXor_activeLowIndices d k term n
        -- General finXor head peel: finXor (m + 1) f = xor (f 0) (finXor m (f ∘ Fin.succ))
        have hshift : ∀ m (f : Fin (m + 1) → Bool),
            finXor (m + 1) f = xor (f ⟨0, Nat.zero_lt_succ m⟩) (finXor m (fun i => f i.succ)) := by
          intro m
          induction m with
          | zero =>
              intro f; simp [finXor]
          | succ m ihm =>
              intro f
              have hstepL : finXor (m + 2) f =
                  xor (finXor (m + 1) (fun i => f i.castSucc))
                      (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) := rfl
              have hstepR : finXor (m + 1) (fun i => f i.succ) =
                  xor (finXor m (fun i => f i.castSucc.succ))
                      (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) := rfl
              rw [hstepL, hstepR, ihm (fun i => f i.castSucc)]
              have h0 : f (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)).castSucc =
                  f ⟨0, Nat.zero_lt_succ (m + 1)⟩ := rfl
              have htail : (fun i : Fin m => f i.succ.castSucc) =
                  (fun i : Fin m => f i.castSucc.succ) := rfl
              rw [h0, htail]
              cases f ⟨0, Nat.zero_lt_succ (m + 1)⟩ <;>
                cases finXor m (fun i => f i.castSucc.succ) <;>
                cases f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ <;> rfl
        have hcons : ∀ (a : Nat) (L : List Nat),
            finXor (a :: L).length (fun t => term (finGet (a :: L) t)) =
            xor (finXor L.length (fun t => term (finGet L t))) (term a) := by
          intro a L
          have hs := hshift L.length (fun t => term (finGet (a :: L) t))
          have h0 : finGet (a :: L) ⟨0, Nat.zero_lt_succ L.length⟩ = a := rfl
          have htail :
              (fun i : Fin L.length => term (finGet (a :: L) i.succ)) =
              (fun i : Fin L.length => term (finGet L i)) := by
            funext i; rfl
          change finXor (L.length + 1) (fun t => term (finGet (a :: L) t)) = _
          rw [hs, h0, htail]
          cases term a <;> cases finXor L.length (fun i => term (finGet L i)) <;> rfl
        rw [hcons n (activeLowIndices d k n), hih]
        rfl
      · rw [if_neg h, decide_eq_false h, Bool.false_and, Bool.xor_false]
        exact finXor_activeLowIndices d k term n

/-- Exact `𝔽_2`-rank upper bound for `mobiusLowMat d k g`. -/
theorem mobiusLowMat_rank_le (d k : Nat) (g : Nat → Bool) :
    HasF2RankLe (2 ^ d) (mobiusLowMat d k g) (sumRange (fun j => binom d j) (k + 1)) := by
  let L := activeLowIndices d k (2 ^ d)
  have hlen : L.length = sumRange (fun j => binom d j) (k + 1) :=
    activeLowIndices_full_length d k
  let r := sumRange (fun j => binom d j) (k + 1)
  let U : Fin r → Fin (2 ^ d) → Bool := fun t x =>
    let s := decodeVec d (finGet L ⟨t.val, by rw [hlen]; exact t.isLt⟩)
    mobiusF2 g (popcountVec d s) && submaskVec d s (decodeVec d x.val)
  let V : Fin r → Fin (2 ^ d) → Bool := fun t y =>
    let s := decodeVec d (finGet L ⟨t.val, by rw [hlen]; exact t.isLt⟩)
    submaskVec d s (decodeVec d y.val)
  refine ⟨U, V, fun x y => ?_⟩
  unfold mobiusLowMat vecXor f2OuterSum
  have hcast :
      finXor r (fun t => U t x && V t y) =
      finXor L.length (fun t =>
        let s := decodeVec d (finGet L t)
        (mobiusF2 g (popcountVec d s) && submaskVec d s (decodeVec d x.val)) &&
        submaskVec d s (decodeVec d y.val)) :=
    finXor_eq_of_len_eq hlen.symm _ _ (fun i hm hn => rfl)
  rw [hcast, finXor_activeLowIndices d k (fun m =>
      let s := decodeVec d m
      (mobiusF2 g (popcountVec d s) && submaskVec d s (decodeVec d x.val)) &&
      submaskVec d s (decodeVec d y.val)) (2 ^ d)]
  apply finXor_congr
  intro idx
  dsimp only
  cases decide (popcountVec d (decodeVec d idx.val) ≤ k) <;>
    cases mobiusF2 g (popcountVec d (decodeVec d idx.val)) <;>
    cases submaskVec d (decodeVec d idx.val) (decodeVec d x.val) <;>
    cases submaskVec d (decodeVec d idx.val) (decodeVec d y.val) <;> rfl

/--
  MAIN ORIGINAL ROUTE A THEOREM #1 — EXPONENTIAL `𝔽_2` NON-RIGIDITY OF ALL
  SYMMETRIC INNER-PRODUCT MATRICES (`d = 5m`, `N = 32^m`, `N^2 = 1024^m`):
  For EVERY `m` and EVERY Boolean weight predicate `g : Nat → Bool`, the
  `2^(5m) × 2^(5m)` matrix `M_g(x, y) = g(|x ∧ y|)` decomposes constructively
  as `M_g = L ⊕ R` with rank `r` and total nonzeros `nnz` satisfying:
    - `108^m * r ≤ 3125^m`  (exponentially sublinear: `r < 29^m` vs `N = 32^m`, since `3125 < 108 * 32 = 3456`!)
    - `4^m * nnz ≤ 3125^m`  (exponentially subquadratic: `nnz < 782^m` vs `N^2 = 1024^m`, since `3125 < 4 * 1024 = 4096`!)
-/
theorem symmetric_ip_f2_nonrigid_5m (m : Nat) (g : Nat → Bool) :
    ∃ (L R : F2Mat (2 ^ (5 * m))) (r : Nat),
      (∀ x y, symIpMat (5 * m) g x y = xor (L x y) (R x y)) ∧
      HasF2RankLe (2 ^ (5 * m)) L r ∧
      108 ^ m * r ≤ 3125 ^ m ∧
      4 ^ m * totalNnz (2 ^ (5 * m)) R ≤ 3125 ^ m := by
  refine ⟨mobiusLowMat (5 * m) (2 * m) g,
          mobiusHighMat (5 * m) (2 * m) g,
          sumRange (fun j => binom (5 * m) j) (2 * m + 1),
          mobius_truncation_reconstructs (5 * m) (2 * m) g,
          mobiusLowMat_rank_le (5 * m) (2 * m) g,
          lower_tail_5m_2m m,
          Nat.le_trans (Nat.mul_le_mul_left (4 ^ m) (mobiusHighMat_totalNnz_le (5 * m) (2 * m) g))
            (upper_tail_5m_2m m)⟩

/--
  MAIN ORIGINAL ROUTE A THEOREM #2 — SHARP HALF-CUT SPARSITY (`d = 2m`, `N = 4^m`):
  For EVERY `m` and EVERY `g : Nat → Bool`, `M_g = L ⊕ R` with
    `totalNnz(R) ≤ 12^m` (i.e., `N^{log_4 12} = N^{1.7925}` vs `N^2 = 16^m`!)
  and `rank_{𝔽_2}(L) ≤ ∑_{j=0}^m C(2m, j)`.
-/
theorem symmetric_ip_f2_nonrigid_half (m : Nat) (g : Nat → Bool) :
    ∃ (L R : F2Mat (2 ^ (2 * m))),
      (∀ x y, symIpMat (2 * m) g x y = xor (L x y) (R x y)) ∧
      HasF2RankLe (2 ^ (2 * m)) L (sumRange (fun j => binom (2 * m) j) (m + 1)) ∧
      totalNnz (2 ^ (2 * m)) R ≤ 12 ^ m := by
  refine ⟨mobiusLowMat (2 * m) m g,
          mobiusHighMat (2 * m) m g,
          mobius_truncation_reconstructs (2 * m) m g,
          mobiusLowMat_rank_le (2 * m) m g,
          Nat.le_trans (mobiusHighMat_totalNnz_le (2 * m) m g) (upper_tail_2m_m m)⟩

/-- Explicit specialization to Route A's `[⟨x, y⟩ ≡ 0 (mod 3)]` inner-product matrix! -/
def mod3Zero (n : Nat) : Bool := decide (n % 3 = 0)

theorem mod3_inner_product_f2_nonrigid_5m (m : Nat) :
    ∃ (L R : F2Mat (2 ^ (5 * m))) (r : Nat),
      (∀ x y, symIpMat (5 * m) mod3Zero x y = xor (L x y) (R x y)) ∧
      HasF2RankLe (2 ^ (5 * m)) L r ∧
      108 ^ m * r ≤ 3125 ^ m ∧
      4 ^ m * totalNnz (2 ^ (5 * m)) R ≤ 3125 ^ m ∧
      3125 < 108 * 32 ∧ 3125 < 4 * 1024 := by
  rcases symmetric_ip_f2_nonrigid_5m m mod3Zero with ⟨L, R, r, hrec, hrank, hr, hnnz⟩
  exact ⟨L, R, r, hrec, hrank, hr, hnnz, by decide, by decide⟩

end MobiusCutoffNonRigidity

end RouteAValiantMobiusRigidity
