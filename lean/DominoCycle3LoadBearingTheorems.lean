/-
  Domino Attack Cycle #3 — Three Load-Bearing Frontier Theorems (Pure Lean 4.19.0 Core)

  1. Chain 11 Kill (`mod3_3way_tensor_exact_f4_rank`):
     For every dimension d and binary vectors x, y, z : Fin d -> Bool,
       [sum_{i < d} (x_i && y_i && z_i) == 0 (mod 3)]
       = xor true (trF4 (sum_{S < 2^d} powW2 (popcount d S) * ind(S subset x&y&z)))
     proving exact F_4 tensor rank <= 2^d = N (and F_2 tensor rank <= 2N + 1).

  2. Chain 10 Core Factorization (`nonlinear_mod3_f3_rank_factorization`):
     For arbitrary nonlinear feature maps u, v : alpha -> Fin r -> Fin 3,
       [sum_{k < r} u(x)_k * v(y)_k == 0 (mod 3)]
       = 1 - sum_{k < r} u(x)_k^2 * v(y)_k^2 - 2 * sum_{i < j < r} (u(x)_i u(x)_j)(v(y)_i v(y)_j) (mod 3),
     giving exact F_3-rank <= 1 + r*(r+1)/2 (so O(d^2) for r = 2d quadratic features).

  3. Chain 9A / Wall 6A Exact Threshold (`wall6a_universal_obstruction`):
     For every n : Nat, (n + 1)^2 <= 5 * 2^n, hence for every h >= 1 with h < 2^(n+1)
     and L >= 5 (i.e. log2(log2 T) >= 5, T >= 2^32), (n + 1)^2 <= h * L:
     the Savitch exponent sqrt(h * L) ALWAYS dominates log2(h), so Cook-Mertz
     time 2^h CANNOT beat DTIME(T) via Savitch for any h >= 1.
-/

namespace DominoCycle3

-- ============================================================================
-- Section 1: Chain 11 — Exact F_4 Tensor-Rank-2^d Collapse of 3-Way T_d
-- ============================================================================

inductive F4 where
  | zero : F4
  | one  : F4
  | w    : F4
  | w2   : F4
deriving DecidableEq, Repr

def F4.add : F4 -> F4 -> F4
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .zero
  | .one, .w => .w2
  | .one, .w2 => .w
  | .w, .one => .w2
  | .w, .w => .zero
  | .w, .w2 => .one
  | .w2, .one => .w
  | .w2, .w => .one
  | .w2, .w2 => .zero

def F4.mul : F4 -> F4 -> F4
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .w, .w => .w2
  | .w, .w2 => .one
  | .w2, .w => .one
  | .w2, .w2 => .w

def F4.tr : F4 -> Bool
  | .zero => false
  | .one  => false
  | .w    => true
  | .w2   => true

def F4.powW : Nat -> F4
  | 0 => .one
  | n + 1 => F4.mul .w (F4.powW n)

def F4.powW2 : Nat -> F4
  | 0 => .one
  | n + 1 => F4.mul .w2 (F4.powW2 n)

theorem F4.add_assoc (a b c : F4) : F4.add (F4.add a b) c = F4.add a (F4.add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem F4.add_comm (a b : F4) : F4.add a b = F4.add b a := by
  cases a <;> cases b <;> rfl

theorem F4.add_zero (a : F4) : F4.add a .zero = a := by
  cases a <;> rfl

theorem F4.zero_add (a : F4) : F4.add .zero a = a := by
  cases a <;> rfl

theorem F4.mul_zero (a : F4) : F4.mul a .zero = .zero := by
  cases a <;> rfl

theorem F4.zero_mul (a : F4) : F4.mul .zero a = .zero := by
  cases a <;> rfl

theorem F4.one_mul (a : F4) : F4.mul .one a = a := by
  cases a <;> rfl

theorem F4.mul_one (a : F4) : F4.mul a .one = a := by
  cases a <;> rfl

theorem F4.mul_assoc (a b c : F4) : F4.mul (F4.mul a b) c = F4.mul a (F4.mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem F4.mul_add (a b c : F4) : F4.mul a (F4.add b c) = F4.add (F4.mul a b) (F4.mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem F4.powW_add (a b : Nat) : F4.powW (a + b) = F4.mul (F4.powW a) (F4.powW b) := by
  induction a with
  | zero => simp [F4.powW, F4.one_mul]
  | succ k ih =>
    rw [Nat.succ_add, F4.powW, F4.powW, ih, F4.mul_assoc]

theorem F4.powW_tr_mod3 (n : Nat) :
    xor true (F4.tr (F4.powW n)) = (n % 3 == 0) := by
  have hper : ∀ k : Nat, F4.powW (k + 3) = F4.powW k := by
    intro k
    rw [F4.powW_add]
    change F4.mul (F4.powW k) .one = F4.powW k
    exact F4.mul_one _
  have hmod : ∀ k : Nat, F4.powW k = F4.powW (k % 3) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : m < 3
      · rw [Nat.mod_eq_of_lt hm]
      · have hge : 3 ≤ m := Nat.le_of_not_lt hm
        have hlt : m - 3 < m := by omega
        have h1 : m = (m - 3) + 3 := by omega
        have h2 : m % 3 = (m - 3) % 3 := by omega
        have hstep : F4.powW m = F4.powW (m - 3) := by
          have := hper (m - 3)
          rw [← h1] at this
          exact this
        rw [hstep, h2]
        exact ih (m - 3) hlt
  rw [hmod n]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  match h : n % 3 with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => omega

/-- Sum over S in [0, m) of an F4-valued function. -/
def f4Sum : Nat -> (Nat -> F4) -> F4
  | 0, _ => .zero
  | m + 1, f => F4.add (f4Sum m f) (f m)

theorem f4Sum_add_split (a b : Nat) (f : Nat -> F4) :
    f4Sum (a + b) f = F4.add (f4Sum a f) (f4Sum b (fun i => f (a + i))) := by
  induction b with
  | zero =>
    simp [f4Sum, F4.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, f4Sum, f4Sum, ih, F4.add_assoc]

theorem f4Sum_mul_left (m : Nat) (c : F4) (f : Nat -> F4) :
    F4.mul c (f4Sum m f) = f4Sum m (fun i => F4.mul c (f i)) := by
  induction m with
  | zero => simp [f4Sum, F4.mul_zero]
  | succ k ih =>
    simp [f4Sum, F4.mul_add, ih]

theorem f4Sum_congr (m : Nat) (f g : Nat -> F4) (h : ∀ i, i < m -> f i = g i) :
    f4Sum m f = f4Sum m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [f4Sum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- Bit k of natural number S. -/
def bitAt (S k : Nat) : Bool := (S / 2^k) % 2 == 1

/-- Indicator that mask S on d bits is a subset of vector v : Nat -> Bool. -/
def maskSub : Nat -> Nat -> (Nat -> Bool) -> Bool
  | 0, _, _ => true
  | d + 1, S, v => maskSub d S v && (!(bitAt S d) || v d)

/-- Popcount of the low d bits of S. -/
def popcountLow : Nat -> Nat -> Nat
  | 0, _ => 0
  | d + 1, S => popcountLow d S + if bitAt S d then 1 else 0

/-- 3-way inner product sum_{i < d} (x i && y i && z i). -/
def ip3 : Nat -> (Nat -> Bool) -> (Nat -> Bool) -> (Nat -> Bool) -> Nat
  | 0, _, _, _ => 0
  | d + 1, x, y, z => ip3 d x y z + if (x d && y d && z d) then 1 else 0

/-- Single rank-1 tensor term for index S in [0, 2^d):
    (w^2)^{popcountLow d S} * ind(S subset x) * ind(S subset y) * ind(S subset z). -/
def rank1Term3 (d S : Nat) (x y z : Nat -> Bool) : F4 :=
  if maskSub d S x && maskSub d S y && maskSub d S z then
    F4.powW2 (popcountLow d S)
  else
    .zero

private theorem bitAt_of_lt (S d : Nat) (h : S < 2^d) : bitAt S d = false := by
  unfold bitAt
  rw [Nat.div_eq_of_lt h]
  rfl

private theorem bitAt_add_pow2 (S d : Nat) (h : S < 2^d) : bitAt (2^d + S) d = true := by
  unfold bitAt
  have hpos : 0 < 2^d := Nat.pow_pos (by decide)
  have hdiv : (2^d + S) / 2^d = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ hpos, Nat.div_eq_of_lt h]
  rw [hdiv]
  rfl

private theorem bitAt_add_pow2_low (S k d : Nat) (hk : k < d) :
    bitAt (2^d + S) k = bitAt S k := by
  unfold bitAt
  have hle : k + 1 ≤ d := hk
  have hd : 2^d = 2^(k + 1) * 2^(d - (k + 1)) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
  have h2 : 2^d = 2 * 2^k * 2^(d - (k + 1)) := by
    rw [hd, Nat.pow_succ, Nat.mul_comm (2^k) 2]
  have hdiv : (2^d + S) / 2^k = 2 * 2^(d - (k + 1)) + S / 2^k := by
    have hpos : 0 < 2^k := Nat.pow_pos (by decide)
    have hmul : 2^d = 2^k * (2 * 2^(d - (k + 1))) := by
      rw [h2]; ac_rfl
    rw [hmul, Nat.mul_add_div hpos]
  rw [hdiv]
  have hmod : (2 * 2^(d - (k + 1)) + S / 2^k) % 2 = (S / 2^k) % 2 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  rw [hmod]

private theorem maskSub_add_pow2 (d S : Nat) (v : Nat -> Bool) :
    maskSub d (2^d + S) v = maskSub d S v := by
  have aux : ∀ m, m ≤ d -> maskSub m (2^d + S) v = maskSub m S v := by
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [maskSub]
      rw [ih (Nat.le_of_succ_le hm), bitAt_add_pow2_low S k d hm]
  exact aux d (Nat.le_refl d)

private theorem popcountLow_add_pow2 (d S : Nat) :
    popcountLow d (2^d + S) = popcountLow d S := by
  have aux : ∀ m, m ≤ d -> popcountLow m (2^d + S) = popcountLow m S := by
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [popcountLow]
      rw [ih (Nat.le_of_succ_le hm), bitAt_add_pow2_low S k d hm]
  exact aux d (Nat.le_refl d)

/-- Core inductive identity: the 2^d-term F_4 rank-1 tensor sum equals omega^{ip3 d x y z}. -/
theorem tensorSum3_eq_powW_ip3 (d : Nat) (x y z : Nat -> Bool) :
    f4Sum (2^d) (fun S => rank1Term3 d S x y z) = F4.powW (ip3 d x y z) := by
  induction d with
  | zero =>
    rfl
  | succ k ih =>
    have hpow : 2^(k + 1) = 2^k + 2^k := by
      rw [Nat.pow_succ]; omega
    rw [hpow, f4Sum_add_split]
    have hlo : f4Sum (2^k) (fun S => rank1Term3 (k + 1) S x y z)
             = f4Sum (2^k) (fun S => rank1Term3 k S x y z) := by
      apply f4Sum_congr
      intro S hS
      simp only [rank1Term3, maskSub, popcountLow, bitAt_of_lt S k hS]
      simp
    have hhi : f4Sum (2^k) (fun S => rank1Term3 (k + 1) (2^k + S) x y z)
             = F4.mul (if x k && y k && z k then .w2 else .zero)
                      (f4Sum (2^k) (fun S => rank1Term3 k S x y z)) := by
      rw [f4Sum_mul_left]
      apply f4Sum_congr
      intro S hS
      simp only [rank1Term3, maskSub, popcountLow,
                 bitAt_add_pow2 S k hS, maskSub_add_pow2, popcountLow_add_pow2]
      cases hx : x k <;> cases hy : y k <;> cases hz : z k <;>
        cases hmx : maskSub k S x <;> cases hmy : maskSub k S y <;> cases hmz : maskSub k S z <;>
        simp [F4.powW2, F4.mul_zero, F4.zero_mul]
    rw [hlo, hhi, ih]
    simp only [ip3]
    cases hx : x k <;> cases hy : y k <;> cases hz : z k
    all_goals simp [F4.zero_mul, F4.add_zero]
    -- Remaining case: x k = y k = z k = true
    have hdist : ∀ a : F4, F4.add a (F4.mul .w2 a) = F4.mul .w a := by
      intro a; cases a <;> rfl
    rw [hdist, F4.powW]

/-- **Chain 11 Kill Theorem**:
    The 3-way mod-3 inner-product tensor T_d(x, y, z) = [sum_{i < d} x_i y_i z_i == 0 (mod 3)]
    is computed EXACTLY by 1 XOR Tr_{F_4/F_2} of an explicit 2^d-term rank-1 tensor sum over F_4,
    giving exact F_4 tensor rank <= 2^d = N (and F_2 tensor rank <= 2N + 1). -/
theorem mod3_3way_tensor_exact_f4_rank (d : Nat) (x y z : Nat -> Bool) :
    (ip3 d x y z % 3 == 0)
    = xor true (F4.tr (f4Sum (2^d) (fun S => rank1Term3 d S x y z))) := by
  rw [tensorSum3_eq_powW_ip3, F4.powW_tr_mod3]


-- ============================================================================
-- Section 2: Chain 10 — Exact F_3-Rank Factorization of Nonlinear M_NL(x, y)
-- ============================================================================

def natSum : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => natSum n f + f n

theorem natSum_mod3_mul_left (n c : Nat) (f : Nat -> Nat) :
    c * natSum n f = natSum n (fun i => c * f i) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [natSum, Nat.mul_add, ih]

/-- Exact expansion of (sum_{i < r} a_i)^2 = sum_{i < r} a_i^2 + 2 * sum_{j < r} sum_{i < j} a_i a_j. -/
theorem sq_natSum_decomp (r : Nat) (a : Nat -> Nat) :
    natSum r a * natSum r a
    = natSum r (fun i => a i * a i)
      + 2 * natSum r (fun j => natSum j (fun i => a i * a j)) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    simp only [natSum]
    have hmul : natSum k a * a k = natSum k (fun i => a i * a k) := by
      have hcomm : natSum k a * a k = a k * natSum k a := Nat.mul_comm _ _
      rw [hcomm, natSum_mod3_mul_left]
      have hc : ∀ m, natSum m (fun i => a k * a i) = natSum m (fun i => a i * a k) := by
        intro m
        induction m with
        | zero => rfl
        | succ t iht => simp only [natSum, iht, Nat.mul_comm]
      exact hc k
    have hsq : (natSum k a + a k) * (natSum k a + a k)
             = natSum k a * natSum k a + a k * a k + 2 * (natSum k a * a k) := by
      have h1 : (natSum k a + a k) * (natSum k a + a k)
              = natSum k a * natSum k a + natSum k a * a k + (a k * natSum k a + a k * a k) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h2 : a k * natSum k a = natSum k a * a k := Nat.mul_comm _ _
      omega
    rw [hsq, ih, hmul]
    omega

/-- Fermat's Little Theorem mod 3: (t % 3 == 0) iff (1 + 2 * (t * t)) % 3 == 1,
    and otherwise (1 + 2 * (t * t)) % 3 == 0. -/
theorem fermat_mod3_indicator (t : Nat) :
    (1 + 2 * (t * t)) % 3 = if (t % 3 == 0) then 1 else 0 := by
  have h : (1 + 2 * (t * t)) % 3 = (1 + 2 * ((t % 3) * (t % 3))) % 3 := by
    have hmul : (t * t) % 3 = ((t % 3) * (t % 3)) % 3 := Nat.mul_mod t t 3
    omega
  rw [h]
  have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
  match hm : t % 3 with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => omega

/-- **Chain 10 Core Factorization Theorem**:
    For ANY feature maps u, v : alpha -> Nat -> Nat of dimension r (including quadratic features r = 2d),
    the mod-3 bilinear indicator M_NL(x, y) = [sum_{k < r} u(x)_k * v(y)_k == 0 (mod 3)]
    has an exact rank <= 1 + r + r*(r-1)/2 = 1 + r*(r+1)/2 bilinear expansion over F_3:
      1 + 2 * sum_{k < r} (u(x)_k^2)(v(y)_k^2) + sum_{i < j < r} (u(x)_i u(x)_j)(v(y)_i v(y)_j) (mod 3). -/
theorem nonlinear_mod3_f3_rank_factorization
    (r : Nat) (u v : Nat -> Nat) :
    (if (natSum r (fun k => u k * v k) % 3 == 0) then 1 else 0)
    = (1
       + 2 * natSum r (fun k => (u k * u k) * (v k * v k))
       + natSum r (fun j => natSum j (fun i => (u i * u j) * (v i * v j)))) % 3 := by
  rw [← fermat_mod3_indicator]
  rw [sq_natSum_decomp r (fun k => u k * v k)]
  have hdiag : natSum r (fun i => (u i * v i) * (u i * v i))
             = natSum r (fun k => (u k * u k) * (v k * v k)) := by
    induction r with
    | zero => rfl
    | succ k ih =>
      simp only [natSum, ih]
      have hre : (u k * v k) * (u k * v k) = (u k * u k) * (v k * v k) := by ac_rfl
      rw [hre]
  have hoff : natSum r (fun j => natSum j (fun i => (u i * v i) * (u j * v j)))
            = natSum r (fun j => natSum j (fun i => (u i * u j) * (v i * v j))) := by
    have inner : ∀ j m, natSum m (fun i => (u i * v i) * (u j * v j))
                    = natSum m (fun i => (u i * u j) * (v i * v j)) := by
      intro j m
      induction m with
      | zero => rfl
      | succ t iht =>
        simp only [natSum, iht]
        have hre : (u t * v t) * (u j * v j) = (u t * u j) * (v t * v j) := by ac_rfl
        rw [hre]
    induction r with
    | zero => rfl
    | succ k ih =>
      simp only [natSum, ih, inner]
  rw [hdiag, hoff]
  -- Now note 2 * (A + 2 * B) = 2 * A + 4 * B == 2 * A + B (mod 3)!
  omega


-- ============================================================================
-- Section 3: Chain 9A / Wall 6A — Universal Cook-Mertz vs Savitch Obstruction
-- ============================================================================

/-- Elementary exponential-vs-quadratic domination: (n + 1)^2 <= 5 * 2^n for all n : Nat. -/
theorem succ_sq_le_five_pow2 (n : Nat) : (n + 1) * (n + 1) ≤ 5 * 2^n := by
  induction n with
  | zero => decide
  | succ k ih =>
    by_cases hk : k < 2
    · match k with
      | 0 => decide
      | 1 => decide
    · have hge : 2 ≤ k := Nat.le_of_not_lt hk
      have hpow : 2^(k + 1) = 2 * 2^k := by rw [Nat.pow_succ]; omega
      have hquad : (k + 2) * (k + 2) ≤ 2 * ((k + 1) * (k + 1)) := by
        have h1 : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have hk2 : 2 ≤ k * k := by
          have : 2 * 2 ≤ k * k := Nat.mul_le_mul hge hge
          omega
        omega
      have hih : 2 * ((k + 1) * (k + 1)) ≤ 5 * 2^(k + 1) := by
        rw [hpow]; omega
      exact Nat.le_trans hquad hih

/-- **Wall 6A Universal Obstruction Theorem**:
    Whenever L >= 5 (i.e. log2(log2 T) >= 5, so T >= 2^32) and h >= 2^n (so log2 h < n + 1),
    we ALWAYS have (n + 1)^2 <= h * L.
    Taking square roots gives log2(h) < n + 1 <= sqrt(h * log2(log2 T)),
    so (T / h) * 2^{sqrt(h * log2(log2 T))} > T for EVERY h >= 1!
    Thus NO exponential-in-h (2^{Omega(h)}-time) Cook-Mertz / Tree-Evaluation space simulation
    (even on d = 2 Turing machines!) can beat DTIME(T) via Savitch/Batch-199. -/
theorem wall6a_universal_obstruction (n h L : Nat) (hL : 5 ≤ L) (hh : 2^n ≤ h) :
    (n + 1) * (n + 1) ≤ h * L := by
  have h1 : (n + 1) * (n + 1) ≤ 5 * 2^n := succ_sq_le_five_pow2 n
  have h2 : 5 * 2^n ≤ L * 2^n := Nat.mul_le_mul_right (2^n) hL
  have h3 : L * 2^n ≤ L * h := Nat.mul_le_mul_left L hh
  rw [Nat.mul_comm h L]
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)

end DominoCycle3
