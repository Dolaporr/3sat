import Std

namespace ManyBitCycleCover

/-- Shifted Fibonacci number, f n = F_(n+1). -/
def f : Nat → Nat
  | 0 | 1 => 1
  | n+2 => f (n+1) + f n

theorem positive : ∀ n : Nat, 0 < f n
  | 0 => by decide
  | 1 => by decide
  | n+2 => by have h := positive (n+1); change 0 < f (n+1) + f n; omega

/-- Counts valid paths from a to b with the indicated number of internal bits,
by choosing the first internal bit. -/
def pathCount : Nat → Bool → Bool → Nat
  | 0, a, b => (a || b).toNat
  | n+1, a, b => (if a then pathCount n false b else 0) + pathCount n true b

theorem endpoint_counts (n : Nat) :
    pathCount (n+1) false false = f n ∧ pathCount (n+1) false true = f (n+1) ∧
    pathCount (n+1) true false = f (n+1) ∧ pathCount (n+1) true true = f (n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨ff, ft, tf, tt⟩ := ih
    have rec (a b : Bool) : pathCount (n+2) a b =
        (if a then pathCount (n+1) false b else 0) + pathCount (n+1) true b := rfl
    simp only [rec, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.true_eq, ff, ft, tf, tt]
    change _ ∧ _ ∧ f n + f (n+1) = f (n+1) + f n ∧
      f (n+1) + f (n+2) = f (n+2) + f (n+1)
    exact ⟨trivial, trivial, Nat.add_comm _ _, Nat.add_comm _ _⟩

theorem grows (n : Nat) : f n ≤ f (n+1) := by
  cases n with
  | zero => decide
  | succ n => change f (n+1) ≤ f (n+1) + f n; omega

theorem doubles_at_most (n : Nat) : f (n+1) ≤ 2 * f n := by
  cases n with
  | zero => decide
  | succ n => have h := grows n; change f (n+1) + f n ≤ 2 * f (n+1); omega

theorem growth_bounds (n k : Nat) : f n ≤ f (n+k) ∧ f (n+k) ≤ 2^k * f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · exact Nat.le_trans ih.1 (grows (n+k))
    · calc
        f (n+k+1) ≤ 2 * f (n+k) := doubles_at_most _
        _ ≤ 2 * (2^k * f n) := Nat.mul_le_mul_left _ ih.2
        _ = 2^(k+1) * f n := by rw [Nat.pow_succ, Nat.mul_right_comm (2^k) 2, Nat.mul_comm 2]

/-- All fixed-endpoint strata share the same capacity and have one of three
neighboring Fibonacci counts. The largest count also has the greatest deficit. -/
theorem smaller_deficit (n k : Nat) :
    (2^k+1) * f (n+1) + f (n+2+k) ≤ (2^k+1) * f (n+2) + f (n+1+k) := by
  have h := (growth_bounds n k).2
  rw [show n+2+k = (n+k)+2 by omega, show n+1+k = (n+k)+1 by omega]
  change (2^k+1)*f (n+1) + (f (n+k+1)+f (n+k)) ≤
    (2^k+1)*(f (n+1)+f n) + f (n+k+1)
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
  omega

theorem four_steps (n : Nat) : f (n+4) ≤ 8 * f n := by
  have h := doubles_at_most n
  change ((f (n+1) + f n + f (n+1)) + (f (n+1) + f n)) ≤ 8 * f n
  omega

/-- At b=4k+2, even the largest endpoint stratum has density at most 2^-k. -/
theorem explicit_window (k : Nat) : 2^k * f (4*k+1) ≤ 2^(4*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := Nat.mul_le_mul_left (2^k) (four_steps (4*k+1))
    rw [show 4*(k+1)+1=4*k+1+4 by omega, show 4*(k+1)=4*k+4 by omega,
      Nat.pow_succ 2 k, Nat.pow_add]
    rw [Nat.mul_comm (2^k) 2, Nat.mul_assoc, Nat.mul_comm _ (2^4)]
    change 2*(2^k*f (4*k+1+4)) ≤ 16*(2^(4*k))
    rw [Nat.mul_left_comm (2^k) 8] at h
    have bound := Nat.mul_le_mul_left 16 ih
    omega

/-- Numerical capacities for both verdicts on a fixed pair of endpoints. -/
theorem capacities {D m a A : Nat} (hD : 1 ≤ D) (ha : a ≤ m)
    (grow : a ≤ A) (upper : A ≤ D*a) (density : D*a ≤ m) :
    a ≤ A ∧ A ≤ (D+1)*a ∧ m-a ≤ D*m-A ∧ D*m-A ≤ (D+1)*(m-a) := by
  have hm := Nat.mul_le_mul_right (m-a) hD
  rw [Nat.one_mul, Nat.mul_sub] at hm
  have hma := Nat.mul_le_mul_left D ha
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.mul_sub]
  omega

/-- The exact test for the bad stratum, before using the sufficient density bound. -/
theorem bad_capacity_iff {D m a A : Nat} (small : a ≤ m) (large : A ≤ D*m) :
    D*m-A ≤ (D+1)*(m-a) ↔ (D+1)*a ≤ m+A := by
  have h := Nat.mul_le_mul_left D small
  simp only [Nat.add_mul, Nat.one_mul, Nat.mul_sub]
  omega

/-- The Lucas count at cycle length n+3. -/
def cycleCount (n : Nat) := f (n+1) + f (n+3)

theorem cycle_step (n : Nat) : cycleCount (n+1) < 2 * cycleCount n := by
  have h := doubles_at_most (n+1)
  change f (n+2) ≤ 2*f (n+1) at h
  have p := positive (n+1)
  have strict : f (n+2) < f (n+3) := by change f (n+2) < f (n+2) + f (n+1); omega
  change f (n+2) + (f (n+3) + f (n+2)) < 2 * (f (n+1) + f (n+3))
  omega

theorem cycle_mult (n k : Nat) : cycleCount (n+k+1) < 2^(k+1) * cycleCount n := by
  induction k with
  | zero => simpa using cycle_step n
  | succ k ih =>
    have h := cycle_step (n+k+1)
    have bound := Nat.mul_le_mul_left 2 (Nat.le_of_lt ih)
    rw [Nat.pow_succ 2 (k+1), Nat.mul_comm (2^(k+1)) 2, Nat.mul_assoc]
    change cycleCount (n+k+1+1) < 2*(2^(k+1)*cycleCount n)
    exact Nat.lt_of_lt_of_le h bound

theorem too_many_bad_targets {D m s t : Nat} (small : s ≤ m) (strict : t < D*s) :
    D*(m-s) < D*m-t := by
  have h := Nat.mul_le_mul_left D small
  rw [Nat.mul_sub]
  omega

/-- A final truncated chunk uses the last full source-length interval,
making *every* chart injective, including the chart for the remainder. -/
def offset (s t j : Nat) := min (j*s) (t-s)

def emit {s t r : Nat} (hst : s ≤ t) (j : Fin r) (i : Fin s) : Fin t :=
  ⟨offset s t j + i, by
    have h := Nat.min_le_right (j.val*s) (t-s)
    change min _ _ + i.val < t
    omega⟩

theorem chart_injective {s t r : Nat} (hst : s ≤ t) (j : Fin r) {i i' : Fin s}
    (h : emit hst j i = emit hst j i') : i = i' := by
  apply Fin.ext
  have h' := congrArg Fin.val h
  change offset s t j.val + i.val = offset s t j.val + i'.val at h'
  omega

theorem charts_cover {s t r : Nat} (hs : 0 < s) (hst : s ≤ t) (capacity : t ≤ r*s)
    (y : Fin t) : ∃ (j : Fin r) (i : Fin s), emit hst j i = y := by
  let j : Fin r := ⟨y.val/s, (Nat.div_lt_iff_lt_mul hs).mpr (Nat.lt_of_lt_of_le y.isLt capacity)⟩
  have low : j.val*s ≤ y.val := Nat.div_mul_le_self _ _
  have high : y.val < j.val*s + s := by
    have eq := Nat.mod_add_div y.val s
    have small := Nat.mod_lt y.val hs
    change y.val < y.val / s * s + s
    rw [Nat.mul_comm s] at eq
    omega
  have a := Nat.min_le_left (j.val*s) (t-s)
  have b : y.val < offset s t j.val + s := by
    unfold offset
    rw [Nat.min_def]
    split <;> omega
  refine ⟨j, ⟨y.val - offset s t j.val, by omega⟩, ?_⟩
  apply Fin.ext
  change offset s t j.val + (y.val - offset s t j.val) = y.val
  change offset s t j.val ≤ j.val*s at a
  omega

end ManyBitCycleCover
