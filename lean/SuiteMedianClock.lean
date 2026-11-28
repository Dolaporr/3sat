import Std

namespace SuiteMedianClock

/-- Each word has h failed weighted-median pivots; afterwards u files remain.
The edge inequality follows because each failed comparison pair halves
the current candidate weight while retaining the successful child's weight. -/
inductive Path : Nat → Nat → Nat → Prop where
  | done : Path 1 0 0
  | word {z u h words misses : Nat} :
      2^h * u ≤ z → Path u words misses → Path z (words+1) (h+misses)

theorem telescope {s words misses : Nat} (h : Path s words misses) : 2^misses ≤ s := by
  induction h with
  | done => decide
  | @word z u h words misses edge tail ih =>
      rw [Nat.pow_add]
      exact Nat.le_trans (Nat.mul_le_mul_left _ ih) edge

/-- If k additional unsuccessful pivots retain a class of weight u, one
more failure, from weight z to weight at most floor(z/2), retains the invariant. -/
theorem halfStep (k u child z : Nat) (h : 2^k*u ≤ child) (half : 2*child ≤ z) :
    2^(k+1)*u ≤ z := by
  rw [Nat.pow_succ]
  have he : 2^k * 2 * u = 2*(2^k*u) := by ac_rfl
  rw [he]
  omega

/-- Version in native step counts, with 2 operations per word plus 2 per missed pivot. -/
theorem clock {s words misses actual : Nat} (path : Path s words misses)
    (ops : actual = 2*words+2*misses) : ∃ k, 2^k ≤ s ∧ actual = 2*words+2*k :=
  ⟨misses, telescope path, ops⟩

end SuiteMedianClock
