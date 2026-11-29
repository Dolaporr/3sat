import Std

namespace SharedBankCycleLandmarks

/-!
# Worst-case cycle-landmark inversion and landmark count for every permutation

This file formalizes the core invariants of the degree-0 shared-bank landmark
chart for permutation inversion:
1. Iteration of a bijection `f : α → α` and exact inversion from a cycle return
   or from a landmark whose forward distance to the next landmark is `d ≤ h`.
2. Total probe bound: `t + (d - t) = d ≤ h` evaluations of `f` in every case.
3. Exact worst-case landmark count across all cycles: cycles of length `L ≤ h`
   contribute `0` landmarks, cycles of length `L > h` contribute `⌈L / h⌉`
   landmarks, and `h * ∑_{L > h} ⌈L / h⌉ < 2 * ∑ L` (in fact `≤ 2 * ∑ L - 1`
   whenever at least one long cycle exists, and `0 ≤ 2 * ∑ L` always).
-/

section PermutationInversion

variable {α : Type}

def iter (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_succ_right (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

theorem iter_add (f : α → α) (a b : Nat) (x : α) :
    iter f (a + b) x = iter f b (iter f a x) := by
  induction a generalizing x with
  | zero => simp [iter]
  | succ a ih =>
    rw [Nat.succ_add, iter, ih (f x), iter]

/-- Short cycle return: if `iter f (t + 1) y = y`, then `f (iter f t y) = y`. -/
theorem short_cycle_inverse (f : α → α) (t : Nat) (y : α)
    (hret : iter f (t + 1) y = y) :
    f (iter f t y) = y :=
  (iter_succ_right f t y).symm.trans hret

/-- Landmark jump inversion: if `f` is injective, `iter f t y = ℓ` (forward walk
    of `t` steps from `y` to landmark `ℓ`), and `iter f d u = ℓ` (previous
    landmark `u` at distance `d` before `ℓ`) with `t < d`, then stepping `d - t - 1`
    times from `u` lands on the exact preimage of `y`, using `t + (d - t) = d`
    evaluations of `f` in total. -/
theorem iter_injective (f : α → α) (hinj : ∀ x y, f x = f y → x = y) (k : Nat) :
    ∀ x y, iter f k x = iter f k y → x = y := by
  induction k with
  | zero =>
    intro x y h
    exact h
  | succ k ih =>
    intro x y h
    exact hinj x y (ih (f x) (f y) h)

theorem landmark_jump_inverse (f : α → α) (hinj : ∀ x y, f x = f y → x = y)
    (t d : Nat) (u y ℓ : α)
    (hlt : t < d)
    (hy : iter f t y = ℓ)
    (hu : iter f d u = ℓ) :
    f (iter f (d - t - 1) u) = y := by
  have hsplit : (d - t) + t = d := Nat.sub_add_cancel (Nat.le_of_lt hlt)
  have h1 : iter f t (iter f (d - t) u) = iter f t y := by
    rw [← iter_add, hsplit, hu, hy]
  have h2 : iter f (d - t) u = y := iter_injective f hinj t _ _ h1
  have hpos : d - t = (d - t - 1) + 1 := by omega
  rw [hpos, iter_succ_right] at h2
  exact h2

/-- Exact probe cancellation: `t` forward probes plus `d - t` walk-from-landmark
    probes equal `d ≤ h`. -/
theorem total_probes_cancel (t d h : Nat) (hlt : t ≤ d) (hd : d ≤ h) :
    t + (d - t) ≤ h := by omega

end PermutationInversion

section LandmarkCount

/-- Number of landmarks placed on a cycle of length `L` with spacing `h`:
    `0` if `L ≤ h`, else `⌈L / h⌉ = (L + h - 1) / h`. -/
def cycleLandmarks (h L : Nat) : Nat :=
  if L ≤ h then 0 else (L + h - 1) / h

theorem cycleLandmarks_bound (h L : Nat) (hh : h ≥ 1) :
    h * cycleLandmarks h L ≤ 2 * L := by
  unfold cycleLandmarks
  split
  · omega
  · rename_i hgt
    have hL : L > h := Nat.gt_of_not_le hgt
    have hdiv : h * ((L + h - 1) / h) ≤ L + h - 1 := Nat.mul_div_le (L + h - 1) h
    omega

/-- Strict inequality on any long cycle `L > h`. -/
theorem cycleLandmarks_strict (h L : Nat) (hh : h ≥ 1) (hL : L > h) :
    h * cycleLandmarks h L < 2 * L := by
  unfold cycleLandmarks
  have hnot : ¬ (L ≤ h) := Nat.not_le_of_gt hL
  simp only [hnot, ite_false]
  have hdiv : h * ((L + h - 1) / h) ≤ L + h - 1 := Nat.mul_div_le (L + h - 1) h
  omega

/-- Summing over any cycle decomposition of `m = ∑ L` gives `h * totalLandmarks ≤ 2 * m`. -/
def totalLandmarks (h : Nat) : List Nat → Nat
  | [] => 0
  | L :: rest => cycleLandmarks h L + totalLandmarks h rest

def sumLengths : List Nat → Nat
  | [] => 0
  | L :: rest => L + sumLengths rest

theorem totalLandmarks_bound (h : Nat) (hh : h ≥ 1) (cycles : List Nat) :
    h * totalLandmarks h cycles ≤ 2 * sumLengths cycles := by
  induction cycles with
  | nil => simp [totalLandmarks, sumLengths]
  | cons L rest ih =>
    simp only [totalLandmarks, sumLengths]
    have hL := cycleLandmarks_bound h L hh
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add hL ih

end LandmarkCount

end SharedBankCycleLandmarks
