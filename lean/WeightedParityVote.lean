import Std

namespace WeightedParityVote

/-- A vote is recorded in true coordinates: true means that it is correct. -/
def corrupt : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a ^^ b) :: corrupt as bs
  | as, _ => as

/-- Changing the sign of one observation can destroy at most one correct vote. -/
theorem correct_count (clean flips : List Bool) :
    clean.count true ≤ (corrupt clean flips).count true + flips.count true := by
  induction clean generalizing flips with
  | nil => simp
  | cons a rest ih =>
    cases flips with
    | nil => simp [corrupt]
    | cons b bs =>
      have bound := ih bs
      cases a <;> cases b <;> simp [corrupt, List.count_cons] at * <;> omega

theorem corrupt_length (clean flips : List Bool) :
    (corrupt clean flips).length = clean.length := by
  induction clean generalizing flips with
  | nil => cases flips <;> rfl
  | cons a rest ih =>
    cases flips <;> simp [corrupt, ih]

/-- A lost or tied majority pays at least half of its original margin. -/
theorem lost_margin (clean flips : List Bool) (margin : Nat)
    (start : clean.length + margin ≤ 2 * clean.count true)
    (finish : 2 * (corrupt clean flips).count true ≤ (corrupt clean flips).length) :
    margin ≤ 2 * flips.count true := by
  have lower := correct_count clean flips
  rw [corrupt_length] at finish
  omega

/-- Charges go to distinct destination buckets when the directed edges are
    assigned to their first endpoint. Sum the inequality over the buckets. -/
theorem sum_charges (buckets : List (Nat × Nat))
    (pointwise : ∀ b ∈ buckets, b.1 ≤ 2 * b.2) :
    (buckets.map Prod.fst).sum ≤ 2 * (buckets.map Prod.snd).sum := by
  induction buckets with
  | nil => simp
  | cons b bs ih =>
    have head := pointwise b (by simp)
    have tail := ih (fun a ha => pointwise a (by simp [ha]))
    simp only [List.map_cons, List.sum_cons]
    omega

end WeightedParityVote
