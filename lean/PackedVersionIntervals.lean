import Std

namespace PackedVersionIntervals

/-- Write starts are numbered from the synthetic initial write at time zero
through the final sentinel. A real read is strictly inside one interval. -/
def Ordered (start : Nat → Nat) (changes : Nat) : Prop :=
  ∀ i j, i < j → j ≤ changes + 1 → start i < start j

def Brackets (start : Nat → Nat) (v p : Nat) : Prop :=
  start v < p ∧ p < start (v+1)

theorem version_is_latest {start : Nat → Nat} {changes v p : Nat}
    (h : Ordered start changes) (hv : v ≤ changes) (here : Brackets start v p)
    (i : Nat) (hi : i ≤ changes) : start i < p ↔ i ≤ v := by
  obtain ⟨lo, upper⟩ := here
  constructor
  · intro hp
    by_cases small : i ≤ v
    · exact small
    · have hl : v+1 ≤ i := by omega
      rcases Nat.eq_or_lt_of_le hl with same | further
      · rw [same] at upper
        omega
      · have earlier := h (v+1) i further (by omega)
        omega
  · intro hsmall
    rcases Nat.eq_or_lt_of_le hsmall with same | earlier
    · simpa [same] using lo
    · have before := h i v earlier (by omega)
      omega

theorem unique_version {start : Nat → Nat} {changes a b p : Nat}
    (h : Ordered start changes) (ha : a ≤ changes) (hb : b ≤ changes)
    (left : Brackets start a p) (right : Brackets start b p) : a = b := by
  have h₁ := (version_is_latest h ha left b hb).mp right.1
  have h₂ := (version_is_latest h hb right a ha).mp left.1
  omega

/-- First and last marked positions per chunk pattern suffice at each offset. -/
theorem between_chunk_extrema {first base last offset lo hi : Nat}
    (minOK : lo < first + offset) (maxOK : last + offset < hi)
    (left : first ≤ base) (right : base ≤ last) :
    lo < base + offset ∧ base + offset < hi := by omega

end PackedVersionIntervals
