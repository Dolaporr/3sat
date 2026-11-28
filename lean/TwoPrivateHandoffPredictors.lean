import Std

namespace TwoPrivateHandoffPredictors

/-- Public histories are stored newest-bit first. A local bit policy can
    close over the player's entire private input and its private state. -/
abbrev Policy := List Bool → Bool

structure Party where
  send : Policy
  predict : Policy

def localBit (alice turn : Bool) (party : Party) (past : List Bool) (err : Bool) : Bool :=
  if alice = turn then party.send past else party.predict past ^^ err

def trueBit (turn : Bool) (a b : Party) (past : List Bool) : Bool :=
  if turn then a.send past else b.send past

def predictedBit (turn : Bool) (a b : Party) (past : List Bool) : Bool :=
  if turn then b.predict past else a.predict past

/-- Agreement of the two local reconstructions fixes both the sent bit
    and the corresponding mistake flag. -/
private theorem one_step (turn : Bool) (a b : Party) (past : List Bool)
    (err bit : Bool) :
    (localBit true turn a past err = bit ∧ localBit false turn b past err = bit) ↔
    (trueBit turn a b past = bit ∧
      err = (bit ^^ predictedBit turn a b past)) := by
  cases turn <;> cases err <;> cases bit <;>
    cases ha : a.send past <;> cases hb : b.send past <;>
    cases hpa : a.predict past <;> cases hpb : b.predict past <;>
    simp [localBit, trueBit, predictedBit, ha, hb, hpa, hpb]

/-- Either party can test this solely from its private policy, the common
    schedule, the proposed error pattern, and the candidate transcript. -/
def localOK (who : Policy) (alice : Bool) (p : Party) (past : List Bool) :
    List Bool → List Bool → Prop
  | [], [] => True
  | err :: es, bit :: bs =>
    localBit alice (who past) p past err = bit ∧ localOK who alice p (bit :: past) es bs
  | _, _ => False

def trueOK (who : Policy) (a b : Party) (past : List Bool) :
    List Bool → List Bool → Prop
  | [], [] => True
  | err :: es, bit :: bs =>
    trueBit (who past) a b past = bit ∧ err = (bit ^^ predictedBit (who past) a b past) ∧
      trueOK who a b (bit :: past) es bs
  | _, _ => False

theorem joint_replay_iff (who : Policy) (a b : Party) (past es bs : List Bool) :
    (localOK who true a past es bs ∧ localOK who false b past es bs) ↔
      trueOK who a b past es bs := by
  induction es generalizing past bs with
  | nil => cases bs <;> simp [localOK, trueOK]
  | cons err es ih =>
    cases bs with
    | nil => simp [localOK, trueOK]
    | cons bit bs =>
      simp only [localOK, trueOK]
      have front := one_step (who past) a b past err bit
      have tail := ih (bit :: past) bs
      constructor
      · rintro ⟨⟨hl, hls⟩, ⟨hr, hrs⟩⟩
        have both := front.mp ⟨hl, hr⟩
        exact ⟨both.1, both.2, tail.mp ⟨hls, hrs⟩⟩
      · rintro ⟨actual, correction, rest⟩
        have both := front.mpr ⟨actual, correction⟩
        have suffix := tail.mpr rest
        exact ⟨⟨both.1, suffix.1⟩, ⟨both.2, suffix.2⟩⟩

/-- For fixed error positions, two different transcripts cannot use the
    same row input in the local replay. The same statement holds for columns. -/
theorem one_transcript_per_private_input (who : Policy) (alice : Bool) (p : Party)
    (past es left right : List Bool)
    (h : localOK who alice p past es left) (h' : localOK who alice p past es right) :
    left = right := by
  induction es generalizing past left right with
  | nil => cases left <;> cases right <;> simp_all [localOK]
  | cons err es ih =>
    cases left with
    | nil => simp [localOK] at h
    | cons x xs =>
      cases right with
      | nil => simp [localOK] at h'
      | cons y ys =>
        obtain ⟨hx, hxs⟩ := h
        obtain ⟨hy, hys⟩ := h'
        have eq : x = y := hx.symm.trans hy
        rw [← eq] at hys ⊢
        rw [ih (x :: past) xs ys hxs hys]

end TwoPrivateHandoffPredictors
