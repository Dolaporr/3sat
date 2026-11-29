import OneMoreWordWithoutAnExtraTick

namespace FourPayloadsOnOneDelayedSelector
open OneMoreWordWithoutAnExtraTick

def byte (i : Fin 4) : Nat :=
  match i.val with | 0 => 0 | 1 => 127 | 2 => 128 | _ => 255

def side (k : Fin 6) (c : Fin 256) (rev outcome : Bool) (i : Fin 4) : Bool :=
  let b := byte i
  let result := if rev then native (14+k.val) c.val b else native (14+k.val) b c.val
  (result == 1) == outcome

/-- If a single last branch ends in a correct free terminal on this side,
    at most one of the four tested bytes gets that early verdict. -/
theorem monochromeCutHasOne : ∀ (k : Fin 6) (c : Fin 256) (rev outcome label : Bool),
    (∀ i, side k c rev outcome i = true → verdict (byte i) = label) →
    ∀ i j, side k c rev outcome i = true → side k c rev outcome j = true → i = j := by
  native_decide

theorem twoAntipodalPairs :
    (byte 0 ^^^ 128 = byte 2) ∧ (byte 1 ^^^ 128 = byte 3) ∧
    verdict (byte 0) ≠ verdict (byte 2) ∧ verdict (byte 1) ≠ verdict (byte 3) := by decide

theorem untouchedPair (early : Fin 4 → Bool)
    (one : ∀ i j, early i = true → early j = true → i=j) :
    (early 0 = false ∧ early 2 = false) ∨ (early 1 = false ∧ early 3 = false) := by
  by_cases h : early 0 = true ∨ early 2 = true
  · right
    have outside (j : Fin 4) (h0 : (0 : Fin 4) ≠ j) (h2 : (2 : Fin 4) ≠ j) : early j = false := by
      apply Bool.not_eq_true _ |>.mp
      intro hj
      rcases h with e|e
      · exact h0 (one 0 j e hj)
      · exact h2 (one 2 j e hj)
    exact ⟨outside 1 (by decide) (by decide),outside 3 (by decide) (by decide)⟩
  · left
    exact ⟨(Bool.not_eq_true _).mp (fun e => h (Or.inl e)),
           (Bool.not_eq_true _).mp (fun e => h (Or.inr e))⟩

end FourPayloadsOnOneDelayedSelector
