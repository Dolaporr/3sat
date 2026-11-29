import Std

namespace HiddenAddressParityBlocks

def checksum : List Nat → Nat
  | [] => 0
  | p :: rest => p ^^^ checksum rest

theorem perm_checksum {a b : List Nat} (h : a.Perm b) : checksum a = checksum b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [checksum, ih]
  | swap x y tail =>
      simp only [checksum]
      rw [← Nat.xor_assoc, Nat.xor_comm y x, Nat.xor_assoc]
  | trans _ _ ih jh => exact ih.trans jh

theorem decode_unknown (stream pins : List Nat) (old : Nat)
    (h : stream.Perm (old :: pins)) :
    checksum stream ^^^ checksum pins = old := by
  rw [perm_checksum h, checksum, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

-- Order the pointer sites by their first queries. Before the last pointer
-- reply, changing the hidden data label leaves the pointer transcript intact.
theorem unseen_label (pins : List Nat) (a b r : Nat) (hr : r ≤ pins.length) :
    (pins ++ [a]).take r = (pins ++ [b]).take r := by
  induction pins generalizing r with
  | nil => have hz : r = 0 := by simpa using hr
           simp [hz]
  | cons p pins ih =>
    cases r with
    | zero => simp
    | succ n =>
      have hn : n ≤ pins.length := by simpa using hr
      simp [List.take_succ_cons, ih n hn]

-- Two data vectors give identical replies at every previously inspected
-- data location, while supplying opposite values at the hidden label.
theorem unseen_bit (seen : List Nat) (d : Nat) (h : d ∉ seen) :
    (∀ a ∈ seen, decide (a = d) = false) ∧ decide (d = d) = true := by
  constructor
  · intro a ha
    apply decide_eq_false
    intro eq
    exact h (eq ▸ ha)
  · simp

theorem per_block_queries (k pointers payloads : Nat)
    (resolved : k + 2 ≤ payloads ∨ (k + 1 ≤ pointers ∧ 1 ≤ payloads)) :
    k + 2 ≤ pointers + payloads := by omega

theorem native_clock (B T mandatory : Nat) (loads : 130 * B ≤ mandatory)
    (input_uses : 64 * B ≤ 2 * (T - mandatory)) (within : mandatory ≤ T) :
    162 * B ≤ T := by omega

theorem clock_gap (B lifted pinned : Nat) (lift : 162 * B ≤ lifted)
    (base : pinned ≤ 139 * B) : 23 * B + pinned ≤ lifted := by omega

end HiddenAddressParityBlocks
