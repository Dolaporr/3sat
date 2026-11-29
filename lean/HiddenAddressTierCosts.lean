import Std

namespace HiddenAddressTierCosts

def arityProduct : List Nat → Nat
  | [] => 1
  | m :: rest => m * arityProduct rest

def fullCost : List Nat → Nat
  | [] => 1
  | m :: rest => m + m * fullCost rest

def pinnedCost : List Nat → Nat
  | [] => 1
  | m :: rest => m + pinnedCost rest

theorem pinned_endpoint (ms : List Nat) :
    pinnedCost ms = ms.sum + 1 := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [pinnedCost, ih, Nat.add_assoc]

theorem full_lower (ms : List Nat) : (arityProduct ms) ≤ fullCost ms := by
  induction ms with
  | nil => simp [fullCost, arityProduct]
  | cons m ms ih =>
    simp only [arityProduct, fullCost]
    exact Nat.le_trans (Nat.mul_le_mul_left m ih) (Nat.le_add_left ..)

theorem full_upper (ms : List Nat) (arity : ∀ m ∈ ms, 2 ≤ m) :
    fullCost ms + 2 ≤ 3 * (arityProduct ms) := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    have hm : 2 ≤ m := arity m (by simp)
    have h := ih (fun v hv => arity v (by simp [hv]))
    simp only [fullCost, arityProduct]
    calc
      m + m * fullCost ms + 2 ≤ m * (fullCost ms + 2) := by
        rw [Nat.mul_add, Nat.mul_two]
        omega
      _ ≤ m * (3 * (arityProduct ms)) := Nat.mul_le_mul_left _ h
      _ = 3 * (m * (arityProduct ms)) := by ac_rfl

-- k=32s leaves seven extra native instructions per residual even after
-- allowing seven decode comparisons and two old sign steps per residual.
theorem many_residual_gap (s m full pinned : Nat)
    (charge : 2 * m + 16 * s ≤ full) (program : pinned ≤ 2 * m + 7 * s + 2 * s) :
    7 * s + pinned ≤ full := by omega

-- A processor seeing only a saved common summary and m-r common replies
-- cannot distinguish the two different next verdicts.
theorem unresolved_pair {α β : Type} (observed : α → β) (answer : α → Bool)
    (x y : α) (common : observed x = observed y) (opposite : answer x ≠ answer y) :
    ¬ ∃ decoder : β → Bool, ∀ a, decoder (observed a) = answer a := by
  rintro ⟨decoder, correct⟩
  apply opposite
  rw [← correct x, ← correct y, common]

end HiddenAddressTierCosts
