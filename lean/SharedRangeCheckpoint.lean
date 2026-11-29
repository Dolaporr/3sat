import Std

namespace SharedRangeCheckpoint

/-- Adding an earlier unit-weight point changes every queried old prefix by one. -/
theorem changedOldPrefix (v : Nat) : v + 1 ≠ v := by omega

/-- A family of masks can be evaluated after the same numerical register has been read. -/
theorem masksFactorThrough {α β γ : Type} (decode : α → β) (test : β → γ → Bool)
    (x y : α) (heq : decode x = decode y) (mask : γ) :
    test (decode x) mask = test (decode y) mask := by rw [heq]

def changed : Nat → Nat
  | 0 => 0
  | n+1 => changed n + n

theorem twiceChanged (n : Nat) : 2 * changed (n+1) = n * (n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 2 * (changed (n+1) + (n+1)) = (n+1)*(n+1+1)
    have expand : (n+1)*(n+1+1) = n*(n+1)+(n+1)+(n+1) := by
      calc
        (n+1)*(n+1+1) = (n+1)*(n+1)+(n+1) := Nat.mul_succ _ _
        _ = n*(n+1)+(n+1)+(n+1) := by rw [Nat.succ_mul n (n+1)]
    rw [Nat.mul_add, ih, expand]
    omega

end SharedRangeCheckpoint
