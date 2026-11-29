import Std.Tactic

namespace ParityReencodingCharge

structure Row where
  leftParity : Bool
  rightParity : Bool
  leftRequired : Bool
  rightRequired : Bool

def disagreement (r : Row) := r.leftParity ^^ r.rightParity
def leftError (r : Row) := r.leftParity ^^ r.leftRequired
def rightError (r : Row) := r.rightParity ^^ r.rightRequired
def rewrite (r : Row) := r.leftRequired ^^ r.rightRequired

theorem rowIdentity (r : Row) :
    disagreement r = (leftError r ^^ rewrite r ^^ rightError r) := by
  rcases r with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def weight (f : Row → Bool) : List Row → Nat
  | [] => 0
  | x :: xs => (f x).toNat + weight f xs

theorem charge (xs : List Row) :
    weight disagreement xs ≤ weight leftError xs + weight rewrite xs + weight rightError xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have step : (disagreement x).toNat ≤
        (leftError x).toNat + (rewrite x).toNat + (rightError x).toNat := by
      rw [rowIdentity]
      cases leftError x <;> cases rewrite x <;> cases rightError x <;> decide
    simp only [weight]
    omega

end ParityReencodingCharge
