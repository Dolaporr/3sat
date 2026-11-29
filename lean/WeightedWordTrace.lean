import Std

namespace WeightedWordTrace

/-- At a terminal trace the two summary bits have four possible pairs.
    This is the unnormalized three-character argument with one pair absent. -/
theorem omitted_pair_mass (a b c d K : Int)
    (hab : -(K) ≤ a + b - c - d ∧ a + b - c - d ≤ K)
    (hac : -(K) ≤ a - b + c - d ∧ a - b + c - d ≤ K)
    (had : -(K) ≤ a - b - c + d ∧ a - b - c + d ≤ K)
    (absent : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) : a + b + c + d ≤ 3*K := by
  rcases absent with h | h | h | h <;> omega

/-- At an adaptive branch, `a` and `b` upper-bound the costs of its
    outcome indicators by nonnegative integers. -/
inductive Tree where
  | leaf
  | split (a b : Nat) (left right : Tree)

/-- Sum the products of edge weights over leaves whose product of sibling
    sums fits the budget. The empty product is one. -/
def affordable : Tree → Nat → Nat
  | .leaf, budget => if budget = 0 then 0 else 1
  | .split a b left right, budget =>
      let subBudget := budget / (a + b)
      a * affordable left subBudget + b * affordable right subBudget

theorem affordable_le (t : Tree) (budget : Nat) : affordable t budget ≤ budget := by
  induction t generalizing budget with
  | leaf => simp [affordable]; split <;> omega
  | split a b left right ihLeft ihRight =>
    simp only [affordable]
    calc
      _ ≤ a * (budget / (a+b)) + b * (budget / (a+b)) :=
        Nat.add_le_add (Nat.mul_le_mul_left a (ihLeft _)) (Nat.mul_le_mul_left b (ihRight _))
      _ = (budget / (a+b)) * (a+b) := by rw [← Nat.add_mul, Nat.mul_comm (a+b)]
      _ ≤ budget := Nat.div_mul_le_self budget (a+b)

end WeightedWordTrace
