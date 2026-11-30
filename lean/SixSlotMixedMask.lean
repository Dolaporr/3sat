import SixSlotResidues

namespace SixSlotMixedMask
open SixSlotResidues
abbrev State := R × Nat
inductive Op | plus | minus | reverse

def bound : Op → Nat | .plus => 5 | .minus => 4 | .reverse => 7

def allowed (u v c p x : R) : Prop :=
  x = 0 ∨ (x = u ∧ (p = 0 ∨ p = u ∨ p = v)) ∨ (x = v ∧ p = c)
instance (u v c p x : R) : Decidable (allowed u v c p x) := by
  unfold allowed; infer_instance

def advance (o : Op) (z : State) (x : R) : State :=
  let q := match o with
    | .plus => z.1+x | .minus => z.1-x | .reverse => x-z.1
  (q, z.2 ||| (1 <<< q.val))

def count (mask : Nat) := ((List.range 8).filter (fun i => mask.testBit i)).length
def start : State := (0,1)

inductive Path (o : Op) (u v c : R) : State → Prop
  | init : Path o u v c start
  | step {z x} : Path o u v c z → allowed u v c z.1 x → Path o u v c (advance o z x)

-- Generate a candidate invariant, then independently check its closure. A
-- too-small search budget can only make the certification fail.
def explore (o : Op) (u v c : R) : Nat → List State → List State → List State
  | 0, _, seen => seen
  | _+1, [], seen => seen
  | fuel+1, z::todo, seen =>
    let fresh := ((List.finRange 8).filterMap fun x =>
      if allowed u v c z.1 x then some (advance o z x) else none).eraseDups.filter
        (fun s => !seen.contains s)
    explore o u v c fuel (fresh ++ todo) (fresh ++ seen)

def certificate (o : Op) (u v c : R) := explore o u v c 2048 [start] [start]

def test (o : Op) (u v c : R) (states : List State) : Bool :=
  decide (start ∈ states) && states.all (fun z =>
    decide (count z.2 ≤ bound o ∧ ∀ x : R, allowed u v c z.1 x → advance o z x ∈ states))

theorem checked (o : Op) (u v c : R) : test o u v c (certificate o u v c) = true := by
  cases o <;> revert u v c <;> native_decide

theorem allPaths {o u v c z} (h : Path o u v c z) : count z.2 ≤ bound o := by
  have both := (Bool.and_eq_true ..).mp (checked o u v c)
  have valid := List.all_eq_true.mp both.2
  have member : z ∈ certificate o u v c := by
    induction h with
    | init => exact of_decide_eq_true both.1
    | step _ hx ih => exact (of_decide_eq_true (valid _ ih)).2 _ hx
  exact (of_decide_eq_true (valid _ member)).1

#print axioms checked
#print axioms allPaths
end SixSlotMixedMask
