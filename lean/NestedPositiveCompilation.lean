import Std

namespace NestedPositiveCompilation

/-- The three rows have positions (p,y,x), (x,y,z), and (x,y,z), with p fixed true. -/
def block (flips : List Nat) (x y z : Bool) : Bool :=
  let lit := fun (i : Nat) (v : Bool) => if flips.contains i then !v else v
  (lit 0 false || lit 1 y || lit 2 (!x)) &&
  (lit 3 x || lit 4 y || lit 5 z) &&
  (lit 6 x || lit 7 y || lit 8 (!z))

def orSteps : Bool → Bool → List Nat
  | true, true   => [5,8,7]
  | true, false  => [7]
  | false, true  => [2,3,5,6,8,7]
  | false, false => [2,3,6,7]

def checkSteps (positive : Bool) : List Nat :=
  if positive then [2,8,7] else [3,6,8,7]

def everyPrefix (inside : List Nat → Bool) (done : List Nat) : List Nat → Bool
  | [] => inside done
  | k :: rest => inside done && everyPrefix inside (k :: done) rest

def hasOutput (x z : Bool) (flips : List Nat) : Bool :=
  block flips x false z || block flips x true z

def signed (positive value : Bool) := positive == value

theorem or_admits_at_every_prefix (a b x z : Bool) :
    everyPrefix (hasOutput x z) [] (orSteps a b) = true := by
  cases a <;> cases b <;> cases x <;> cases z <;> decide

theorem check_admits_at_every_prefix (c x z : Bool) (h : signed c x || z) :
    everyPrefix (hasOutput x z) [] (checkSteps c) = true := by
  cases c <;> cases x <;> cases z <;> first | decide | contradiction

theorem or_endpoint (a b x y z : Bool) :
    block (orSteps a b) x y z = (y == (signed a x || signed b z)) := by
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> decide

theorem check_endpoint (c x y z : Bool) :
    block (checkSteps c) x y z = ((signed c x || z) && (signed c x || y)) := by
  cases c <;> cases x <;> cases y <;> cases z <;> decide

/-- One existential resolution allows different copied parts on its two sides. -/
theorem resolve_spread (left right : Bool) :
    (((left || false) && (true || right)) || ((left || true) && (false || right))) =
      (left || right) := by
  cases left <;> cases right <;> rfl

end NestedPositiveCompilation
