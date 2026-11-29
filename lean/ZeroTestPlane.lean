import Std

/-! Restrict a word zero-test to a two-dimensional address plane through zero.
Choose an ordered basis of independent address directions. The points 0,1,2,3
denote the binary coordinates 00,01,10,11 with 0 at the zero address.
Any affine candidate output on this plane is specified by its offset and two
increments. An affine witness literal restricts to a function of the same form.
-/
namespace ZeroTestPlane

abbrev Point := Fin 4

private instance (P : Point → Prop) [DecidablePred P] : Decidable (∃ p, P p) :=
  if none : ∀ p, ¬P p then
    isFalse fun ⟨p, hp⟩ => none p hp
  else
    isTrue (Classical.byContradiction fun missing => none fun p hp => missing ⟨p, hp⟩)

def affine (offset u v : Bool) (p : Point) : Bool :=
  (offset ^^ (u && p.val.testBit 0)) ^^ (v && p.val.testBit 1)

def agrees (offset u v : Bool) (p : Point) : Bool :=
  affine offset u v p == decide (p = 0)

def occupancy (offset u v : Bool) : Nat :=
  (List.finRange 4).countP (agrees offset u v)

/-- For either starting translate there is a singleton slice and a three-point
slice, with opposite output offsets. -/
theorem complementary_planes : ∀ t u v : Bool,
    (occupancy t u v = 1 ∧ occupancy (!t) u v = 3) ∨
    (occupancy t u v = 3 ∧ occupancy (!t) u v = 1) := by decide

/-- At a valid point of a singleton slice, fixing any affine witness literal
at its current truth value still leaves a distinct, invalid address point.
A constant literal covers the case where no condition is imposed. -/
theorem singleton_escapes_one_literal :
    ∀ (t u v : Bool) (p : Point), occupancy t u v = 1 →
      agrees t u v p = true → ∀ c a b : Bool, ∃ q : Point,
      q ≠ p ∧ affine c a b q = affine c a b p ∧ agrees t u v q = false := by decide

/-- The adversarial offset and the valid anchor are chosen before the witness
literal. Thus even a literal selected after seeing the lift cannot isolate the
valid point inside both kernel directions. -/
theorem forced_escape : ∀ u v : Bool, ∃ t : Bool, ∃ p : Point,
    occupancy t u v = 1 ∧ agrees t u v p = true ∧ ∀ c a b : Bool, ∃ q : Point,
      q ≠ p ∧ affine c a b q = affine c a b p ∧ agrees t u v q = false := by decide

end ZeroTestPlane
