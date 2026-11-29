import Std

namespace PackedAndChartProjection

structure Lane where
  x : Bool
  y : Bool
  z : Bool
  deriving DecidableEq

def add3 (a b c : Lane) : Lane :=
  ⟨a.x ^^ b.x ^^ c.x, a.y ^^ b.y ^^ c.y, a.z ^^ b.z ^^ c.z⟩

def honest (a : Lane) : Prop := a.z = (a.x && a.y)

/-- A relation containing only AND triples and closed under affine ternary
    sums cannot contain three distinct points. -/
theorem laneProjection {S : Lane → Prop}
    (closed : ∀ a b c, S a → S b → S c → S (add3 a b c))
    (sound : ∀ a, S a → honest a) {a b c : Lane}
    (ha : S a) (hb : S b) (hc : S c) : a = b ∨ a = c ∨ b = c := by
  have ha' := sound a ha
  have hb' := sound b hb
  have hc' := sound c hc
  have habc := sound _ (closed a b c ha hb hc)
  simp only [honest, add3, Lane.mk.injEq] at ha' hb' hc' habc
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,bitY,bz⟩
  rcases c with ⟨cx,cy,cz⟩
  simp only [Lane.mk.injEq] at *
  bv_decide

def sign (b : Bool) : Int := if b then -1 else 1

def phase (a b c x y : Bool) : Int :=
  sign ((a && x) ^^ (b && y) ^^ (c && x && y))

def walsh (a b c : Bool) : Int :=
  phase a b c false false + phase a b c false true +
  phase a b c true false + phase a b c true true

theorem oneLaneMagnitude (a b c : Bool) :
    (walsh a b c).natAbs = (if c then 2 else if a || b then 0 else 4) := by
  cases a <;> cases b <;> cases c <;> decide

end PackedAndChartProjection
