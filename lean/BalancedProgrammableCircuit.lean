import Std

namespace BalancedProgrammableCircuit

def pair (c e t : Bool) : Bool := (c || e || t) && (c || e || !t)

def parked (e t h : Bool) : Bool := e || t || !h

def prepared (c e t h : Bool) : Bool :=
  (c || e || h) && (c || e || !t) && parked e t h

theorem pin_value (c e t : Bool) : pair c e t = (c || e) := by
  cases c <;> cases e <;> cases t <;> rfl

theorem prepared_value (c e t h : Bool) :
    prepared c e t h = ((c || e) && parked e t h) := by
  cases c <;> cases e <;> cases t <;> cases h <;> rfl

theorem recode (c e t h u : Bool) :
    prepared c e t h = (pair c e u && parked e t h) := by
  rw [prepared_value, pin_value]

theorem propagate (p a b s t : Bool) :
    (pair p a s && (p || !a || b)) = (pair p a s && pair p b t) := by
  simp only [pin_value]
  cases p <;> cases a <;> cases b <;> rfl

def cube (x y z : Bool) : Bool :=
  (x || y || z) && (x || y || !z) && (x || !y || z) && (x || !y || !z)

theorem cube_value (x y z : Bool) : cube x y z = x := by
  cases x <;> cases y <;> cases z <;> rfl

theorem write_gate (p x y z s : Bool) :
    (!p && pair p x s) = (!p && cube x y z) := by
  rw [pin_value, cube_value]
  cases p <;> cases x <;> rfl

def guarded (g a b : Bool) : Bool := g || !a || b

theorem equality_encodings (g a b c : Bool) :
    (guarded g a b && guarded g b c && guarded g c a) =
      (guarded g a b && guarded g b a && guarded g b c && guarded g c b) := by
  cases g <;> cases a <;> cases b <;> cases c <;> rfl

/-- A single signed clause forbids the wrong output for one input pair. -/
def forbidsWrong (f : Bool → Bool → Bool) (x y z a b : Bool) : Bool :=
  (y != a) || (z != b) || (x == f a b)

def gateTable (f : Bool → Bool → Bool) (x y z : Bool) : Bool :=
  forbidsWrong f x y z false false && forbidsWrong f x y z false true &&
  forbidsWrong f x y z true false && forbidsWrong f x y z true true

theorem programmed_value (f : Bool → Bool → Bool) (x y z : Bool) :
    gateTable f x y z = (x == f y z) := by
  cases y <;> cases z <;> simp [gateTable, forbidsWrong]

/-- Each gate refers to logical wires already in its list. Prepending the output
allows de Bruijn indices. A fixed default makes both semantics total. -/
inductive Net where
  | output (i : Nat)
  | gate (i j : Nat) (f : Bool → Bool → Bool) (rest : Net)

def eval : Net → List Bool → Bool
  | .output i, env => env.getD i false
  | .gate i j f rest, env =>
    eval rest (f (env.getD i false) (env.getD j false) :: env)

def hasSignedExtension : Net → List Bool → Prop
  | .output i, env => env.getD i false = true
  | .gate i j f rest, env =>
    ∃ x, gateTable f x (env.getD i false) (env.getD j false) = true ∧
      hasSignedExtension rest (x :: env)

theorem circuit_projection (net : Net) (env : List Bool) :
    hasSignedExtension net env ↔ eval net env = true := by
  induction net generalizing env with
  | output i => rfl
  | gate i j f rest ih =>
    simp only [hasSignedExtension, eval, programmed_value, beq_iff_eq, ih]
    constructor
    · rintro ⟨x, rfl, h⟩
      exact h
    · intro h
      exact ⟨_, rfl, h⟩

theorem gate_rows_exceed_touched_names (names rows : Nat) (nonempty : 0 < names)
    (degreeCount : 4 * names ≤ 3 * rows) : names < rows := by omega

end BalancedProgrammableCircuit
