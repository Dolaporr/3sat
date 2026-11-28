import Std

namespace ThreeQuadraticCycleImages

abbrev Four := Fin 16
abbrev Five := Fin 32
abbrev Gap := Fin 3

/-- The coefficients are over the two-element field. -/
def insertValue (x : Four) (g : Gap) : Bool :=
  let a := x.val.testBit 0
  let b := x.val.testBit 1
  let c := x.val.testBit 2
  let d := x.val.testBit 3
  match g.val with
  | 0 => (a && c) ^^ (b && c) ^^ d ^^ (c && d)
  | 1 => b ^^ c
  | _ => true ^^ b ^^ (b && c) ^^ (b && d) ^^ (c && d)

def emit (x : Four) (g : Gap) : Five :=
  let place := 2^(g.val+1)
  ⟨(x.val%place + (insertValue x g).toNat*place + 2*place*(x.val/place))%32,
    Nat.mod_lt _ (by decide)⟩

def erase (y : Five) (g : Gap) : Four :=
  let place := 2^(g.val+1)
  ⟨(y.val%place + place*(y.val/(2*place)))%16, Nat.mod_lt _ (by decide)⟩

def internal (n x : Nat) := (List.range (n-1)).all fun i => x.testBit i || x.testBit (i+1)

/-- Walk through the unchanged exterior and check the edge back to the first bit. -/
def finish (first : Bool) : Bool → List Bool → Bool
  | last, [] => last || first
  | last, b :: tail => (last || b) && finish first b tail

def cycle (n prefixBits : Nat) (tail : List Bool) :=
  internal n prefixBits && finish (prefixBits.testBit 0) (prefixBits.testBit (n-1)) tail

theorem boundary_checks : ∀ (x : Four) (g : Gap),
    let y := emit x g
    internal 5 y = internal 4 x ∧ y.val.testBit 0 = x.val.testBit 0 ∧
    y.val.testBit 4 = x.val.testBit 3 ∧ erase y g = x := by decide

theorem preserves_all_exteriors (x : Four) (g : Gap) (tail : List Bool) :
    cycle 5 (emit x g) tail = cycle 4 x tail := by
  obtain ⟨h,first,last,_⟩ := boundary_checks x g
  change (internal 5 (emit x g) && finish ((emit x g).val.testBit 0)
    ((emit x g).val.testBit 4) tail) = (internal 4 x && finish (x.val.testBit 0) (x.val.testBit 3) tail)
  rw [h,first,last]

inductive Dispatcher where
  | ret (g : Gap)
  | branchLT (limit : Nat) (yes no : Dispatcher)

def dispatch (y : Nat) : Dispatcher → Gap × Nat
  | .ret g => (g,0)
  | .branchLT k l r =>
    let next := if y < k then dispatch y l else dispatch y r
    (next.1,next.2+1)

def chooser : Dispatcher := .branchLT 12
  (.branchLT 4 (.branchLT 2 (.ret 0) (.ret 2))
    (.branchLT 8 (.branchLT 6 (.ret 0) (.ret 1)) (.branchLT 10 (.ret 2) (.ret 1))))
  (.branchLT 22 (.branchLT 18 (.branchLT 16 (.ret 2) (.ret 1)) (.branchLT 20 (.ret 0) (.ret 2)))
    (.branchLT 26 (.branchLT 24 (.ret 0) (.ret 2)) (.branchLT 30 (.ret 1) (.ret 2))))

theorem recovery : ∀ y : Five,
    let r := dispatch y chooser
    emit (erase y r.1) r.1 = y ∧ r.2 ≤ 4 := by decide

theorem covers_all_exteriors (y : Five) (tail : List Bool) :
    let r := dispatch y chooser
    ∃ x : Four, emit x r.1 = y ∧ cycle 4 x tail = cycle 5 y tail ∧ r.2 ≤ 4 := by
  obtain ⟨same,cost⟩ := recovery y
  refine ⟨erase y (dispatch y chooser).1,same,?_,cost⟩
  have h := preserves_all_exteriors (erase y (dispatch y chooser).1) (dispatch y chooser).1 tail
  rw [same] at h
  exact h.symm

end ThreeQuadraticCycleImages
