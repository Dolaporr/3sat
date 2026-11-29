import Std.Tactic.BVDecide

namespace TetrahedralParity

abbrev Table := BitVec 8

/-- The bit for (a,b,c) has index a + 2*b + 4*c. -/
def entry (r : Table) (a b c : Nat) : Bool :=
  r.getLsbD (a + 2*b + 4*c)

/-- One assignment of the common existential bit in the three-face gadget. -/
def atWitness (left middle right : Table) (a b c z : Nat) : Bool :=
  entry left a b z && entry middle a c z && entry right b c z

def projected (left middle right : Table) (a b c : Nat) : Bool :=
  atWitness left middle right a b c 0 || atWitness left middle right a b c 1

def pack (row : Nat → Nat → Nat → Bool) : Table :=
  BitVec.ofBool (row 1 1 1) ++ BitVec.ofBool (row 0 1 1) ++
  BitVec.ofBool (row 1 0 1) ++ BitVec.ofBool (row 0 0 1) ++
  BitVec.ofBool (row 1 1 0) ++ BitVec.ofBool (row 0 1 0) ++
  BitVec.ofBool (row 1 0 0) ++ BitVec.ofBool (row 0 0 0)

def isParity (r : Table) : Prop := r = 105 ∨ r = 150

/-- Three arbitrary ternary relations can project to parity on the unshared
    variables only when at least one child is itself a parity relation. -/
theorem parity_propagates (left middle right : Table) :
    isParity (pack (projected left middle right)) →
      isParity left ∨ isParity middle ∨ isParity right := by
  simp only [isParity, pack, projected, atWitness, entry]
  bv_decide

/-- With two private copies of c, an additional face suffices. The four scopes
    are (a,b,u), (a,b,v), (a,c,u) and (b,c,v). The equality constraints ignore
    their first arguments. -/
theorem four_faces {D : Type} (A B : D → D → D → Prop) (a b c : D) :
    (∃ u v, A a b u ∧ B a b v ∧ u = c ∧ v = c) ↔ A a b c ∧ B a b c := by
  constructor
  · rintro ⟨_, _, ha, hb, rfl, rfl⟩
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨c, c, ha, hb, rfl, rfl⟩

/-- Explicit nonparity leaf tables for each parity sign. The equality table
    (last two positions equal) has mask 195 in this bit order. -/
theorem fourth_face_witnesses :
    ((107 : Table) &&& 109 = 105) ∧ ((151 : Table) &&& 158 = 150) ∧
    ¬isParity 107 ∧ ¬isParity 109 ∧ ¬isParity 151 ∧ ¬isParity 158 ∧
    ¬isParity 195 := by
  simp [isParity]

/-- Three proper scopes can implement parity when two of their relations
    receive the same two external bits. Each individual gate is nonparity. -/
theorem three_gate_rescue (a b c : Bool) :
    (∃ u v : Bool, u = (a || b) ∧ v = (a && b) ∧ c = (u && !v)) ↔
      c = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> decide

def exactlyOne (a b c : Bool) : Bool :=
  (a && !b && !c) || (!a && b && !c) || (!a && !b && c)

def triangleRow (a b c u v w : Bool) : Bool :=
  exactlyOne (!a) u v && exactlyOne b u w && exactlyOne c v w

/-- A triangle of exactly-one constraints with one complemented terminal has
    the even-parity boundary relation. -/
theorem exact_one_triangle (a b c : Bool) :
    (∃ u v w : Bool, triangleRow a b c u v w = true) ↔ c = (a ^^ b) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Every accepted boundary row has at most one internal witness. -/
theorem unique_triangle_witness (a b c u v w i j k : Bool) :
    triangleRow a b c u v w → triangleRow a b c i j k →
      u = i ∧ v = j ∧ w = k := by
  simp only [triangleRow, exactlyOne]
  bv_decide

end TetrahedralParity
