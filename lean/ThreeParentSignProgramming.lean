import Std

namespace ThreeParentSignProgramming

def pin (a b t : Bool) : Bool := (a || b || t) && (a || b || !t)

theorem pin_exact (a b t : Bool) : pin a b t = (a || b) := by
  cases a <;> cases b <;> cases t <;> rfl

theorem propagate (a b c t u : Bool) :
    (pin a b t && (!a || b || c)) = (pin a b t && pin b c u) := by
  simp only [pin_exact]
  cases a <;> cases b <;> cases c <;> rfl

def projected (f : Bool → Bool) : Bool := f false || f true

theorem birth_edit (a b c : Bool) :
    projected (fun t => (!a || b || t) && (!t || b || c)) = (!a || b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem retarget (c e t s a b : Bool) :
    projected (fun u => pin c e s && (s || a || u) && (s || !u || b)) =
      (pin c e t && (s || a || b)) := by
  simp only [projected, pin_exact]
  cases c <;> cases e <;> cases s <;> cases a <;> cases b <;> rfl

theorem raw_name (a c d h : Bool) :
    projected (fun z => pin a c d && (a || !c || z) && (!z || d || !h)) =
      ((a || c || h) && (a || c || !d) && (a || d || !h)) := by
  cases a <;> cases c <;> cases d <;> cases h <;> rfl

theorem selector_swap (a b t c u : Bool) :
    (pin a b t && (!a || b || c)) = (pin a b u && pin b c t) := by
  simp only [pin_exact]
  cases a <;> cases b <;> cases c <;> rfl

/-- lₜ and lₛ can be either polarity of t and s. The equality even holds
    when regarded as independent inputs. -/
theorem strict_contact (a b t s lt ls w : Bool) :
    projected (fun z => pin a b s && (lt || ls || z) && (lt || !z || w)) =
      (pin a b t && (lt || ls || w)) := by
  simp only [projected, pin_exact]
  cases a <;> cases b <;> cases lt <;> cases ls <;> cases w <;> rfl

def first (a b u : Bool) : Bool :=
  (!a || u) && (a || !b || u) && (a || b || !u)

def second (c u v : Bool) : Bool :=
  (c || v) && (c || u || v) && (c || u || !v)

theorem or_wire (a b u : Bool) : first a b u = (u == (a || b)) := by
  cases a <;> cases b <;> cases u <;> rfl

theorem finish (c u : Bool) :
    projected (fun v => second c u v) = (c || u) := by
  cases c <;> cases u <;> rfl

theorem clause_programming (a b c : Bool) :
    projected (fun u => first a b u && projected (fun v => second c u v)) =
      (a || b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

end ThreeParentSignProgramming
