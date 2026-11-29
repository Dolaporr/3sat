import Std

/-! Local counting inequality for the four graph points of one AND gate. -/
namespace AndTetrahedronSlices

abbrev Point := Fin 8
abbrev Mask := Fin 256

def points : List Point := List.finRange 8

def add (x y : Point) : Point := ⟨(x.val ^^^ y.val) % 8, Nat.mod_lt _ (by decide)⟩

/-- The three low bits encode `x + 2*y + 4*z`. -/
def legal (p : Point) : Bool := p = 0 || p = 1 || p = 2 || p = 7

def member (E : Mask) (u : Point) : Bool := E.val.testBit u.val

def closed (E : Mask) : Bool :=
  member E 0 && points.all (fun u => points.all (fun v =>
    !(member E u && member E v) || member E (add u v)))

def size (E : Mask) : Nat := points.countP (member E)

/-- The number of legal points in the coset `a+E`, counted by displacements. -/
def occupancy (E : Mask) (a : Point) : Nat :=
  points.countP (fun u => member E u && legal (add a u))

def tangent (F : Mask) (p : Point) : Bool :=
  points.all (fun u => !member F u || legal (add p u))

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

/-- All sixteen linear subspaces of the three-bit space are included. -/
theorem number_of_subspaces : (List.finRange 256).countP closed = 16 := by decide

/-- Displacements to the four legal vertices include a basis at every legal
    anchor. The zero displacement is harmless when the vertex equals the anchor. -/
theorem legal_toggles_span : ∀ (p v : Point), legal p = true →
    ∃ a b c d : Bool,
      add (add (if a then add p 0 else 0) (if b then add p 1 else 0))
          (add (if c then add p 2 else 0) (if d then add p 7 else 0)) = v := by
  decide

/-- No admissible affine flat contains a plane. -/
theorem tangent_size_bound : ∀ (F : Mask) (p : Point),
    closed F = true → tangent F p = true → size F ≤ 2 := by decide

/-- Pick a graph vertex alone in its coset when one exists. -/
def anchor (E : Mask) : Point :=
  (points.find? (fun p => legal p && occupancy E p == 1)).getD 0

/-- A single choice of anchor works simultaneously for all eight offset cosets. -/
theorem choose_anchor : ∀ (E : Mask), closed E = true →
    legal (anchor E) = true ∧ ∀ a : Point,
      occupancy E a * min 2 (occupancy E (anchor E)) ≤ size E := by decide

/-- This product inequality applies to a tangent subspace possibly
    obtained by projecting a higher-dimensional filtered flat. -/
theorem local_factor (E : Mask) (hE : closed E = true) :
    ∃ p : Point, legal p = true ∧ ∀ (a : Point) (F : Mask),
      closed F = true → tangent F p = true →
      (∀ u, member F u = true → member E u = true) →
      occupancy E a * size F ≤ size E := by
  let p := anchor E
  obtain ⟨hp, hb⟩ := choose_anchor E hE
  refine ⟨p, hp, ?_⟩
  intro a F hF ht hsub
  have hsmall := tangent_size_bound F p hF ht
  have hcount : size F ≤ occupancy E p := by
    apply List.countP_mono_left
    intro u hu hFu
    have hlegal := (List.all_eq_true.mp ht) u hu
    simp [hFu] at hlegal
    simp [hsub u hFu, hlegal]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_min.mpr ⟨hsmall, hcount⟩)) (hb a)

end AndTetrahedronSlices
