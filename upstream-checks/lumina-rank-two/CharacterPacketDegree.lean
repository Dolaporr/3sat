import RankTwo

namespace CharacterPacketDegree

/-- Boolean cubes with a distinguished first coordinate. -/
def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

variable {K : Type*} [Field K]

/-- Multilinear degree at most d via the restrictions and their first difference.
Negative d forces the zero function. -/
def Low : (n : Nat) → Int → (Cube n → K) → Prop
  | 0, d, f => d < 0 → ∀ x, f x = 0
  | n+1, d, f => Low n d (fun x => f (false,x)) ∧ Low n d (fun x => f (true,x)) ∧
      Low n (d-1) (fun x => f (true,x) - f (false,x))

theorem linear_low (n : Nat) (d : Int) (a b : K) (f g : Cube n → K)
    (hf : Low n d f) (hg : Low n d g) : Low n d (fun x => a*f x + b*g x) := by
  induction n generalizing d with
  | zero =>
    intro h x
    simp [hf h x, hg h x]
  | succ n ih =>
    obtain ⟨f0,f1,fd⟩ := hf
    obtain ⟨g0,g1,gd⟩ := hg
    refine ⟨ih _ _ _ f0 g0, ih _ _ _ f1 g1, ?_⟩
    convert ih _ _ _ fd gd using 1
    ext x
    ring

def twist : (c : List K) → Cube c.length → K
  | [], _ => 1
  | v::vs, (b,x) => (if b then v else 1) * twist vs x

/-- A nonzero function and its coordinatewise character twist require total
multilinear degree at least the number of nontrivial coordinates. -/
theorem uncertainty (cs : List K) (units : ∀ v ∈ cs, v ≠ 0 ∧ v ≠ 1)
    (d e : Int) (f : Cube cs.length → K) (hf : Low cs.length d f)
    (ht : Low cs.length e (fun x => twist cs x * f x))
    (many : d+e < (cs.length : Int)) : ∀ x, f x = 0 := by
  induction cs generalizing d e with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero] at many
    rcases lt_or_ge d 0 with hd|hd
    · exact hf hd
    · intro x
      have v := ht (by omega) x
      simpa [twist] using v
  | cons c cs ih =>
    obtain ⟨hc, h1⟩ := units c (by simp)
    have rest (v) (hv : v ∈ cs) := units v (List.mem_cons_of_mem _ hv)
    obtain ⟨f0,f1,fd⟩ := hf
    obtain ⟨g0,g1,gd⟩ := ht
    have nstep : d+e < (cs.length : Int)+1 := by simpa using many
    have deltaLow : Low cs.length e
        (fun x => twist cs x * (f (true,x) - f (false,x))) := by
      convert linear_low _ _ c⁻¹ (-1) _ _ g1 g0 using 1
      ext x
      simp [twist, ← mul_assoc, hc]
      ring
    have deltaZero := ih rest (d-1) e _ fd deltaLow (by omega)
    have same (x : Cube cs.length) : f (true,x) = f (false,x) :=
      sub_eq_zero.mp (deltaZero x)
    have diffUnit : c-1 ≠ 0 := sub_ne_zero.mpr h1
    have lower : Low cs.length (e-1) (fun x => twist cs x * f (false,x)) := by
      convert linear_low _ _ (c-1)⁻¹ 0 _ _ gd gd using 1
      ext x
      simp [twist, same]
      have factor : c * twist cs x * f (false,x) - twist cs x * f (false,x) =
          (c-1) * (twist cs x * f (false,x)) := by ring
      rw [factor, ← mul_assoc, inv_mul_cancel₀ diffUnit, one_mul]
    have lowZero := ih rest d (e-1) _ f0 lower (by omega)
    rintro ⟨b,x⟩
    cases b
    · exact lowZero x
    · exact (same x).trans (lowZero x)

/-- A function supported on a single character fiber is an eigenfunction
under the twist. -/
theorem fiber_degree (cs : List K) (units : ∀ v ∈ cs, v ≠ 0 ∧ v ≠ 1)
    (d : Int) (f : Cube cs.length → K) (hf : Low cs.length d f)
    (nonzero : ∃ x, f x ≠ 0) (value : K) (fiber : ∀ x, f x ≠ 0 → twist cs x = value) :
    (cs.length : Int) ≤ d+d := by
  by_contra! small
  have other : Low cs.length d (fun x => twist cs x * f x) := by
    convert linear_low _ _ value 0 _ _ hf hf using 1
    ext x
    by_cases zero : f x = 0
    · simp [zero]
    · simp [fiber x zero]
  obtain ⟨x,h⟩ := nonzero
  exact h (uncertainty cs units d d f hf other small x)

#print axioms fiber_degree
end CharacterPacketDegree
