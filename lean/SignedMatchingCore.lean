import Std

namespace SignedMatchingCore

/-- Both matchings use the intermediate bank, and the acceptance condition
    tests the original occurrence bits. -/
theorem compose {I J : Type} (σ : I → J) (inv : J → I) (τ : J → I)
    (linv : ∀ i, inv (σ i) = i) (rinv : ∀ j, σ (inv j) = j)
    (a : I → Bool) (b : J → Bool) (accept : (I → Bool) → Prop) :
    (∃ (x : I → Bool) (y : J → Bool), accept x ∧
      (∀ i, y (σ i) = (x i ^^ a i)) ∧ (∀ j, x (τ j) = (y j ^^ b j))) ↔
    (∃ x, accept x ∧ ∀ i, x (τ (σ i)) = ((x i ^^ a i) ^^ b (σ i))) := by
  constructor
  · rintro ⟨x, y, ok, left, right⟩
    exact ⟨x, ok, fun i => (right (σ i)).trans (by rw [left i])⟩
  · rintro ⟨x, ok, joint⟩
    refine ⟨x, (fun j => x (inv j) ^^ a (inv j)), ok, ?_, ?_⟩
    · intro i
      simp [linv]
    · intro j
      have h := joint (inv j)
      simpa [rinv] using h

/-- Multiply labels in F₂[X]/(X³+X+1). -/
def xtime (b : BitVec 3) : BitVec 3 :=
  (b <<< 1) ^^^ (if b.getLsbD 2 then 3 else 0)

def label (a b : BitVec 3) : BitVec 3 :=
  (if a.getLsbD 0 then b else 0) ^^^
  (if a.getLsbD 1 then xtime b else 0) ^^^
  (if a.getLsbD 2 then xtime (xtime b) else 0)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- A nonzero fresh parameter makes at least one copy forbid any given
    assignment to the three original variables, for any old sign pattern. -/
theorem all_patterns (delta base target : BitVec 3) (nz : delta ≠ 0) :
    ∃ j : BitVec 3, (base ^^^ label j delta) = target := by
  have all : ∀ d p t : BitVec 3, d ≠ 0 → ∃ j : BitVec 3, (p ^^^ label j d) = t := by decide
  exact all delta base target nz

/-- Eight copies on the same variables accept their local assignment precisely
    when the new parameter vanishes and the old clause accepts it. -/
theorem copies_accept (d base assignment : BitVec 3) :
    (∀ j, (base ^^^ label j d) ≠ assignment) ↔ d = 0 ∧ base ≠ assignment := by
  constructor
  · intro h
    have zero : d = 0 := by
      by_cases eq : d = 0
      · exact eq
      · obtain ⟨j, bad⟩ := all_patterns d base assignment eq
        exact False.elim (h j bad)
    refine ⟨zero, ?_⟩
    simpa [label, xtime] using h (0 : BitVec 3)
  · rintro ⟨rfl, h⟩ j
    have z : ∀ k : BitVec 3, label k 0 = 0 := by decide
    rw [z j]
    simpa using h

end SignedMatchingCore
