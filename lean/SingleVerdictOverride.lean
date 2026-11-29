import Std

namespace SingleVerdictOverride

def override (core data selector : Bool) := if selector then data else core

private theorem cancelTwice (a b : Bool) : (a ^^ b ^^ b) = a := by
  cases a <;> cases b <;> rfl

private theorem changeBit (a b c target : Bool) (h₁ : a ≠ target) (h₂ : b ≠ c) :
    (a ^^ b ^^ c) = target := by
  cases a <;> cases b <;> cases c <;> cases target <;> simp_all

/-- Both data values are possible on a path that never reads the data bit. -/
theorem slope_eq_selector (base slope core selector : Bool)
    (correct : ∀ data, (base ^^ (slope && data)) = override core data selector) :
    slope = selector := by
  have lo := correct false
  have hi := correct true
  cases base <;> cases slope <;> cases core <;> cases selector <;>
    simp_all [override]

/-- If each next reply can change at a reference point while retaining its
previous replies, affine queries realize every joint reply pattern. The
ternary operation on core inputs is x+a+b in the binary vector space. -/
private theorem allPatterns {X : Type} (read : Nat → X → Bool)
    (mix : X → X → X → X)
    (affine : ∀ i x a b, read i (mix x a b) = (read i x ^^ read i a ^^ read i b))
    (x₀ : X) (target : Nat → Bool) (n : Nat)
    (canChange : ∀ i, i < n → ∃ y, (∀ j, j < i → read j y = read j x₀) ∧
      read i y ≠ read i x₀) :
    ∃ x, ∀ i, i < n → read i x = target i := by
  induction n with
  | zero => exact ⟨x₀, by omega⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih (fun i hi => canChange i (by omega))
    by_cases equal : read n x = target n
    · refine ⟨x, fun i hi => ?_⟩
      by_cases h : i = n
      · simpa [h] using equal
      · exact hx i (by omega)
    · obtain ⟨y, previous, different⟩ := canChange n (by omega)
      refine ⟨mix x x₀ y, fun i hi => ?_⟩
      rw [affine]
      by_cases h : i = n
      · subst i
        exact changeBit _ _ _ _ equal (Ne.symm different)
      · have lt : i < n := by omega
        rw [previous i lt, cancelTwice, hx i lt]

/-- A reachable data-free leaf of an affine-output tree for the override
loses an actual question on the selector-zero slice. The witness index has
its reply forced by its own earlier replies on that slice. The fixed path
has n queries. Its i-th query off the slice adds selector times shift i. -/
theorem forced_question {X : Type} (n : Nat) (core : X → Bool)
    (read : Nat → X → Bool) (shift : Nat → Bool) (mix : X → X → X → X)
    (affine : ∀ i x a b, read i (mix x a b) = (read i x ^^ read i a ^^ read i b))
    (x₀ : X) (labelBase : X → Bool → Bool) (dataSlope : Bool)
    (leafCorrect : ∀ x selector,
      (∀ i, i < n → (read i x ^^ (selector && shift i)) = read i x₀) →
      ∀ data, (labelBase x selector ^^ (dataSlope && data)) =
        override (core x) data selector) :
    ∃ i, i < n ∧ ∀ x, (∀ j, j < i → read j x = read j x₀) →
      read i x = read i x₀ := by
  classical
  apply Classical.byContradiction
  intro none
  have canChange : ∀ i, i < n → ∃ y,
      (∀ j, j < i → read j y = read j x₀) ∧ read i y ≠ read i x₀ := by
    intro i hi
    apply Classical.byContradiction
    intro noWitness
    apply none
    refine ⟨i, hi, fun x previous => ?_⟩
    apply Classical.byContradiction
    intro unequal
    exact noWitness ⟨x, previous, unequal⟩
  obtain ⟨x₁, h₁⟩ := allPatterns read mix affine x₀
    (fun i => read i x₀ ^^ shift i) n canChange
  have atZero := slope_eq_selector _ _ _ _ (leafCorrect x₀ false (by simp))
  have atOne := slope_eq_selector _ _ _ _ (leafCorrect x₁ true (by
    intro i hi
    rw [h₁ i hi]
    simp))
  simp_all

/-- At the first data-dependent query, the neutral selector allows the
simulator to specialize the data bit to the rest of the affine query. -/
theorem specialize_first_query {X : Type} (core rest : X → Bool) (x : X) :
    (rest x ^^ rest x) = false ∧ override (core x) (rest x) false = core x := by
  cases h : rest x <;> simp [override]

end SingleVerdictOverride
