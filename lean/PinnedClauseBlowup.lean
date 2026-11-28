import Std

namespace PinnedClauseBlowup

structure Lit (V : Type) where
  var : V
  sign : Bool

structure Clause (V : Type) where
  a : Lit V
  b : Lit V
  c : Lit V

variable {V I : Type}

def ExpandedSat (clauses : Clause V → Prop) (allow : V → I → Bool → Prop) : Prop :=
  ∃ f : V → I → Bool,
    (∀ v i, allow v i (f v i)) ∧
    ∀ C, clauses C → ∀ i j k,
      f C.a.var i = C.a.sign ∨ f C.b.var j = C.b.sign ∨ f C.c.var k = C.c.sign

def Uniform (support : V → Bool → Prop) (l : Lit V) : Prop :=
  ∀ b, support l.var b → b = l.sign

def QuotientSat (clauses : Clause V → Prop) (allow : V → I → Bool → Prop) : Prop :=
  ∃ support : V → Bool → Prop,
    (∀ v i, ∃ b, support v b ∧ allow v i b) ∧
    ∀ C, clauses C → Uniform support C.a ∨ Uniform support C.b ∨ Uniform support C.c

theorem productOr {A B C : I → Prop} :
    (∀ i j k, A i ∨ B j ∨ C k) ↔ (∀ i, A i) ∨ (∀ j, B j) ∨ (∀ k, C k) := by
  classical
  constructor
  · intro allTuples
    by_cases a : ∀ i, A i
    · exact Or.inl a
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp a
      by_cases b : ∀ j, B j
      · exact Or.inr (Or.inl b)
      · obtain ⟨j, hj⟩ := Classical.not_forall.mp b
        exact Or.inr (Or.inr (fun k => ((allTuples i j k).resolve_left hi).resolve_left hj))
  · intro h i j k
    rcases h with a | b | c
    · exact Or.inl (a i)
    · exact Or.inr (Or.inl (b j))
    · exact Or.inr (Or.inr (c k))

theorem exactQuotient (clauses : Clause V → Prop) (allow : V → I → Bool → Prop) :
    ExpandedSat clauses allow ↔ QuotientSat clauses allow := by
  constructor
  · rintro ⟨f, pins, sat⟩
    let support := fun (v : V) (b : Bool) => ∃ i, f v i = b
    refine ⟨support, fun v i => ⟨f v i, ⟨i, rfl⟩, pins v i⟩, ?_⟩
    intro C hC
    have turn (l : Lit V) (h : ∀ i, f l.var i = l.sign) : Uniform support l := by
      rintro b ⟨i, rfl⟩
      exact h i
    rcases productOr.mp (sat C hC) with a | b | c
    · exact Or.inl (turn C.a a)
    · exact Or.inr (Or.inl (turn C.b b))
    · exact Or.inr (Or.inr (turn C.c c))
  · rintro ⟨support, feasible, sat⟩
    let f := fun v i => Classical.choose (feasible v i)
    have use (v : V) (i : I) : support v (f v i) ∧ allow v i (f v i) :=
      Classical.choose_spec (feasible v i)
    refine ⟨f, fun v i => (use v i).2, ?_⟩
    intro C hC i j k
    rcases sat C hC with a | b | c
    · exact Or.inl (a _ (use _ i).1)
    · exact Or.inr (Or.inl (b _ (use _ j).1))
    · exact Or.inr (Or.inr (c _ (use _ k).1))

/-- With one allowed hole, the three false pins at that tuple suffice. -/
theorem aMissingTuple {R : I → I → I → Prop} {a b c : I} (hole : ¬ R a b c) :
    ∃ x y z : I → Bool,
      x a = false ∧ y b = false ∧ z c = false ∧
      ∀ i j k, R i j k → x i = true ∨ y j = true ∨ z k = true := by
  classical
  refine ⟨fun i => decide (i ≠ a), fun j => decide (j ≠ b), fun k => decide (k ≠ c),
    by simp, by simp, by simp, ?_⟩
  intro i j k kept
  by_cases hi : i = a
  · by_cases hj : j = b
    · by_cases hk : k = c
      · subst i; subst j; subst k
        exact (hole kept).elim
      · exact Or.inr (Or.inr (by simp [hk]))
    · exact Or.inr (Or.inl (by simp [hj]))
  · exact Or.inl (by simp [hi])

end PinnedClauseBlowup
