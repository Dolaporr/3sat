import Std

namespace TernaryInsertionWalks

inductive Step where | flat | up | down
  deriving DecidableEq, Repr
open Step

-- A derivation tree replaces one edge by two edges, or leaves it as a terminal.
inductive Edge : Step → List Step → Prop where
  | leaf (x) : Edge x [x]
  | peak : Edge up u → Edge down d → Edge flat (u ++ d)
  | beforeUp : Edge flat f → Edge up u → Edge up (f ++ u)
  | beforeDown : Edge flat f → Edge down d → Edge down (f ++ d)

inductive Motzkin : List Step → Prop where
  | empty : Motzkin []
  | horizontal : Motzkin p → Motzkin (flat :: p)
  | excursion : Motzkin p → Motzkin q → Motzkin (up :: (p ++ down :: q))

theorem cat {p q} (hp : Motzkin p) (hq : Motzkin q) : Motzkin (p ++ q) := by
  induction hp with
  | empty => exact hq
  | horizontal _ ih => exact .horizontal ih
  | excursion _ _ _ ih => simpa [List.append_assoc] using Motzkin.excursion ‹Motzkin _› ih

-- Every balanced prefix can be inserted in front of a surviving vertical edge.
theorem prepend {p} (hp : Motzkin p) :
    (∀ u, Edge up u → Edge up (p ++ u)) ∧ (∀ d, Edge down d → Edge down (p ++ d)) := by
  induction hp with
  | empty => simp
  | horizontal _ ih =>
    constructor
    · intro u hu
      simpa using Edge.beforeUp (.leaf flat) (ih.1 u hu)
    · intro d hd
      simpa using Edge.beforeDown (.leaf flat) (ih.2 d hd)
  | excursion _ _ ihp ihq =>
    have peak := Edge.peak (.leaf up) (ihp.2 [down] (.leaf down))
    constructor
    · intro u hu
      simpa [List.append_assoc] using Edge.beforeUp peak (ihq.1 u hu)
    · intro d hd
      simpa [List.append_assoc] using Edge.beforeDown peak (ihq.2 d hd)

def Shape : Step → List Step → Prop
  | flat, z => z = [flat] ∨ ∃ p q, Motzkin p ∧ Motzkin q ∧ z = p ++ up :: (q ++ [down])
  | up, z => ∃ p, Motzkin p ∧ z = p ++ [up]
  | down, z => ∃ p, Motzkin p ∧ z = p ++ [down]

theorem flatBalanced {z} (h : Shape flat z) : Motzkin z := by
  rcases h with rfl | ⟨p,q,hp,hq,rfl⟩
  · exact .horizontal .empty
  · exact cat hp (.excursion hq .empty)

theorem sound {x z} (h : Edge x z) : Shape x z := by
  induction h with
  | leaf x =>
    cases x with
    | flat => exact Or.inl rfl
    | up => exact ⟨[], .empty, rfl⟩
    | down => exact ⟨[], .empty, rfl⟩
  | peak _ _ ih1 ih2 =>
    rcases ih1 with ⟨p,hp,rfl⟩
    rcases ih2 with ⟨q,hq,rfl⟩
    exact Or.inr ⟨p,q,hp,hq, by simp [List.append_assoc]⟩
  | beforeUp _ _ ih1 ih2 =>
    rcases ih2 with ⟨p,hp,rfl⟩
    exact ⟨_, cat (flatBalanced ih1) hp, by simp [List.append_assoc]⟩
  | beforeDown _ _ ih1 ih2 =>
    rcases ih2 with ⟨p,hp,rfl⟩
    exact ⟨_, cat (flatBalanced ih1) hp, by simp [List.append_assoc]⟩

theorem complete {x z} (h : Shape x z) : Edge x z := by
  cases x with
  | flat =>
    rcases h with rfl | ⟨p,q,hp,hq,rfl⟩
    · exact .leaf flat
    · simpa [List.append_assoc] using Edge.peak ((prepend hp).1 [up] (.leaf up))
                                              ((prepend hq).2 [down] (.leaf down))
  | up =>
    rcases h with ⟨p,hp,rfl⟩
    exact (prepend hp).1 [up] (.leaf up)
  | down =>
    rcases h with ⟨p,hp,rfl⟩
    exact (prepend hp).2 [down] (.leaf down)

def operation (a b : Fin 3) : Fin 3 :=
  (a+1) - ((a-b)*(a-b))

def orientation (a b : Fin 3) : Step :=
  if a = b then flat else if a+1 = b then up else down

theorem localOrientation : ∀ a b : Fin 3,
    (orientation a (operation a b), orientation (operation a b) b) =
    match orientation a b with
    | flat => (up,down)
    | up => (flat,up)
    | down => (flat,down) := by decide

end TernaryInsertionWalks
