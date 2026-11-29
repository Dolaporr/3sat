namespace SharedMatchingLinkCycles

/-- Binary implication clauses along a path, ending at a prescribed literal. -/
def pathRows {α : Type} (value : α → Prop) (target : Prop) (head : α) :
    List α → Prop
  | [] => value head → target
  | next :: rest => (value head → value next) ∧ pathRows value target next rest

theorem propagate {α : Type} (value : α → Prop) (target : Prop) (head : α)
    (tail : List α) : pathRows value target head tail → value head → target := by
  induction tail generalizing head with
  | nil => exact fun h => h
  | cons next rest ih =>
    intro rows first
    exact ih next rows.2 (rows.1 first)

/-- Group the clauses of the cycle under their common negative source literal. -/
def linkRows {α : Type} (value : α → Prop) (source target : Prop)
    (head : α) (tail : List α) : Prop :=
  source → (target ∨ value head) ∧ pathRows value target head tail

theorem link_sound {α : Type} (value : α → Prop) (source target : Prop)
    (head : α) (tail : List α) :
    linkRows value source target head tail → source → target := by
  intro rows src
  rcases rows src with ⟨initial, path⟩
  exact initial.elim id (propagate value target head tail path)

theorem path_all_true {α : Type} (target : Prop) (h : target)
    (head : α) (tail : List α) :
    pathRows (fun _ => True) target head tail := by
  induction tail generalizing head with
  | nil => exact fun _ => h
  | cons next rest ih => exact ⟨fun _ => trivial, ih next⟩

/-- All implications are realized with the same assignment to every internal
    name, even when the cycles intersect or repeat an internal name. -/
theorem shared_projection {α ι : Type} (source target : ι → Prop)
    (head : ι → α) (tail : ι → List α) :
    (∃ value : α → Prop, ∀ i, linkRows value (source i) (target i) (head i) (tail i)) ↔
      ∀ i, source i → target i := by
  constructor
  · rintro ⟨value, rows⟩ i
    exact link_sound value (source i) (target i) (head i) (tail i) (rows i)
  · intro implications
    refine ⟨fun _ => True, ?_⟩
    intro i src
    exact ⟨Or.inl (implications i src), path_all_true _ (implications i src) _ _⟩

end SharedMatchingLinkCycles
