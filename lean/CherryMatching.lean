import Std

/- An original occurrence chosen in either child is an admissible representative
for the pivot at this node. The types distinguish pivot nodes from clause leaves. -/
namespace CherryMatching

inductive Shape where
  | leaf
  | fork (a b : Shape)

def Leaf : Shape → Type
  | .leaf => Unit
  | .fork a b => Sum (Leaf a) (Leaf b)

def Pivot : Shape → Type
  | .leaf => Empty
  | .fork a b => Sum Unit (Sum (Pivot a) (Pivot b))

def Reps : Shape → Type
  | .leaf => Unit
  | .fork a b => (Leaf a × Leaf b) × (Reps a × Reps b)

def incident : (t : Shape) → Reps t → Pivot t → Leaf t → Prop
  | .leaf, _, i, _ => nomatch i
  | .fork _ _, r, .inl _, .inl x => x = r.1.1
  | .fork _ _, r, .inl _, .inr x => x = r.1.2
  | .fork a _, r, .inr (.inl i), .inl x => incident a r.2.1 i x
  | .fork _ _, _, .inr (.inl _), .inr _ => False
  | .fork _ b, r, .inr (.inr i), .inr x => incident b r.2.2 i x
  | .fork _ _, _, .inr (.inr _), .inl _ => False

theorem reserve (t : Shape) (r : Reps t) (omitted : Leaf t) :
    ∃ f : Pivot t → Leaf t, (∀ x y, f x = f y → x = y) ∧
      (∀ i, f i ≠ omitted) ∧ ∀ i, incident t r i (f i) := by
  induction t with
  | leaf =>
    refine ⟨(fun i => nomatch i), ?_, ?_, ?_⟩
    all_goals intro i; exact nomatch i
  | fork a b ia ib =>
    cases omitted with
    | inl left =>
      obtain ⟨fl, hl, nl, vl⟩ := ia r.2.1 left
      obtain ⟨fr, hr, nr, vr⟩ := ib r.2.2 r.1.2
      let f : Pivot (.fork a b) → Leaf (.fork a b)
        | .inl _ => .inr r.1.2
        | .inr (.inl i) => .inl (fl i)
        | .inr (.inr i) => .inr (fr i)
      refine ⟨f, ?_, ?_, ?_⟩
      · rintro (⟨⟩ | (x | x)) (⟨⟩ | (y | y)) h <;> simp [f, Sum.inl.injEq, Sum.inr.injEq] at h ⊢
        all_goals first
          | exact congrArg (fun z : Pivot a => (Sum.inr (Sum.inl z) : Pivot (.fork a b))) (hl _ _ (Sum.inl.inj h))
          | exact congrArg (fun z : Pivot b => (Sum.inr (Sum.inr z) : Pivot (.fork a b))) (hr _ _ (Sum.inr.inj h))
          | exact nr _ (Sum.inr.inj h).symm
          | exact nr _ (Sum.inr.inj h)
          | exact nl _ (Sum.inl.inj h).symm
          | exact nl _ (Sum.inl.inj h)
          | rfl
      · rintro (⟨⟩ | (x | x)) <;> simp [f, Sum.inl.injEq, Sum.inr.injEq]
        all_goals first | exact fun h => nl _ (Sum.inl.inj h) | exact fun h => nr _ (Sum.inr.inj h) | exact nl _ | exact nr _
      · rintro (⟨⟩ | (x | x)) <;> simp [incident, f]
        all_goals first | exact vl _ | exact vr _
    | inr right =>
      obtain ⟨fl, hl, nl, vl⟩ := ia r.2.1 r.1.1
      obtain ⟨fr, hr, nr, vr⟩ := ib r.2.2 right
      let f : Pivot (.fork a b) → Leaf (.fork a b)
        | .inl _ => .inl r.1.1
        | .inr (.inl i) => .inl (fl i)
        | .inr (.inr i) => .inr (fr i)
      refine ⟨f, ?_, ?_, ?_⟩
      · rintro (⟨⟩ | (x | x)) (⟨⟩ | (y | y)) h <;> simp [f, Sum.inl.injEq, Sum.inr.injEq] at h ⊢
        all_goals first
          | exact congrArg (fun z : Pivot a => (Sum.inr (Sum.inl z) : Pivot (.fork a b))) (hl _ _ (Sum.inl.inj h))
          | exact congrArg (fun z : Pivot b => (Sum.inr (Sum.inr z) : Pivot (.fork a b))) (hr _ _ (Sum.inr.inj h))
          | exact nr _ (Sum.inr.inj h).symm
          | exact nr _ (Sum.inr.inj h)
          | exact nl _ (Sum.inl.inj h).symm
          | exact nl _ (Sum.inl.inj h)
          | rfl
      · rintro (⟨⟩ | (x | x)) <;> simp [f, Sum.inl.injEq, Sum.inr.injEq]
        all_goals first | exact fun h => nl _ (Sum.inl.inj h) | exact fun h => nr _ (Sum.inr.inj h) | exact nl _ | exact nr _
      · rintro (⟨⟩ | (x | x)) <;> simp [incident, f]
        all_goals first | exact vl _ | exact vr _

end CherryMatching
