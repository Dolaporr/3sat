import Std

namespace LocalRankBlockSummary

/-- Records at a single key include the claimed result of each read. -/
inductive Event (α : Type) where
  | read (v : α)
  | write (v : α)

def decodeEvent (f : α → β) : Event α → Event β
  | .read v => .read (f v)
  | .write v => .write (f v)

def replay [DecidableEq α] : List (Event α) → α → Option α
  | [], initial => some initial
  | .read v :: rest, initial =>
      if v = initial then replay rest initial else none
  | .write v :: rest, _ => replay rest v

theorem replay_decode [DecidableEq α] [DecidableEq β] (f : α → β)
    (reflectEq : ∀ a b, f a = f b → a = b)
    (events : List (Event α)) (initial : α) :
    replay (events.map (decodeEvent f)) (f initial) =
    (replay events initial).map f := by
  induction events generalizing initial with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | read v =>
      by_cases h : v = initial
      · subst v
        simp [decodeEvent, replay, ih]
      · have hn : f v ≠ f initial := fun h' => h (reflectEq _ _ h')
        simp [decodeEvent, replay, h, hn]
    | write v => simpa [decodeEvent, replay] using ih v

/-- Filtering a chronological block by its actual address gives exactly the
rank-filtered block, even when guest addresses are large native words. -/
theorem filter_decoded_address [DecidableEq α] [DecidableEq β]
    (f : α → β) (reflectEq : ∀ a b, f a = f b → a = b)
    (items : List (α × γ)) (addr : α) :
    (items.map (fun p => (f p.1, p.2))).filter (fun p => decide (p.1 = f addr)) =
    (items.filter (fun p => decide (p.1 = addr))).map (fun p => (f p.1, p.2)) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    by_cases h : item.1 = addr
    · simp [h, ih]
    · have hn : f item.1 ≠ f addr := fun h' => h (reflectEq _ _ h')
      simp [h, hn, ih]

/-- If a single numerical result is claimed for each repeated opcode/input
key, checking one representative enforces every requested operation. -/
theorem check_representatives {Key Word : Type} (execute : Key → Word)
    (claims checked : List (Key × Word))
    (covered : ∀ c ∈ claims, ∃ d ∈ checked, d.1 = c.1)
    (consistent : ∀ c ∈ claims, ∀ d ∈ checked, d.1 = c.1 → d.2 = c.2)
    (passed : ∀ d ∈ checked, execute d.1 = d.2) :
    ∀ c ∈ claims, execute c.1 = c.2 := by
  intro c hc
  obtain ⟨d, hd, hk⟩ := covered c hc
  calc
    execute c.1 = execute d.1 := congrArg execute hk.symm
    _ = d.2 := passed d hd
    _ = c.2 := consistent c hc d hd hk

end LocalRankBlockSummary
