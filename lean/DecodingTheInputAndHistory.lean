import Std

namespace DecodingTheInputAndHistory

/-- A completed deterministic computation with adaptive queries to a fixed oracle. -/
inductive Calls (Q W Out : Type) where
  | done (output : Out)
  | read (query : Q) (next : W → Calls Q W Out)

def genuine (oracle : Q → W) : Calls Q W Out → Out
  | .done output => output
  | .read q next => genuine oracle (next (oracle q))

/-- The checker can select any entry in this log and replay just that call. -/
def guessed : Calls Q W Out → List W → Option (Out × List (Q × W))
  | .done output, [] => some (output, [])
  | .done _, _ :: _ => none
  | .read _ _, [] => none
  | .read q next, w :: ws =>
      (guessed (next w) ws).map (fun (out, events) => (out, (q,w) :: events))

theorem certified_reply (oracle : Q → W) (proc : Calls Q W Out) (ws : List W)
    (out : Out) (events : List (Q × W))
    (h : guessed proc ws = some (out,events))
    (valid : ∀ qw ∈ events, oracle qw.1 = qw.2) : genuine oracle proc = out := by
  induction proc generalizing ws out events with
  | done ans =>
    cases ws with
    | nil =>
      simp [guessed] at h
      exact h.1
    | cons _ _ => simp [guessed] at h
  | read q next ih =>
    cases ws with
    | nil => simp [guessed] at h
    | cons w ws =>
      cases interior : guessed (next w) ws with
      | none => simp [guessed, interior] at h
      | some pair =>
        obtain ⟨ans, log⟩ := pair
        simp [guessed, interior] at h
        obtain ⟨rfl,rfl⟩ := h
        have eq : oracle q = w := valid (q,w) (by simp)
        simp only [genuine, eq]
        exact ih w ws ans log interior (fun qw hq => valid qw (by simp [hq]))

theorem authentic_reply_log (oracle : Q → W) (proc : Calls Q W Out) :
    ∃ ws events, guessed proc ws = some (genuine oracle proc, events) ∧
                 ∀ qw ∈ events, oracle qw.1 = qw.2 := by
  induction proc with
  | done ans =>
    exact ⟨[], [], rfl, fun qw h => by simp at h⟩
  | read q next ih =>
    obtain ⟨ws, events, hg, valid⟩ := ih (oracle q)
    refine ⟨oracle q :: ws, (q,oracle q) :: events, ?_, ?_⟩
    · simp [guessed, hg, genuine]
    · intro qw h
      rcases List.mem_cons.mp h with head | tail
      · subst qw
        rfl
      · exact valid qw tail

end DecodingTheInputAndHistory
