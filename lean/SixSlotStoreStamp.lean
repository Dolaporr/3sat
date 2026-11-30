import Std

/-! Mod-8 self-stamp + fixed-marker invariant, sharp four-exception negative
control `[0,7,1,6,2,5,3,4]`, full-word mod-8 projection, and semantic
`editReplay`/`afterOverwrite` lemmas for `L1S2A1B2` (`ALSS` and `ASLS`).
Contributed by Dolaporr (PR #3), kernel-verified with zero `native_decide`. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace SixSlotStoreStamp
abbrev R := Fin 8

inductive Op | plus | minus | reverse deriving DecidableEq, Repr

def update (o : Op) (p x : R) : R :=
  match o with | .plus => p+x | .minus => p-x | .reverse => x-p

def cover (o : Op) (v p : R) : Prop :=
  match o with
  | .plus => p = 0 ∨ p = v ∨ p = v+v ∨ p = (v+v)+(v+v)
  | .minus => p = 0 ∨ p = (0-v)
  | .reverse => p = 0 ∨ p = v ∨ p = (0-v)

def allowed (c v p x : R) : Prop := x = 0 ∨ x = p ∨ (p = c ∧ x = v)
def inv (o : Op) (c v p : R) : Prop := (c ≠ 0 → p = 0) ∧ cover o v p

instance (o : Op) (v p : R) : Decidable (cover o v p) := by
  cases o <;> unfold cover <;> infer_instance
instance (c v p x : R) : Decidable (allowed c v p x) := by
  unfold allowed; infer_instance
instance (o : Op) (c v p : R) : Decidable (inv o c v p) := by
  unfold inv; infer_instance

theorem initial (o : Op) (c v : R) : inv o c v 0 := by
  cases o <;> simp [inv, cover]

theorem closed (o : Op) (c v p x : R) (h : inv o c v p)
    (hx : allowed c v p x) : inv o c v (update o p x) := by
  cases o <;> revert c v p x <;> decide

inductive Reach (o : Op) (c v : R) : R → Prop
  | start : Reach o c v 0
  | step {p x} : Reach o c v p → allowed c v p x → Reach o c v (update o p x)

theorem invariant {o c v p} (h : Reach o c v p) : inv o c v p := by
  induction h with
  | start => exact initial _ _ _
  | step _ hx ih => exact closed _ _ _ _ _ ih hx

theorem missing (o : Op) (v : R) : ∃ r : R, ¬ cover o v r := by
  refine ⟨if cover o v 1 then 3 else 1, ?_⟩
  cases o <;> revert v <;> decide

theorem unread (o : Op) (c v : R) : ∃ r : R, ¬ Reach o c v r := by
  obtain ⟨r, hr⟩ := missing o v
  exact ⟨r, fun h => hr (invariant h).2⟩

-- Minimal four-exception negative control. Every read has a fixed reply.
def fourStep (p : R) : R := (if p.val < 4 then 7 else 0) - p
def walk : Nat → R → List R
  | 0, p => [p]
  | n+1, p => p :: walk n (fourStep p)
theorem fourWalk : walk 7 0 = [0,7,1,6,2,5,3,4] := by decide
theorem fourCovers : ∀ r : R, r ∈ walk 7 0 := by decide

-- Wrap at the full word range before projecting to the three low bits.
theorem project (a Q : Nat) (h : 8 ∣ Q) : a % Q % 8 = a % 8 :=
  Nat.mod_mod_of_dvd _ h

theorem subtractProject (p x Q : Nat) (hx : x ≤ Q) (hQ : 8 ∣ Q) :
    (p + Q - x) % Q % 8 = (p % 8 + 8 - x % 8) % 8 := by
  rw [project _ _ hQ]
  obtain ⟨k, hk⟩ := hQ
  omega

-- Data memory is separate from code. step chooses its next action from the
-- public state, which includes PC, registers and all public metadata.
inductive Action (S W : Type)
  | stop (answer : Bool)
  | jump (next : S)
  | load (address : Nat) (next : W → S)
  | store (address : Nat) (value : W) (next : S)

def put (m : Nat → W) (a : Nat) (v : W) := fun b => if b = a then v else m b

def memoryOK (m : Nat → Nat) (c v : Nat) : Prop :=
  ∀ a, m a % 8 = 0 ∨ m a % 8 = a % 8 ∨ (a % 8 = c % 8 ∧ m a % 8 = v % 8)

theorem baseOK (m : Nat → Nat) (c v) (h : ∀ a, m a % 8 = 0) : memoryOK m c v :=
  fun a => Or.inl (h a)

theorem stampOK {m c v} (h : memoryOK m c v) (a : Nat) :
    memoryOK (put m a a) c v := by
  intro b
  by_cases hb : b = a
  · subst b; simp [put]
  · simpa [put, hb] using h b

theorem markerOK {m c v} (h : memoryOK m c v) : memoryOK (put m c v) c v := by
  intro b
  by_cases hb : b = c
  · subst b; simp [put]
  · simpa [put, hb] using h b

theorem addProject (p x Q : Nat) (h : 8 ∣ Q) :
    (p + x) % Q % 8 = (p % 8 + x % 8) % 8 := by
  rw [project _ _ h, Nat.add_mod]

inductive Ends (step : S → Action S W) : S → (Nat → W) → Bool → Prop
  | halt {s m b} : step s = .stop b → Ends step s m b
  | jump {s m t b} : step s = .jump t → Ends step t m b → Ends step s m b
  | load {s m a f b} : step s = .load a f → Ends step (f (m a)) m b → Ends step s m b
  | store {s m a v t b} : step s = .store a v t →
      Ends step t (put m a v) b → Ends step s m b

-- An execution derivation whose LOADs avoid the edited word.
inductive Avoids (step : S → Action S W) (e : Nat) : S → (Nat → W) → Bool → Prop
  | halt {s m b} : step s = .stop b → Avoids step e s m b
  | jump {s m t b} : step s = .jump t → Avoids step e t m b → Avoids step e s m b
  | load {s m a f b} : step s = .load a f → a ≠ e →
      Avoids step e (f (m a)) m b → Avoids step e s m b
  | store {s m a v t b} : step s = .store a v t →
      Avoids step e t (put m a v) b → Avoids step e s m b

theorem editReplay {step : S → Action S W} {s m e b}
    (run : Avoids step e s m b) {other} (agree : ∀ a, a ≠ e → m a = other a) :
    Ends step s other b := by
  induction run generalizing other with
  | halt hs => exact .halt hs
  | jump hs _ ih => exact .jump hs (ih agree)
  | load hs ha _ ih => exact .load hs (by rw [← agree _ ha]; exact ih agree)
  | store hs _ ih =>
    apply Ends.store hs
    apply ih
    intro a ha
    simp only [put]
    split <;> simp_all

theorem sameAfterWrite {m n : Nat → W} (a : Nat) (v : W)
    (h : ∀ b, b ≠ a → m b = n b) : put m a v = put n a v := by
  funext b
  by_cases hb : b = a
  · simp [put, hb]
  · simp [put, hb, h b hb]

theorem afterOverwrite {step : S → Action S W} {s t : S} {m n : Nat → W}
    {a v b} (hs : step s = .store a v t) (h : ∀ i, i ≠ a → m i = n i)
    (rest : Ends step t (put m a v) b) : Ends step s n b := by
  apply Ends.store hs
  rwa [← sameAfterWrite a v h]

end SixSlotStoreStamp
