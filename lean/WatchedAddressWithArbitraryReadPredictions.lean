import Std

namespace WatchedAddressWithArbitraryReadPredictions

inductive Event (C : Type) where
  | step (next : C)
  | store (address value : Nat) (next : C)
  | load (address : Nat) (next : Nat → C)

abbrev Memory := Nat → Nat

def write (m : Memory) (a v : Nat) : Memory :=
  fun b => if a = b then v else m b

def actual {C : Type} (event : C → Event C) : Nat → C → Memory → C
  | 0, c, _ => c
  | n+1, c, m =>
    match event c with
    | .step d => actual event n d m
    | .store a v d => actual event n d (write m a v)
    | .load a next => actual event n (next (m a)) m

def generated {C : Type} (event : C → Event C) (reply : C → Nat → Nat) : Nat → C → C
  | 0, c => c
  | n+1, c =>
    match event c with
    | .step d | .store _ _ d => generated event reply n d
    | .load a next => generated event reply n (next (reply c a))

/-- The controller is updated using its proposed replies throughout.
The observer keeps only the simulated value at one address. -/
def passes {C : Type} (event : C → Event C) (reply : C → Nat → Nat) (watched : Nat) :
    Nat → C → Nat → Prop
  | 0, _, _ => True
  | n+1, c, val =>
    match event c with
    | .step d => passes event reply watched n d val
    | .store a v d => passes event reply watched n d (if a = watched then v else val)
    | .load a next =>
      (a = watched → reply c a = val) ∧
        passes event reply watched n (next (reply c a)) val

theorem exact_if_all_addresses_pass {C : Type} (event : C → Event C) (reply : C → Nat → Nat)
    (n : Nat) (c : C) (m : Memory)
    (ok : ∀ a, passes event reply a n c (m a)) :
    generated event reply n c = actual event n c m := by
  induction n generalizing c m with
  | zero => rfl
  | succ n ih =>
    cases eqn : event c with
    | step d =>
      simp only [generated, actual, eqn]
      exact ih d m (fun a => by simpa [passes, eqn] using ok a)
    | store b v d =>
      simp only [generated, actual, eqn]
      exact ih d (write m b v) (fun a => by simpa [passes, eqn, write] using ok a)
    | load b next =>
      have hb : reply c b = m b := ((by simpa [passes, eqn] using ok b) :
        reply c b = m b ∧ passes event reply b n (next (reply c b)) (m b)).1
      have tail (a : Nat) : passes event reply a n (next (reply c b)) (m a) := by
        have h := ok a
        simp only [passes, eqn] at h
        exact h.2
      simp only [generated, actual, eqn]
      rw [← hb]
      exact ih _ _ tail

/-- An arbitrary, adaptive proposed oracle bit may be checked after a replay
by challenging one chronological position. The true bit can depend on all
previous replies, through c. -/
def replayBits {C : Type} (next : C → Bool → C) : List Bool → C → C
  | [], c => c
  | b :: rest, c => replayBits next rest (next c b)

def everyBit {C : Type} (next : C → Bool → C) (truth : C → Bool) : List Bool → C → Prop
  | [], _ => True
  | b :: rest, c => b = truth c ∧ everyBit next truth rest (next c b)

def trueBits {C : Type} (next : C → Bool → C) (truth : C → Bool) : Nat → C → C
  | 0, c => c
  | n+1, c => trueBits next truth n (next c (truth c))

theorem checked_bits_force_replay {C : Type} (next : C → Bool → C) (truth : C → Bool)
    (bs : List Bool) (c : C) (valid : everyBit next truth bs c) :
    replayBits next bs c = trueBits next truth bs.length c := by
  induction bs generalizing c with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨hb, hr⟩ := valid
    simpa [replayBits, trueBits, ← hb] using ih (next c b) hr

end WatchedAddressWithArbitraryReadPredictions
