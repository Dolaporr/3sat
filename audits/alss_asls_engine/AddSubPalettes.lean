import ZeroReset

namespace SixSlotAddSub
open LangtonsAntArithRefinement SixSlotZeroReset

inductive Rule | plus | minus

def update (r : Rule) (q p x : Nat) : Nat :=
  match r with
  | .plus => (p+x)%q
  | .minus => subMod q p x

def updateLow (r : Rule) (p x : R) : R :=
  match r with | .plus => p+x | .minus => p-x

theorem projection (r : Rule) (q p x : Nat) (hq : 8 ∣ q) (hpos : 0 < q) :
    low (update r q p x) = updateLow r (low p) (low x) := by
  cases r
  · apply Fin.ext
    change (p+x)%q%8 = (p%8+x%8)%8
    rw [Nat.mod_mod_of_dvd _ hq, Nat.add_mod]
  · exact subLow q p x hq hpos

def palette (r : Rule) (c p : R) : Prop :=
  match r with
  | .plus => p = 0 ∨ p = c ∨ p = c+c ∨ p = (c+c)+(c+c)
  | .minus => p = 0 ∨ p = 0-c

instance (r : Rule) (c p : R) : Decidable (palette r c p) := by
  cases r <;> unfold palette <;> infer_instance

theorem base (r : Rule) (c : R) : palette r c 0 := by cases r <;> exact .inl rfl

theorem cursor (r : Rule) (c p : R) :
    palette r c p →
      palette r c (updateLow r p 0) ∧
      palette r c (updateLow r p p) ∧
      ((p = 0 ∨ p = c) → palette r c (updateLow r p c)) := by
  cases r <;> revert c p <;> decide

theorem missing (r : Rule) (c : R) : ∃ a : R, ¬ palette r c a := by
  refine ⟨if palette r c 1 then 3 else 1, ?_⟩
  cases r <;> revert c <;> decide

theorem ownWins (m : Nat → Nat) (p c : Nat) :
    stamp false m p p c = memWrite m p p := by
  funext a
  by_cases h : a = p <;> simp [stamp,memWrite,h]

theorem preserve (r : Rule) (q c : Nat) (hq : 8 ∣ q) (hpos : 0 < q)
    (s : DualState) (hp : palette r (low c) (low s.p)) (hm : source c s.M) :
    let t := stepDual .alssXP .p .c c (update r q) s
    palette r (low c) (low t.p) ∧ source c t.M := by
  change palette r (low c) (low (update r q s.p (s.M s.p))) ∧
    source c (stamp false s.M s.p (s.M s.p) c)
  rw [projection r q _ _ hq hpos]
  rcases hm s.p with hz | hself | ⟨hc,ha⟩
  · rw [hz]
    exact ⟨(cursor _ _ _ hp).1,sourceNext false _ _ _ _ hm (.inl hz)⟩
  · rw [hself,ownWins]
    refine ⟨(cursor _ _ _ hp).2.1,?_⟩
    intro a
    by_cases h : a = s.p
    · subst a
      exact .inr (.inl (by simp [memWrite]))
    · simpa [memWrite,h] using hm a
  · rw [hc]
    exact ⟨(cursor _ _ _ hp).2.2 ha,sourceNext false _ _ _ _ hm (.inr rfl)⟩

theorem iteratePalette (r : Rule) (q c : Nat) (hq : 8 ∣ q) (hpos : 0 < q)
    (n : Nat) (s : DualState) (hp : palette r (low c) (low s.p))
    (hm : source c s.M) :
    palette r (low c) (low (runDual .alssXP .p .c c (update r q) n s).p) := by
  induction n generalizing s with
  | zero => exact hp
  | succ n ih =>
    have h := preserve r q c hq hpos s hp hm
    exact ih _ h.1 h.2

theorem cursorLastMiss (r : Rule) (q c : Nat) (hq : 8 ∣ q) (hpos : 0 < q)
    (m : Nat → Nat) (hm : source c m) :
    ∃ a : R, ∀ n, low (runDual .alssXP .p .c c (update r q) n ⟨m,0,0⟩).p ≠ a := by
  obtain ⟨a,ha⟩ := missing r (low c)
  refine ⟨a,fun n h => ha ?_⟩
  rw [← h]
  exact iteratePalette r q c hq hpos n ⟨m,0,0⟩ (base r _) hm

theorem alignedUpdate (r : Rule) (d q p x : Nat) (hd : d ∣ q)
    (hq : 0 < q) (hp : p % d = 0) (hx : x % d = 0) :
    update r q p x % d = 0 := by
  cases r
  · change (p+x)%q%d = 0
    rw [Nat.mod_mod_of_dvd _ hd,Nat.add_mod,hp,hx]
    simp
  · change (p%q+q-x%q)%q%d = 0
    rw [Nat.mod_mod_of_dvd _ hd]
    have hpp := (Nat.mod_mod_of_dvd p hd).trans hp
    have hxx := (Nat.mod_mod_of_dvd x hd).trans hx
    have hlt := Nat.mod_lt x hq
    have hsum : (p % q + q) % d = 0 := by
      rw [Nat.add_mod,hpp,Nat.mod_eq_zero_of_dvd hd]
      simp
    have hsplit := Nat.add_mod (p % q + q - x % q) (x % q) d
    have he : p % q + q - x % q + x % q = p % q + q := by omega
    rw [he,hsum,hxx,Nat.add_zero,Nat.mod_mod] at hsplit
    exact hsplit.symm

theorem alignedMarker (r : Rule) (order : DualOrder) (vp vx : Tok)
    (d q c : Nat) (hd : d ∣ q) (hq : 0 < q) (hc : c%d = 0)
    (m : Nat → Nat) (hm : ∀ a, m a % d = 0) (n : Nat) :
    (runDual order vp vx c (update r q) n ⟨m,0,0⟩).p % d = 0 :=
  (dual_pred_run order vp vx c (update r q) (fun a => a % d = 0) hc
    (fun p x => alignedUpdate r d q p x hd hq) n ⟨m,0,0⟩ hm
    (Nat.zero_mod _) (Nat.zero_mod _)).2.1

#print axioms cursorLastMiss
#print axioms alignedMarker
end SixSlotAddSub
