import LangtonsAntArithRefinement
import Std

namespace SixSlotZeroReset
open LangtonsAntArithRefinement

abbrev R := Fin 8
def low (v : Nat) : R := ⟨v % 8, Nat.mod_lt _ (by decide)⟩
def allowed (c p : R) := p = 0 ∨ p = c ∨ p = 0-c
def source (c : Nat) (m : Nat → Nat) :=
  ∀ a, low (m a) = 0 ∨ m a = a ∨ (m a = c ∧ (low a = 0 ∨ low a = low c))
def stable (c : Nat) (m : Nat → Nat) := m 0 = 0 ∨ m 0 = c
def sink (c : Nat) (m : Nat → Nat) (p : Nat) :=
  stable c m ∧ (p = 0 ∨ (p = c ∧ m c = c))
def safe (c : Nat) (m : Nat → Nat) (p : Nat) :=
  (allowed (low c) (low p) ∧ stable c m ∧ source c m) ∨ sink c m p

def stamp (last : Bool) (m : Nat → Nat) (p x c : Nat) :=
  if last then memWrite (memWrite m p p) x c else memWrite (memWrite m x c) p p

theorem readAfter (last : Bool) (m : Nat → Nat) (p x c a : Nat) :
    stamp last m p x c a = (if a = x ∧ (last = true ∨ a ≠ p) then c
      else if a = p then p else m a) := by
  cases last <;> by_cases ha : a = x <;> by_cases hb : a = p <;>
    simp_all [stamp, memWrite]

theorem stableNext (last : Bool) (m : Nat → Nat) (p x c : Nat)
    (h : p = 0 ∨ stable c m) : stable c (stamp last m p x c) := by
  unfold stable
  rw [readAfter]
  split
  · exact Or.inr rfl
  · split
    · rename_i hp
      exact Or.inl hp.symm
    · rename_i hp
      rcases h with he | he
      · exact False.elim (hp he.symm)
      · exact he

theorem sourceNext (last : Bool) (m : Nat → Nat) (p x c : Nat)
    (h : source c m) (hx : low x = 0 ∨ low x = low c) :
    source c (stamp last m p x c) := by
  intro a
  rw [readAfter]
  split
  · rename_i ha
    exact Or.inr (Or.inr ⟨rfl, ha.1 ▸ hx⟩)
  · split
    · rename_i ha
      exact Or.inr (Or.inl ha.symm)
    · exact h a

theorem subLow (q x p : Nat) (hq : 8 ∣ q) (hpos : 0 < q) :
    low (subMod q x p) = low x - low p := by
  apply Fin.ext
  simp only [low, Fin.sub_def]
  change (x%q+q-p%q)%q%8 = (8-p%8+x%8)%8
  rw [Nat.mod_mod_of_dvd _ hq]
  have h1 := Nat.mod_mod_of_dvd x hq
  have h2 := Nat.mod_mod_of_dvd p hq
  have h3 := Nat.mod_lt p hpos
  obtain ⟨k,hk⟩ := hq
  omega

theorem subSelf (q p : Nat) : subMod q p p = 0 := by
  unfold subMod
  have h : p % q + q - p % q = q := by omega
  rw [h, Nat.mod_self]

theorem resetIff (q x p : Nat) (hq : 0 < q) (hx : x < q) (hp : p < q) :
    subMod q x p = 0 ↔ x = p := by
  constructor
  · intro h
    unfold subMod at h
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hp] at h
    by_cases hxp : p ≤ x
    · have he : x + q - p = (x-p)+q := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : x-p < q)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega : x+q-p < q)] at h
      omega
  · intro h
    rw [h,subSelf]

theorem alignedSource (c : Nat) (m : Nat → Nat) (hm : ∀ a, m a % 8 = 0) :
    source c m := fun a => .inl (Fin.ext (hm a))

theorem prefixSource (c v : Nat) (m : Nat → Nat) (hv : v = 0 ∨ v = c)
    (hm : source c m) : source c (memWrite m 0 v) := by
  intro a
  by_cases ha : a = 0
  · subst a
    rcases hv with rfl | rfl
    · exact .inl (by simp [memWrite]; rfl)
    · exact .inr (.inr ⟨by simp [memWrite],.inl rfl⟩)
  · simpa [memWrite,ha] using hm a

instance (c p : R) : Decidable (allowed c p) := by unfold allowed; infer_instance

theorem cursorClosed : ∀ (c p : R), allowed c p →
    allowed c (0-p) ∧ ((p = 0 ∨ p = c) → allowed c (c-p)) := by decide

theorem advanceBasic (last : Bool) (q c p : Nat) (m : Nat → Nat)
    (hq : 8 ∣ q) (hpos : 0 < q) (hp : allowed (low c) (low p))
    (hz : p = 0 ∨ stable c m) (hm : source c m) :
    safe c (stamp last m p (m p) c) (subMod q (m p) p) := by
  have hs := stableNext last m p (m p) c hz
  rcases hm p with h | h | ⟨h,ha⟩
  · apply Or.inl
    refine ⟨?_,hs,sourceNext last m p _ c hm (.inl h)⟩
    rw [subLow q _ _ hq hpos,h]
    exact (cursorClosed _ _ hp).1
  · rw [h,subSelf]
    exact Or.inr ⟨by simpa [h] using hs,.inl rfl⟩
  · apply Or.inl
    refine ⟨?_,hs,sourceNext last m p _ c hm (.inr (congrArg low h))⟩
    rw [subLow q _ _ hq hpos,h]
    exact (cursorClosed _ _ hp).2 ha

theorem advanceSink (last : Bool) (q c p : Nat) (m : Nat → Nat)
    (hc : c < q) (h : sink c m p) :
    sink c (stamp last m p (m p) c) (subMod q (m p) p) := by
  obtain ⟨hm,hp⟩ := h
  refine ⟨stableNext last m p _ c (.inr hm),?_⟩
  rcases hp with rfl | ⟨rfl,hr⟩
  · rcases hm with h0 | h0
    · left
      rw [h0,subSelf]
    · right
      rw [h0]
      constructor
      · simp only [subMod, Nat.zero_mod, Nat.sub_zero]
        rw [Nat.add_mod_right, Nat.mod_mod, Nat.mod_eq_of_lt hc]
      · rw [readAfter]
        by_cases hz : c = 0 <;> simp [hz]
  · left
    rw [hr,subSelf]

theorem advanceSafe (last : Bool) (q c p : Nat) (m : Nat → Nat)
    (hq : 8 ∣ q) (hc : c < q) (h : safe c m p) :
    safe c (stamp last m p (m p) c) (subMod q (m p) p) := by
  rcases h with ⟨hp,hz,hm⟩ | hs
  · exact advanceBasic last q c p m hq (by omega) hp (.inr hz) hm
  · exact Or.inr (advanceSink last q c p m hc hs)

theorem safeAllowed {c p : Nat} {m : Nat → Nat} (h : safe c m p) :
    allowed (low c) (low p) := by
  rcases h with ⟨hp,_,_⟩ | ⟨_,rfl | ⟨rfl,_⟩⟩
  · exact hp
  · exact .inl rfl
  · exact .inr (.inl rfl)

def atLoad (order : DualOrder) (c : Nat) (s : DualState) :=
  match order with
  | .aslsSLSA => memWrite s.M s.x c
  | _ => s.M

def rawLast (order : DualOrder) : Bool :=
  match order with | .alssXP => false | _ => true

theorem cutStep (order : DualOrder) (q c : Nat) (s : DualState) :
    let t := stepDual order .p .c c (fun p x => subMod q x p) s
    t.p = subMod q (atLoad order c s s.p) s.p ∧
    atLoad order c t = stamp (rawLast order) (atLoad order c s) s.p
      (atLoad order c s s.p) c := by
  cases order <;> (constructor <;> rfl)

theorem runFromSafe (ord : DualOrder) (q c : Nat) (hq : 8 ∣ q) (hc : c < q)
    (n : Nat) (s : DualState) (hs : safe c (atLoad ord c s) s.p) :
    let t := runDual ord .p .c c (fun p x => subMod q x p) n s
    safe c (atLoad ord c t) t.p := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    apply ih
    obtain ⟨hp,hm⟩ := cutStep ord q c s
    rw [hp,hm]
    exact advanceSafe _ _ _ _ _ hq hc hs

/-- Starts at the first LOAD for the LOAD-first conventions, and immediately
    before the initial raw STORE for SLSA. The first memory may already have
    address zero overwritten by a legal partial entry. -/
theorem allRunDual (ord : DualOrder) (q c : Nat) (hq : 8 ∣ q) (hc : c < q)
    (m : Nat → Nat) (hm : source c m) (n : Nat) :
    allowed (low c) (low (runDual ord .p .c c (fun p x => subMod q x p)
      n ⟨m,0,0⟩).p) := by
  have hinitial : source c (atLoad ord c ⟨m,0,0⟩) := by
    cases ord
    · exact hm
    · exact hm
    · intro a
      change low (memWrite m 0 c a) = 0 ∨ memWrite m 0 c a = a ∨
        (memWrite m 0 c a = c ∧ (low a = 0 ∨ low a = low c))
      by_cases ha : a = 0
      · subst a
        exact .inr (.inr ⟨by simp [memWrite],.inl rfl⟩)
      · simpa [memWrite,ha] using hm a
    · exact hm
  cases n with
  | zero => exact .inl rfl
  | succ n =>
    change allowed (low c) (low (runDual ord .p .c c (fun p x => subMod q x p)
      n (stepDual ord .p .c c (fun p x => subMod q x p) ⟨m,0,0⟩)).p)
    apply safeAllowed
    apply runFromSafe ord q c hq hc
    obtain ⟨hp,hm'⟩ := cutStep ord q c ⟨m,0,0⟩
    rw [hp,hm']
    exact advanceBasic _ _ _ _ _ hq (by omega) (.inl rfl) (.inl rfl) hinitial

theorem resetEntersSink (last : Bool) (q c p : Nat) (m : Nat → Nat)
    (hm : p = 0 ∨ stable c m) (hx : m p = p) :
    sink c (stamp last m p (m p) c) (subMod q (m p) p) := by
  constructor
  · exact stableNext last m p _ c hm
  · left
    rw [hx,subSelf]

theorem absent (c : R) : ∃ r : R, ¬ allowed c r := by
  refine ⟨if allowed c 1 then if allowed c 2 then 3 else 2 else 1, ?_⟩
  revert c
  decide

theorem fixedMiss (order : DualOrder) (q c : Nat) (hq : 8 ∣ q) (hc : c < q)
    (m : Nat → Nat) (hm : source c m) :
    ∃ r : R, ∀ n, low (runDual order .p .c c (fun p x => subMod q x p)
      n ⟨m,0,0⟩).p ≠ r := by
  obtain ⟨r,hr⟩ := absent (low c)
  refine ⟨r,fun n h => hr ?_⟩
  rw [← h]
  exact allRunDual order q c hq hc m hm n

#print axioms resetIff
#print axioms prefixSource
#print axioms fixedMiss
#print axioms resetEntersSink
#print axioms allRunDual
#print axioms advanceSink
end SixSlotZeroReset
