import Std

/-! Mod-8 exclusion for the 12 single-marker multiplication tuples in `L1S2A1B2`
(`ALSS` and `ASLS` with `p ← k * x mod Q`, one store copying `p`, and one store
writing an independent fixed marker `v`).
Contributed by Dolaporr (PR #3), kernel-verified with zero `native_decide` or
external shell bridges. -/
namespace SixSlotSingleMarkerMul
abbrev R := Fin 8

def low (a : Nat) : R := ⟨a % 8, Nat.mod_lt _ (by decide)⟩
def good (k v a : R) := a = 0 ∨ a = v ∨ a = k*v ∨ a = k*(k*v)
instance (k v a : R) : Decidable (good k v a) := by unfold good; infer_instance

theorem closed : ∀ k v a : R, good k v a → good k v (k*a) := by decide

theorem missing (k v : R) : ∃ a : R, ¬ good k v a := by
  refine ⟨if ¬good k v 1 then 1 else if ¬good k v 2 then 2 else
    if ¬good k v 3 then 3 else if ¬good k v 4 then 4 else 5, ?_⟩
  revert k v; decide

theorem mulLow (k x Q : Nat) (h : 8 ∣ Q) :
    low ((k*x)%Q) = low k * low x := by
  apply Fin.ext
  change (k*x)%Q%8 = (k%8*(x%8))%8
  rw [Nat.mod_mod_of_dvd _ h, Nat.mul_mod]

structure State where
  p : Nat
  x : Nat
  mem : Nat → Nat

/-- Every concrete order embeds: STORE addresses and instruction interleaving
are unrestricted here. Writes are exactly marker values or cursor copies. -/
inductive Step (Q k v : Nat) : State → State → Prop
  | load (s) : Step Q k v s {s with x := s.mem s.p}
  | multiply (s) : Step Q k v s {s with p := (k*s.x)%Q}
  | write (s : State) (addr value) : (value = v ∨ value = s.p) →
      Step Q k v s {s with mem := fun b => if b = addr then value else s.mem b}
  | branch (s) : Step Q k v s s

def Safe (k v : Nat) (s : State) :=
  good (low k) (low v) (low s.p) ∧ good (low k) (low v) (low s.x) ∧
  ∀ b, good (low k) (low v) (low (s.mem b))

theorem init (k v : Nat) (m : Nat → Nat) (hm : ∀ b, m b % 8 = 0) :
    Safe k v ⟨0,0,m⟩ := by
  refine ⟨Or.inl rfl, Or.inl rfl, fun b => Or.inl ?_⟩
  exact Fin.ext (hm b)

theorem preserve {k v Q : Nat} {s t} (hQ : 8 ∣ Q) (h : Safe k v s)
    (st : Step Q k v s t) : Safe k v t := by
  obtain ⟨hp,hx,hm⟩ := h
  cases st with
  | load => exact ⟨hp,hm _,hm⟩
  | multiply =>
    refine ⟨?_,hx,hm⟩
    change good _ _ (low ((k * _) % Q))
    rw [mulLow _ _ _ hQ]
    exact closed _ _ _ hx
  | write a val hv =>
    refine ⟨hp,hx,fun b => ?_⟩
    change good _ _ (low (if b = a then val else _))
    split
    · rcases hv with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact hp
    · exact hm b
  | branch => exact ⟨hp,hx,hm⟩

inductive Steps (Q k v : Nat) (s : State) : State → Prop
  | start : Steps Q k v s s
  | next {t r} : Steps Q k v s t → Step Q k v t r → Steps Q k v s r

theorem unread (k v Q : Nat) (hQ : 8 ∣ Q) (m : Nat → Nat) (hm : ∀ b, m b % 8 = 0) :
    ∃ r : R, ∀ t, Steps Q k v ⟨0,0,m⟩ t → low t.p ≠ r := by
  obtain ⟨r,hr⟩ := missing (low k) (low v)
  refine ⟨r, fun t path => ?_⟩
  have safe : Safe k v t := by
    induction path with
    | start => exact init k v m hm
    | next _ step ih => exact preserve hQ ih step
  intro he
  exact hr (he ▸ safe.1)

/-- Self-contained bridge covering all four `L1S2A1B2` turn schedules
(`alssPX`, `alssXP`, `aslsPre`, `aslsPost`) with independent multiplier `k`
and fixed store marker `v`. -/
inductive TurnOrder | alssPX | alssXP | aslsPre | aslsPost deriving DecidableEq
inductive StoreTok | tokP | tokX | tokC deriving DecidableEq

def evalTok (v : Nat) (s : State) : StoreTok → Nat
  | .tokP => s.p
  | .tokX => s.x
  | .tokC => v

def writeMem (m : Nat → Nat) (a val : Nat) : Nat → Nat :=
  fun b => if b = a then val else m b

def turnStep (Q k v : Nat) (ord : TurnOrder) (vp vx : StoreTok) (s : State) : State :=
  let s1 : State := { s with x := s.mem s.p }
  match ord with
  | .alssPX =>
    let s2 := { s1 with mem := writeMem s1.mem s1.p (evalTok v s1 vp) }
    let s3 := { s2 with mem := writeMem s2.mem s2.x (evalTok v s2 vx) }
    { s3 with p := (k * s3.x) % Q }
  | .alssXP =>
    let s2 := { s1 with mem := writeMem s1.mem s1.x (evalTok v s1 vx) }
    let s3 := { s2 with mem := writeMem s2.mem s2.p (evalTok v s2 vp) }
    { s3 with p := (k * s3.x) % Q }
  | .aslsPre =>
    let s2 := { s1 with mem := writeMem s1.mem s1.p (evalTok v s1 vp) }
    let s3 := { s2 with p := (k * s2.x) % Q }
    { s3 with mem := writeMem s3.mem s3.x (evalTok v s3 vx) }
  | .aslsPost =>
    let s2 := { s1 with p := (k * s1.x) % Q }
    let s3 := { s2 with mem := writeMem s2.mem s2.x (evalTok v s2 vx) }
    { s3 with mem := writeMem s3.mem s3.p (evalTok v s3 vp) }

def runTurns (Q k v : Nat) (ord : TurnOrder) (vp vx : StoreTok) : Nat → State → State
  | 0, s => s
  | n + 1, s => runTurns Q k v ord vp vx n (turnStep Q k v ord vp vx s)

theorem safe_write_tok {k v : Nat} {s : State} (hs : Safe k v s) (a : Nat) (tok : StoreTok) :
    Safe k v { s with mem := writeMem s.mem a (evalTok v s tok) } := by
  obtain ⟨hp, hx, hm⟩ := hs
  refine ⟨hp, hx, fun b => ?_⟩
  change good _ _ (low (if b = a then evalTok v s tok else s.mem b))
  split
  · cases tok with
    | tokP => exact hp
    | tokX => exact hx
    | tokC => exact Or.inr (Or.inl rfl)
  · exact hm b

theorem safe_mul_p {Q k v : Nat} (hQ : 8 ∣ Q) {s : State} (hs : Safe k v s) :
    Safe k v { s with p := (k * s.x) % Q } := by
  refine ⟨?_, hs.2.1, hs.2.2⟩
  change good _ _ (low ((k * s.x) % Q))
  rw [mulLow _ _ _ hQ]
  exact closed _ _ _ hs.2.1

theorem safe_turnStep {Q k v : Nat} (hQ : 8 ∣ Q) (ord : TurnOrder) (vp vx : StoreTok)
    {s : State} (hs : Safe k v s) : Safe k v (turnStep Q k v ord vp vx s) := by
  dsimp only [turnStep]
  have h1 : Safe k v { s with x := s.mem s.p } := ⟨hs.1, hs.2.2 s.p, hs.2.2⟩
  cases ord with
  | alssPX =>
    exact safe_mul_p hQ (safe_write_tok (safe_write_tok h1 _ vp) _ vx)
  | alssXP =>
    exact safe_mul_p hQ (safe_write_tok (safe_write_tok h1 _ vx) _ vp)
  | aslsPre =>
    exact safe_write_tok (safe_mul_p hQ (safe_write_tok h1 _ vp)) _ vx
  | aslsPost =>
    exact safe_write_tok (safe_write_tok (safe_mul_p hQ h1) _ vx) _ vp

theorem unread_all_turns (ord : TurnOrder) (vp vx : StoreTok) (Q k v : Nat)
    (hQ : 8 ∣ Q) (m : Nat → Nat) (hm : ∀ a, m a % 8 = 0) :
    ∃ r : R, ∀ n, low (runTurns Q k v ord vp vx n ⟨0, 0, m⟩).p ≠ r := by
  obtain ⟨r, hr⟩ := missing (low k) (low v)
  refine ⟨r, fun n he => ?_⟩
  have hsafe : ∀ t s, Safe k v s → Safe k v (runTurns Q k v ord vp vx t s) := by
    intro t
    induction t with
    | zero => intro s hs; exact hs
    | succ t ih => intro s hs; exact ih _ (safe_turnStep hQ ord vp vx hs)
  exact hr (he ▸ (hsafe n ⟨0, 0, m⟩ (init k v m hm)).1)

end SixSlotSingleMarkerMul
