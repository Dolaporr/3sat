import Std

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

-- Every concrete order embeds: STORE addresses and instruction interleaving
-- are unrestricted here. Writes are exactly marker values or cursor copies.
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

#print axioms closed
#print axioms unread
end SixSlotSingleMarkerMul
