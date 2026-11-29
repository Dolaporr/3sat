import Std

namespace ZeroWordAddressLadder

/-- The boundary bit and whether any coordinate (including the boundary) changed. -/
abbrev Message := Bool → Bool → Prop

def Live (p : Message) : Prop :=
  p false false ∧ (p false true ∨ p true true)

def glue (p q : Message) : Message :=
  fun v c => ∃ a b, p v a ∧ q v b ∧ c = (a || b)

/-- Two branches at the same variable use a common boundary bit. -/
theorem glueLive {p q : Message} (hp : Live p) (hq : Live q) : Live (glue p q) := by
  obtain ⟨p₀, p₁⟩ := hp
  obtain ⟨q₀, q₁⟩ := hq
  refine ⟨⟨false,false,p₀,q₀,rfl⟩, ?_⟩
  rcases p₁ with h | h
  · exact Or.inl ⟨true,false,h,q₀,rfl⟩
  rcases q₁ with t | t
  · exact Or.inl ⟨false,true,p₀,t,rfl⟩
  · exact Or.inr ⟨true,true,h,t,rfl⟩

theorem leafLive : Live (fun v c => v = c) := ⟨rfl, Or.inr rfl⟩

def fork (r : Bool → Bool → Bool → Prop) (p q : Message) : Message :=
  fun v c => ∃ x y a b, r v x y ∧ p x a ∧ q y b ∧ c = (v || a || b)

/-- Any three-port factor containing zero and a nonzero tuple propagates a change. -/
theorem forkLive {r : Bool → Bool → Bool → Prop} {p q : Message}
    (hzero : r false false false)
    (halt : ∃ v x y, r v x y ∧ (v || x || y) = true)
    (hp : Live p) (hq : Live q) : Live (fork r p q) := by
  obtain ⟨p₀, p₁⟩ := hp
  obtain ⟨q₀, q₁⟩ := hq
  refine ⟨⟨false,false,false,false,hzero,p₀,q₀,rfl⟩, ?_⟩
  rcases p₁ with h | h
  · exact Or.inl ⟨false,false,true,false,hzero,h,q₀,rfl⟩
  rcases q₁ with t | t
  · exact Or.inl ⟨false,false,false,true,hzero,p₀,t,rfl⟩
  obtain ⟨v,x,y,e,ne⟩ := halt
  have px : p x x := by cases x <;> assumption
  have qy : q y y := by cases y <;> assumption
  have ans : fork r p q v true := ⟨x,y,x,y,e,px,qy,ne.symm⟩
  cases v <;> simp_all

/-- A two-port test also propagates a change when rooted at either port. -/
theorem binaryLive {r : Bool → Bool → Prop} {p : Message}
    (hz : r false false) (ha : ∃ v x, r v x ∧ (v || x) = true) (hp : Live p) :
    Live (fun v c => ∃ x a, r v x ∧ p x a ∧ c = (v || a)) := by
  obtain ⟨p₀,p₁⟩ := hp
  refine ⟨⟨false,false,hz,p₀,rfl⟩, ?_⟩
  rcases p₁ with hidden | sel
  · exact Or.inl ⟨false,true,hz,hidden,rfl⟩
  obtain ⟨v,x,e,ne⟩ := ha
  have px : p x x := by cases x <;> assumption
  have ans : ∃ x a, r v x ∧ p x a ∧ true = (v || a) := ⟨x,x,e,px,ne.symm⟩
  cases v <;> simp_all

/-- Combine the three disjoint instruction charges and the tree allowance. -/
theorem count (m h d load gen test trees steps : Nat)
    (hg : m ≤ h + gen) (hl : m ≤ load) (ht : m ≤ test + trees)
    (hf : trees ≤ m / d) (hs : load + gen + test ≤ steps) :
    3 * m ≤ steps + h + m / d := by omega

end ZeroWordAddressLadder
