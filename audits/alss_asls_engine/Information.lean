import UnaryPalettes
import Std

namespace SixSlotInformation
open LangtonsAntArithRefinement

-- A deterministic observation machine. Branches, comparisons and ALU
-- actions compute their next control/register state without a memory read.
inductive Action (S W : Type)
  | halt (answer : Bool)
  | internal (next : S)
  | load (address : Nat) (next : W → S)
  | store (address : Nat) (value : W) (next : S)

inductive Event (S W : Type)
  | halt (answer : Bool)
  | internal (next : S)
  | load (address : Nat) (value : W) (next : S)
  | store (address : Nat) (value : W) (next : S)

def put (m : Nat → W) (a : Nat) (v : W) := fun b => if b = a then v else m b

def observe (step : S → Action S W) (s : S) (m : Nat → W) :
    Event S W × Option (S × (Nat → W)) :=
  match step s with
  | .halt b => (.halt b, none)
  | .internal t => (.internal t, some (t,m))
  | .load a f => (.load a (m a) (f (m a)), some (f (m a),m))
  | .store a v t => (.store a v t,some (t,put m a v))

def trace (step : S → Action S W) : Nat → S → (Nat → W) → List (Event S W)
  | 0, _, _ => []
  | n+1, s, m =>
    let (e,r) := observe step s m
    e :: (match r with | none => [] | some (t,m') => trace step n t m')

def agrees (a : Nat) (m n : Nat → W) := ∀ i, i ≠ a → m i = n i

theorem overwrite (a : Nat) (v : W) (m n : Nat → W) (h : agrees a m n) :
    put m a v = put n a v := by
  funext i
  by_cases hi : i = a
  · simp [put,hi]
  · simp [put,hi,h _ hi]

-- A certificate is a prefix before the first distinguishing LOAD. It
-- ends at an observed common halt or at a common overwrite of the edit.
inductive Erases (step : S → Action S W) (a : Nat) : S → (Nat → W) → Prop
  | halt {s m b} : step s = .halt b → Erases step a s m
  | kill {s m v t} : step s = .store a v t → Erases step a s m
  | internal {s m t} : step s = .internal t → Erases step a t m → Erases step a s m
  | load {s m i f} : step s = .load i f → i ≠ a →
      Erases step a (f (m i)) m → Erases step a s m
  | otherStore {s m i v t} : step s = .store i v t →
      Erases step a t (put m i v) → Erases step a s m

theorem completeAgreement {step : S → Action S W} {a s m}
    (cert : Erases step a s m) {peer} (h : agrees a m peer) :
    ∀ n, trace step n s m = trace step n s peer := by
  induction cert generalizing peer with
  | halt hs =>
    intro n
    cases n <;> simp [trace,observe,hs]
  | kill hs =>
    intro n
    cases n
    · rfl
    · simp [trace,observe,hs,overwrite _ _ _ _ h]
  | internal hs _ ih =>
    intro n
    cases n
    · rfl
    · simp [trace,observe,hs,ih h]
  | load hs ha _ ih =>
    intro n
    cases n
    · rfl
    · simp [trace,observe,hs,← h _ ha,ih h]
  | @otherStore s m i v t hs _ ih =>
    intro n
    cases n
    · rfl
    · have hp : agrees a (put m i v) (put peer i v) := by
        intro j hi
        unfold put
        split
        · rfl
        · exact h j hi
      simp [trace,observe,hs,ih hp]

/-- A complete c/p state is fixed once its cursor is c+delta, its
    raw register is c, and both relevant cells hold the stamped values. -/
theorem markerFixed (ord : DualOrder) (m : Nat → Nat) (c p : Nat)
    (f : Nat → Nat) (hf : f c = p) (hp : m p = c) (hc : m c = p) :
    stepDual ord .c .p c (fun _ x => f x) ⟨m,p,c⟩ = ⟨m,p,c⟩ := by
  have wp : memWrite m p c = m := by
    funext a
    by_cases h : a=p
    · subst a; simp [memWrite,hp]
    · simp [memWrite,h]
  have wc : memWrite m c p = m := by
    funext a
    by_cases h : a=c
    · subst a; simp [memWrite,hc]
    · simp [memWrite,h]
  cases ord <;> simp [stepDual,evalTok,hp,hf,wp,wc]

theorem markerLasso (ord : DualOrder) (m : Nat → Nat) (c p : Nat)
    (f : Nat → Nat) (hf : f c = p) (hp : m p = c) (hc : m c = p) :
    ∀ n, runDual ord .c .p c (fun _ x => f x) n ⟨m,p,c⟩ = ⟨m,p,c⟩ := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change runDual ord .c .p c (fun _ x => f x) n
      (stepDual ord .c .p c (fun _ x => f x) ⟨m,p,c⟩) = _
    rw [markerFixed ord m c p f hf hp hc,ih]

theorem rawLastEqual (m : Nat → Nat) (p x c : Nat) (f : Nat → Nat) :
    stepDual .alssPX .p .c c (fun _ y => f y) ⟨m,p,x⟩ =
    stepDual .aslsLSAS .p .c c (fun _ y => f y) ⟨m,p,x⟩ := by rfl

def reads (order : DualOrder) (c : Nat) (f : Nat → Nat) :
    Nat → DualState → List (Nat × Nat)
  | 0, _ => []
  | n+1, s => (s.p,s.M s.p) :: reads order c f n (stepDual order .p .c c (fun _ x => f x) s)

-- a = H-k, b = Q-k and d = Q-2k in the native construction below.
theorem overwritePrefix (m : Nat → Nat) (f : Nat → Nat) (c a H d b : Nat)
    (hc : 0 < c) (hca : c < a) (haH : a < H) (hHd : H < d) (hdb : d < b)
    (hzero : m 0 = H) (ha : m a = 0) (hd : m d = 0) (hb : m b = 0)
    (fH : f H = a) (f0 : f 0 = b) (fb : f b = d) :
    reads .alssPX c f 6 ⟨m,0,0⟩ =
      [(0,H),(a,0),(b,0),(b,b),(d,0),(b,c)] ∧
    (runDual .alssPX .p .c c (fun _ x => f x) 6 ⟨m,0,0⟩).M c = c := by
  have ne0 : 0 ≠ c := by omega
  have ne1 : c ≠ 0 := by omega
  have ne2 : 0 ≠ a := by omega
  have ne3 : a ≠ 0 := by omega
  have ne4 : 0 ≠ H := by omega
  have ne5 : H ≠ 0 := by omega
  have ne6 : 0 ≠ d := by omega
  have ne7 : d ≠ 0 := by omega
  have ne8 : 0 ≠ b := by omega
  have ne9 : b ≠ 0 := by omega
  have ne10 : c ≠ a := by omega
  have ne11 : a ≠ c := by omega
  have ne12 : c ≠ H := by omega
  have ne13 : H ≠ c := by omega
  have ne14 : c ≠ d := by omega
  have ne15 : d ≠ c := by omega
  have ne16 : c ≠ b := by omega
  have ne17 : b ≠ c := by omega
  have ne18 : a ≠ H := by omega
  have ne19 : H ≠ a := by omega
  have ne20 : a ≠ d := by omega
  have ne21 : d ≠ a := by omega
  have ne22 : a ≠ b := by omega
  have ne23 : b ≠ a := by omega
  have ne24 : H ≠ d := by omega
  have ne25 : d ≠ H := by omega
  have ne26 : H ≠ b := by omega
  have ne27 : b ≠ H := by omega
  have ne28 : d ≠ b := by omega
  have ne29 : b ≠ d := by omega
  constructor <;>
    simp [reads,runDual,stepDual,evalTok,memWrite,hzero,ha,hd,hb,fH,f0,fb,
      ne0,ne1,ne2,ne3,ne4,ne5,ne6,ne7,ne8,ne9,ne10,ne11,ne12,ne13,ne14,ne15,ne16,ne17,ne18,ne19,ne20,ne21,ne22,ne23,ne24,ne25,ne26,ne27,ne28,ne29]

inductive Origin (H visited : Nat → Prop) (c : Nat) : Nat → Prop
  | original {v} : H v → Origin H visited c v
  | self {v} : visited v → Origin H visited c v
  | marker : Origin H visited c c
  | zero : Origin H visited c 0

theorem rawOverwriteSupport {H visited : Nat → Prop} {c v : Nat}
    (origin : Origin H visited c v) (fresh : ¬visited v) :
    H v ∨ v = c ∨ v = 0 := by
  cases origin with
  | original h => exact .inl h
  | self h => exact False.elim (fresh h)
  | marker => exact .inr (.inl rfl)
  | zero => exact .inr (.inr rfl)

theorem reverseAligned (order : DualOrder) (vp vx : Tok) (d q c : Nat)
    (hd : d ∣ q) (hq : 0 < q) (hc : c%d = 0) (m : Nat → Nat)
    (hm : ∀ a, m a%d = 0) (n : Nat) :
    (runDual order vp vx c (fun p x => subMod q x p) n ⟨m,0,0⟩).p%d = 0 :=
  (dual_pred_run order vp vx c (fun p x => subMod q x p) (fun a => a%d=0)
    hc (fun p x hp hx => SixSlotAddSub.alignedUpdate .minus d q x p hd hq hx hp)
    n ⟨m,0,0⟩ hm (Nat.zero_mod _) (Nat.zero_mod _)).2.1

#print axioms reverseAligned
#print axioms rawOverwriteSupport
#print axioms overwritePrefix
#print axioms completeAgreement
#print axioms overwrite
#print axioms markerLasso
end SixSlotInformation
