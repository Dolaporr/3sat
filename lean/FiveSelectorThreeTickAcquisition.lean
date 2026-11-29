import OneMoreWordWithoutAnExtraTick

namespace FiveSelectorNativeTree
open OneMoreWordWithoutAnExtraTick

abbrev Lane := Fin 5
abbrev Byte := Fin 256
abbrev Val := Lane → Nat

def lane (v : Col) (i : Lane) : Nat :=
  match i.val with | 0 => v.a | 1 => v.b | 2 => v.c | 3 => v.d | _ => v.e

def word (b : Byte) : Val := fun _ => b.val
def sel : Val := lane x
def dest : Val := lane want
def math (k : Fin 24) (a b : Val) : Val := fun i => native k.val (a i) (b i)
def guard (k : Fin 6) (a b : Val) (i : Lane) : Prop := native (14+k.val) (a i) (b i) = 1
instance (k : Fin 6) (a b : Val) (i : Lane) : Decidable (guard k a b i) :=
  inferInstanceAs (Decidable (native (14+k.val) (a i) (b i) = 1))

def hit (v : Val) (i : Lane) : Prop := v i = dest i

inductive Arg where
  | imm (n : Byte)
  | reg (r : Nat)
  deriving DecidableEq

structure State where
  regs : Nat → Val
  mem : Lane → Nat → Nat

def Arg.eval : Arg → State → Val
  | .imm b, _ => word b
  | .reg r, s => s.regs r

def fetch (s : State) (a : Val) : Val := fun i => s.mem i (a i)
def setReg (s : State) (r : Nat) (v : Val) : State :=
  {s with regs := fun j => if j = r then v else s.regs j}
def write (s : State) (a v : Val) : State :=
  {s with mem := fun i j => if j = a i then v i else s.mem i j}

/-- Unroll an arbitrary fixed control-flow graph to its next n executed instructions.
    Operands have arbitrary natural-number register names; code size is unrestricted. -/
inductive Tree : Nat → Type where
  | stop {n} : Tree n
  | load {n} (r : Nat) (a : Arg) (cont : Tree n) : Tree (n+1)
  | store {n} (a v : Arg) (cont : Tree n) : Tree (n+1)
  | alu {n} (r : Nat) (k : Fin 24) (a b : Arg) (cont : Tree n) : Tree (n+1)
  | branch {n} (k : Fin 6) (a b : Arg) (yes no : Tree n) : Tree (n+1)

/-- Even a read after the original cell was overwritten is credited. -/
def reaches : {n : Nat} → Tree n → State → Lane → Prop
  | _, .stop, _, _ => False
  | _, .load r a q, s, i =>
    hit (a.eval s) i ∨ reaches q (setReg s r (fetch s (a.eval s))) i
  | _, .store a v q, s, i => reaches q (write s (a.eval s) (v.eval s)) i
  | _, .alu r k a b q, s, i =>
    reaches q (setReg s r (math k (a.eval s) (b.eval s))) i
  | _, .branch k a b t f, s, i =>
    if guard k (a.eval s) (b.eval s) i then reaches t s i else reaches f s i

/-- Arbitrary direct control-flow labels permit back edges and shared successors. -/
inductive Instruction where
  | stop
  | load (r : Nat) (a : Arg) (next : Nat)
  | store (a v : Arg) (next : Nat)
  | alu (r : Nat) (k : Fin 24) (a b : Arg) (next : Nat)
  | branch (k : Fin 6) (a b : Arg) (yes no : Nat)

abbrev Code := Nat → Instruction

def unroll (prog : Code) : (n : Nat) → Nat → Tree n
  | 0, _ => .stop
  | n+1, pc =>
    match prog pc with
    | .stop => .stop
    | .load r a next => .load r a (unroll prog n next)
    | .store a v next => .store a v (unroll prog n next)
    | .alu r k a b next => .alu r k a b (unroll prog n next)
    | .branch k a b yes no => .branch k a b (unroll prog n yes) (unroll prog n no)

def pcReads (prog : Code) : Nat → Nat → State → Lane → Prop
  | 0, _, _, _ => False
  | n+1, pc, s, i =>
    match prog pc with
    | .stop => False
    | .load r a next =>
      hit (a.eval s) i ∨ pcReads prog n next (setReg s r (fetch s (a.eval s))) i
    | .store a v next => pcReads prog n next (write s (a.eval s) (v.eval s)) i
    | .alu r k a b next => pcReads prog n next (setReg s r (math k (a.eval s) (b.eval s))) i
    | .branch k a b yes no =>
      if guard k (a.eval s) (b.eval s) i then pcReads prog n yes s i else pcReads prog n no s i

theorem pcUnroll (prog : Code) (n pc : Nat) (s : State) (i : Lane) :
    pcReads prog n pc s i ↔ reaches (unroll prog n pc) s i := by
  induction n generalizing pc s with
  | zero => rfl
  | succ n ih =>
    cases eq : prog pc <;> simp only [pcReads,unroll,eq,reaches,ih]

theorem atZero (q : Tree 0) (s : State) (i : Lane) : ¬reaches q s i := by
  cases q; exact id

theorem updateArg (a : Arg) (s : State) (r : Nat) (v : Val) :
    a.eval (setReg s r v) = a.eval s ∨ a.eval (setReg s r v) = v := by
  cases a with
  | imm b => exact Or.inl rfl
  | reg j =>
    by_cases h : j = r <;> simp [Arg.eval, setReg, h]

theorem storeArg (z : Arg) (s : State) (a v : Val) :
    z.eval (write s a v) = z.eval s := by cases z <;> rfl

theorem oneRead (q : Tree 1) (s : State) :
    ∃ a : Arg, ∀ i, reaches q s i → hit (a.eval s) i := by
  cases q with
  | stop => exact ⟨.imm 0, fun _ h => h.elim⟩
  | load r a t =>
    exact ⟨a, fun i h => h.elim id (fun bad => False.elim (atZero t _ i bad))⟩
  | store a v t => exact ⟨.imm 0, fun i h => False.elim (atZero t _ i h)⟩
  | alu r k a b t => exact ⟨.imm 0, fun i h => False.elim (atZero t _ i h)⟩
  | branch k a b t f =>
    refine ⟨.imm 0, fun i h => ?_⟩
    simp only [reaches] at h
    split at h
    · exact False.elim (atZero t _ i h)
    · exact False.elim (atZero f _ i h)

def Covers (S T : Lane → Prop) : Prop := ∀ i, S i → T i
def joint (a b : Val) (i : Lane) : Prop := hit a i ∨ hit b i

inductive TwoShape (s : State) (S : Lane → Prop) : Prop where
  | two (a b : Arg) (h : Covers S (joint (a.eval s) (b.eval s))) : TwoShape s S
  | indirect (a : Arg) (h : Covers S (joint (a.eval s) (fetch s (a.eval s)))) : TwoShape s S
  | gate (k : Fin 24) (a b : Arg)
      (h : Covers S (hit (math k (a.eval s) (b.eval s)))) : TwoShape s S

theorem twoShape (q : Tree 2) (s : State) {S : Lane → Prop}
    (hs : Covers S (reaches q s)) : TwoShape s S := by
  cases q with
  | stop => exact .two (.imm 0) (.imm 0) (fun i h => (hs i h).elim)
  | load r a t =>
    obtain ⟨b,hb⟩ := oneRead t (setReg s r (fetch s (a.eval s)))
    have hc : ∀ i, S i → hit (a.eval s) i ∨
        hit (b.eval (setReg s r (fetch s (a.eval s)))) i := fun i h =>
      (hs i h).elim Or.inl (fun h' => Or.inr (hb i h'))
    rcases updateArg b s r (fetch s (a.eval s)) with hu|hu
    · exact .two a b (by simpa only [hu] using hc)
    · exact .indirect a (by simpa only [hu] using hc)
  | store a v t =>
    obtain ⟨b,hb⟩ := oneRead t (write s (a.eval s) (v.eval s))
    refine .two b b (fun i h => Or.inl ?_)
    simpa only [storeArg] using hb i (hs i h)
  | alu r k a b t =>
    obtain ⟨z,hz⟩ := oneRead t (setReg s r (math k (a.eval s) (b.eval s)))
    rcases updateArg z s r (math k (a.eval s) (b.eval s)) with hu|hu
    · refine .two z z (fun i h => Or.inl ?_)
      simpa only [hu] using hz i (hs i h)
    · refine .gate k a b (fun i h => ?_)
      simpa only [hu] using hz i (hs i h)
  | branch k a b t f =>
    obtain ⟨u,hu⟩ := oneRead t s
    obtain ⟨v,hv⟩ := oneRead f s
    refine .two u v (fun i h => ?_)
    have ht := hs i h
    simp only [reaches] at ht
    split at ht
    · exact Or.inl (hu i ht)
    · exact Or.inr (hv i ht)

end FiveSelectorNativeTree

namespace FiveSelectorNativeTree
open OneMoreWordWithoutAnExtraTick

deriving instance DecidableEq for Col

local instance finiteExists {n : Nat} (p : Fin n → Prop) [DecidablePred p] :
    Decidable (∃ i, p i) :=
  decidable_of_iff (¬∀ i, ¬p i) (by
    classical
    simp)

abbrev Mask := Fin 32
abbrev flag (m : Mask) (i : Lane) : Prop := m.val.testBit i.val = true
abbrev admitted (m : Mask) : Prop := m.val ∈ [0,1,2,4,5,8,13,16,17,18,24,26]
abbrev Small (S : Lane → Prop) : Prop :=
  (∃ i j : Lane, ∀ q, S q → q = i ∨ q = j) ∨
  ∃ m : Mask, admitted m ∧ ∀ q, S q → flag m q

def rawCol (a : Fin 257) : Col := if a.val < 256 then lit a.val else x
def once (k : Fin 24) (dir : Bool) (a : Fin 257) : Col :=
  if dir then gate k.val x (rawCol a) else gate k.val (rawCol a) x

def bank := first (Array.range 24)

theorem termInBank : ∀ (k : Fin 24) (d : Bool) (a : Fin 257),
    bank.any (fun v => decide (v = once k d a)) = true := by native_decide

def lastCol (u : Col) (j : Fin 258) : Col :=
  if j.val < 256 then lit j.val else if j.val = 256 then x else u

def trial (u : Col) (a : Fin 258) (k : Fin 24) (dir : Bool) : Bool :=
  let v := lastCol u a
  if dir then correctAddress k.val v u else correctAddress k.val u v

def secondGood (u : Col) : Bool :=
  decide (∀ a : Fin 258, ∀ k : Fin 24, ∀ d : Bool, trial u a k d = false)

theorem checkedBank : bank.all secondGood = true := by native_decide

theorem noSecond (k : Fin 24) (d : Bool) (a : Fin 257) (b : Fin 258)
    (op : Fin 24) (side : Bool) : trial (once k d a) b op side = false := by
  obtain ⟨i,hi,hv⟩ := Array.any_eq_true.mp (termInBank k d a)
  have hv' : bank[i] = once k d a := of_decide_eq_true hv
  have h := Array.all_eq_true.mp checkedBank i hi
  rw [hv'] at h
  exact (of_decide_eq_true h) b op side

theorem oneMasks : ∀ (k : Fin 24) (d : Bool) (a : Fin 257),
    ∃ m : Mask, admitted m ∧ ∀ i : Lane, lane (once k d a) i = dest i → flag m i := by
  native_decide

theorem noExtra : ∀ (m : Mask) (z : Lane), admitted m →
    ¬∀ i : Lane, flag m i ∨ i = z := by native_decide
theorem noThree : ∀ a b c : Lane, ¬∀ i : Lane, i = a ∨ i = b ∨ i = c := by native_decide
theorem notSmall : ¬Small (fun _ => True) := by native_decide

theorem badCuts : ∀ (op : Fin 6) (d : Bool) (a : Fin 257),
    let u := if d then x else rawCol a
    let v := if d then rawCol a else x
    let g := fun i => native (14+op.val) (lane u i) (lane v i) = 1
    ¬(Small g ∧ Small (fun i => ¬g i)) := by native_decide

theorem wantInj : ∀ i j : Lane, dest i = dest j → i=j := by native_decide
theorem selectorNoise : ∀ i : Lane, sel i ≠ dest i := by native_decide
theorem nativeByte : ∀ (k : Fin 24) (a b : Byte), native k.val a.val b.val < 256 := by native_decide

theorem laneGate (k : Fin 24) (u v : Col) : lane (gate k.val u v) = math k (lane u) (lane v) := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

theorem laneLiteral (b : Nat) : lane (lit b) = fun _ => b := by
  funext ⟨i,hi⟩
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

theorem addressOfHits (k : Fin 24) (u v : Col)
    (h : ∀ i, hit (math k (lane u) (lane v)) i) :
    correctAddress k.val u v = true := by
  have ha : native k.val u.a v.a = want.a := h 0
  have hb : native k.val u.b v.b = want.b := h 1
  have hc : native k.val u.c v.c = want.c := h 2
  have hd : native k.val u.d v.d = want.d := h 3
  have he : native k.val u.e v.e = want.e := h 4
  simp [correctAddress,ha,hb,hc,hd,he]

end FiveSelectorNativeTree

namespace FiveSelectorNativeTree
open OneMoreWordWithoutAnExtraTick

inductive Raw : Val → Prop where
  | literal (b : Byte) : Raw (word b)
  | selector : Raw sel

inductive Basic : Val → Prop where
  | raw {v} (h : Raw v) : Basic v
  | once (k : Fin 24) (d : Bool) (a : Fin 257) : Basic (lane (FiveSelectorNativeTree.once k d a))

def Plus (u v : Val) := Raw v ∨ v = u

def memory0 (i : Lane) (a : Nat) : Nat := if a = 255 then sel i else if a = 0 then 1 else 0

theorem rawCode {v} (h : Raw v) : ∃ a : Fin 257, lane (rawCol a) = v := by
  cases h with
  | literal b =>
    refine ⟨⟨b.val, by omega⟩, ?_⟩
    simp [rawCol,b.isLt,laneLiteral]; rfl
  | selector => exact ⟨256,rfl⟩

theorem rawLast (u : Col) {v} (h : Raw v) : ∃ a : Fin 258, lane (lastCol u a) = v := by
  cases h with
  | literal b =>
    refine ⟨⟨b.val, by omega⟩, ?_⟩
    simp [lastCol,b.isLt,laneLiteral]; rfl
  | selector => exact ⟨256,rfl⟩

theorem mathRaw {u v} (hu : Raw u) (hv : Raw v) (k : Fin 24) : Basic (math k u v) := by
  cases hu with
  | literal l =>
    cases hv with
    | literal r => exact .raw (.literal ⟨_, nativeByte k l r⟩)
    | selector =>
      obtain ⟨a,ha⟩ := rawCode (Raw.literal l)
      simpa only [once, Bool.false_eq_true, if_false, laneGate, ha, sel] using Basic.once k false a
  | selector =>
    obtain ⟨a,ha⟩ := rawCode hv
    simpa only [once, if_true, laneGate, ha, sel] using Basic.once k true a

theorem rawSingle {v} (h : Raw v) : ∃ j : Lane, ∀ i, hit v i → i=j := by
  cases h with
  | selector => exact ⟨0,fun i hi => False.elim (selectorNoise i hi)⟩
  | literal b =>
    by_cases ex : ∃ i, hit (word b) i
    · obtain ⟨j,hj⟩ := ex
      exact ⟨j,fun i hi => wantInj i j (hi.symm.trans hj)⟩
    · exact ⟨0,fun i hi => False.elim (ex ⟨i,hi⟩)⟩

theorem rawSmall {v S} (h : Raw v) (hs : Covers S (hit v)) : Small S := by
  obtain ⟨j,hj⟩ := rawSingle h
  exact Or.inl ⟨j,j,fun i hi => Or.inl (hj i (hs i hi))⟩

theorem basicSmall {v S} (h : Basic v) (hs : Covers S (hit v)) : Small S := by
  cases h with
  | raw r => exact rawSmall r hs
  | once k d a =>
    obtain ⟨m,hm,hc⟩ := oneMasks k d a
    exact Or.inr ⟨m,hm,fun i hi => hc i (hs i hi)⟩

theorem smallPlusOne {S} (h : Small S) (z : Lane) (around : ∀ i, S i ∨ i=z) : False := by
  rcases h with ⟨a,b,hab⟩ | ⟨m,hm,hmask⟩
  · apply noThree a b z
    intro i
    rcases around i with hi|hz
    · rcases hab i hi with ha|hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hz)
  · exact noExtra m z hm (fun i => (around i).imp (hmask i) id)

theorem basicAndOne {u} (b : Basic u) (z : Lane) (h : ∀ i, hit u i ∨ i=z) : False :=
  smallPlusOne (basicSmall b (fun _ => id)) z h

theorem plusPair {u v w} (b : Basic u) (hv : Plus u v) (hw : Plus u w)
    (h : ∀ i, joint v w i) : False := by
  rcases hv with rv | rfl <;> rcases hw with rw | rfl
  · obtain ⟨z,hz⟩ := rawSingle rw
    exact smallPlusOne (rawSmall rv (fun _ => id)) z (fun i => (h i).imp id (hz i))
  · obtain ⟨z,hz⟩ := rawSingle rv
    exact basicAndOne b z (fun i => (h i).symm.imp id (hz i))
  · obtain ⟨z,hz⟩ := rawSingle rw
    exact basicAndOne b z (fun i => (h i).imp id (hz i))
  · exact basicAndOne b 0 (fun i => Or.inl ((h i).elim id id))

theorem noGateUsing {u v w} (b : Basic u) (hv : Plus u v) (hw : Plus u w)
    (k : Fin 24) (h : ∀ i, hit (math k v w) i) : False := by
  cases b with
  | raw r =>
    have rr {z} (hz : Plus u z) : Raw z := hz.elim id (fun eq => eq.symm ▸ r)
    exact basicAndOne (mathRaw (rr hv) (rr hw) k) 0 (fun i => Or.inl (h i))
  | once k₁ d a =>
    let u := once k₁ d a
    rcases hv with rv | rfl <;> rcases hw with rw | rfl
    · exact basicAndOne (mathRaw rv rw k) 0 (fun i => Or.inl (h i))
    · obtain ⟨j,hj⟩ := rawLast u rv
      have hy := noSecond k₁ d a j k true
      have yes : correctAddress k.val (lastCol u j) u = true :=
        addressOfHits _ _ _ (by simpa only [hj,u] using h)
      have hn : correctAddress k.val (lastCol u j) u = false := hy
      exact Bool.noConfusion (yes.symm.trans hn)
    · obtain ⟨j,hj⟩ := rawLast u rw
      have hy := noSecond k₁ d a j k false
      have yes : correctAddress k.val u (lastCol u j) = true :=
        addressOfHits _ _ _ (by simpa only [hj,u] using h)
      have hn : correctAddress k.val u (lastCol u j) = false := hy
      exact Bool.noConfusion (yes.symm.trans hn)
    · have yes : correctAddress k.val u u = true := addressOfHits _ _ _ h
      have hn : correctAddress k.val u u = false := noSecond k₁ d a 257 k false
      exact Bool.noConfusion (yes.symm.trans hn)

theorem rawCuts {u v} (hu : Raw u) (hv : Raw v) (k : Fin 6)
    (yes : Small (guard k u v)) (no : Small (fun i => ¬guard k u v i)) : False := by
  cases hu with
  | literal b =>
    cases hv with
    | literal c =>
      by_cases h : native (14+k.val) b.val c.val = 1
      · have he : guard k (word b) (word c) = (fun _ => True) := by
          funext i; apply propext; exact ⟨fun _ => trivial, fun _ => h⟩
        rw [he] at yes; exact notSmall yes
      · have he : (fun i => ¬guard k (word b) (word c) i) = (fun _ => True) := by
          funext i; apply propext; exact ⟨fun _ => trivial, fun _ => h⟩
        rw [he] at no; exact notSmall no
    | selector =>
      obtain ⟨a,ha⟩ := rawCode (Raw.literal b)
      apply badCuts k false a
      simpa only [Bool.false_eq_true, if_false, ha, sel, guard] using And.intro yes no
  | selector =>
    obtain ⟨a,ha⟩ := rawCode hv
    apply badCuts k true a
    simpa only [if_true,ha,sel,guard] using And.intro yes no

theorem initialMiss : ∀ (i : Lane) (a : Byte), memory0 i a.val ≠ dest i := by native_decide

theorem noMemoryHit (s : State) (hs : s.mem = memory0) (a : Val) (i : Lane) :
    ¬hit (fetch s a) i := by
  by_cases h : a i < 256
  · simpa only [hit,fetch,hs] using initialMiss i ⟨a i,h⟩
  · have hx : a i ≠ 255 := by omega
    have hz : a i ≠ 0 := by omega
    have hn : memory0 i 1 ≠ dest i := initialMiss i 1
    simpa [hit,fetch,hs,memory0,hx,hz] using hn

theorem fetchRaw {s : State} (hs : s.mem = memory0) {a} (h : Raw a) :
    Raw (fetch s a) := by
  cases h with
  | literal b =>
    by_cases hb : b.val = 255
    · have hv : fetch s (word b) = sel := by funext i; simp [fetch,hs,memory0,word,hb]
      rw [hv]; exact .selector
    · by_cases hz : b.val = 0
      · have hv : fetch s (word b) = word 1 := by funext i; simp [fetch,hs,memory0,word,hz]
        rw [hv]; exact .literal 1
      · have hv : fetch s (word b) = word 0 := by funext i; simp [fetch,hs,memory0,word,hb,hz]
        rw [hv]; exact .literal 0
  | selector =>
    have hz : ∀ i : Lane, memory0 i (sel i) = 0 := by native_decide
    have hv : fetch s sel = word 0 := by funext i; simpa only [fetch,hs,word] using hz i
    rw [hv]; exact .literal 0

theorem baseSingle {s : State} (hs : s.mem = memory0) (a : Arg) :
    ∃ z : Lane, ∀ i, hit (fetch s (a.eval s)) i → i=z :=
  ⟨0,fun i h => False.elim (noMemoryHit s hs _ i h)⟩

theorem storedSingle {s : State} (hs : s.mem = memory0) (a v : Val) (hv : Raw v)
    (b : Arg) : ∃ z : Lane, ∀ i, hit (fetch (write s a v) (b.eval (write s a v))) i → i=z := by
  obtain ⟨z,hz⟩ := rawSingle hv
  refine ⟨z, fun i h => ?_⟩
  change (if b.eval (write s a v) i = a i then v i else s.mem i (b.eval (write s a v) i)) = dest i at h
  split at h
  · exact hz i h
  · exact False.elim (noMemoryHit s hs _ i h)

def RawArgs (s : State) := ∀ a : Arg, Raw (a.eval s)

theorem rawTwo {s : State} {S} (ha : RawArgs s)
    (hm : ∀ a : Arg, ∃ j : Lane, ∀ i, hit (fetch s (a.eval s)) i → i=j)
    (h : TwoShape s S) : Small S := by
  cases h with
  | two a b cover =>
    obtain ⟨j,hj⟩ := rawSingle (ha a)
    obtain ⟨k,hk⟩ := rawSingle (ha b)
    exact Or.inl ⟨j,k,fun i hi => (cover i hi).imp (hj i) (hk i)⟩
  | indirect a cover =>
    obtain ⟨j,hj⟩ := rawSingle (ha a)
    obtain ⟨k,hk⟩ := hm a
    exact Or.inl ⟨j,k,fun i hi => (cover i hi).imp (hj i) (hk i)⟩
  | gate k a b cover => exact basicSmall (mathRaw (ha a) (ha b) k) cover

theorem noThreeTickAcquisition (q : Tree 3) (s : State)
    (regs : RawArgs s) (mem : s.mem = memory0) : ¬∀ i : Lane, reaches q s i := by
  intro all
  cases q with
  | stop => exact all 0
  | load r a t =>
    let s' := setReg s r (fetch s (a.eval s))
    have hs : RawArgs s' := fun b =>
      (updateArg b s r _).elim (fun h => h ▸ regs b) (fun h => h ▸ fetchRaw mem (regs a))
    have side := twoShape t s' (S := fun i => ¬hit (a.eval s) i)
      (fun i hi => (all i).resolve_left hi)
    obtain ⟨z,hz⟩ := rawSingle (regs a)
    apply smallPlusOne (rawTwo hs (baseSingle (s := s') mem) side) z
    intro i
    by_cases h : hit (a.eval s) i
    · exact Or.inr (hz i h)
    · exact Or.inl h
  | store a v t =>
    let s' := write s (a.eval s) (v.eval s)
    have hr : RawArgs s' := fun z => (storeArg z s _ _) ▸ regs z
    exact notSmall (rawTwo hr (storedSingle mem _ _ (regs v))
      (twoShape t s' (S := fun _ => True) (fun i _ => all i)))
  | alu r k a b t =>
    let u := math k (a.eval s) (b.eval s)
    let s' := setReg s r u
    have bu := mathRaw (regs a) (regs b) k
    have hp (z : Arg) : Plus u (z.eval s') :=
      (updateArg z s r u).elim (fun he => Or.inl (he ▸ regs z)) Or.inr
    have ht := twoShape t s' (S := fun _ => True) (fun i _ => all i)
    cases ht with
    | two v w h => exact plusPair bu (hp v) (hp w) (fun i => h i trivial)
    | indirect v h =>
      apply plusPair bu (hp v) (hp v)
      intro i
      exact Or.inl ((h i trivial).resolve_right (noMemoryHit s' mem _ i))
    | gate kk v w h => exact noGateUsing bu (hp v) (hp w) kk (fun i => h i trivial)
  | branch k a b t f =>
    apply rawCuts (regs a) (regs b) k
    · apply rawTwo regs (baseSingle mem) (twoShape t s ?_)
      intro i hi
      have h := all i
      simpa only [reaches,if_pos hi] using h
    · apply rawTwo regs (baseSingle mem) (twoShape f s ?_)
      intro i hi
      have h := all i
      simpa only [reaches,if_neg hi] using h

/-- This conclusion applies directly to a looping fixed program, at any public PC. -/
theorem noThreeTickProgram (prog : Code) (pc : Nat) (s : State)
    (regs : RawArgs s) (mem : s.mem = memory0) : ¬∀ i : Lane, pcReads prog 3 pc s i := by
  intro h
  exact noThreeTickAcquisition _ s regs mem (fun i => (pcUnroll prog 3 pc s i).mp (h i))

theorem fivePhysicalTargets : ∀ i : Lane, addr (sel i) = dest i := by native_decide

theorem fiveZeroPayloadRows : ∀ i : Lane, memory0 i 255 = sel i ∧ memory0 i 0 = 1 ∧
    memory0 i (dest i) = 0 := by native_decide

theorem someSelectorMisses (prog : Code) (pc : Nat) (s : State)
    (regs : RawArgs s) (mem : s.mem = memory0) :
    ∃ i : Lane, ¬pcReads prog 3 pc s i := by
  classical
  exact Classical.not_forall.mp (noThreeTickProgram prog pc s regs mem)

end FiveSelectorNativeTree


namespace FiveSelectorNativeTree
open OneMoreWordWithoutAnExtraTick

structure FourTargets where
  b : Byte
  c : Byte
  d : Byte
  w : Byte
  x : Byte
  y : Byte
  z : Byte

def FourTargets.address (t : FourTargets) (value : Nat) : Nat :=
  if value < t.c.val then (if value < t.b.val then t.w.val else t.x.val)
  else if value < t.d.val then t.y.val else t.z.val

def FourTargets.tree (t : FourTargets) : Tree 3 :=
  let loadOne := fun b => Tree.load 1 (.imm b) (.stop : Tree 0)
  .branch 1 (.reg 0) (.imm t.c)
    (.branch 1 (.reg 0) (.imm t.b) (loadOne t.w) (loadOne t.x))
    (.branch 1 (.reg 0) (.imm t.d) (loadOne t.y) (loadOne t.z))

theorem fourTargetReads (t : FourTargets) (s : State) (i : Lane) :
    reaches t.tree s i ↔ t.address (s.regs 0 i) = dest i := by
  by_cases a : s.regs 0 i < t.c.val <;> by_cases b : s.regs 0 i < t.b.val <;>
    by_cases c : s.regs 0 i < t.d.val <;>
    simp [FourTargets.tree,FourTargets.address,reaches,guard,Arg.eval,word,hit,native,a,b,c]

def afterOmission (z : Lane) : FourTargets :=
  match z.val with
  | 0 => ⟨25,27,29,6,128,2,4⟩
  | 1 => ⟨25,27,29,64,128,2,4⟩
  | 2 => ⟨22,27,29,64,6,2,4⟩
  | 3 => ⟨22,25,29,64,6,128,4⟩
  | _ => ⟨22,25,27,64,6,128,2⟩

theorem fourByteChecks : ∀ z i : Lane, i ≠ z → (afterOmission z).address (sel i) = dest i := by
  native_decide

theorem deletionFits (z : Lane) (s : State) (cache : s.regs 0 = sel) :
    ∀ i : Lane, i ≠ z → reaches (afterOmission z).tree s i := by
  intro i hi
  apply (fourTargetReads _ _ _).mpr
  rw [cache]
  exact fourByteChecks z i hi

end FiveSelectorNativeTree
