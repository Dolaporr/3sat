import FiveSelectorFourTickAcquisition
import FourPayloadsOnOneDelayedSelector

namespace TwentyInputsForceSevenNativeTicks
open FiveSelectorNativeTree OneMoreWordWithoutAnExtraTick
open FourPayloadsOnOneDelayedSelector (byte)

abbrev Line := Fin 4
abbrev Label := Nat → Bool
abbrev Outcome := Fin 3

def answer (b : Bool) : Outcome := if b then 2 else 1
def target (j : Line) : Outcome := answer (verdict (byte j))

/-- Zero denotes an ongoing computation. A genuine stop carries a free verdict. -/
def terminal (p : Code) (l : Label) (pc : Nat) : Outcome :=
  match p pc with | .stop => answer (l pc) | _ => 0

abbrev Config := Nat × State

def step (p : Code) (i : Lane) (c : Config) : Config :=
  let s := c.2
  match p c.1 with
  | .stop => c
  | .load r a next => (next,setReg s r (fetch s (a.eval s)))
  | .store a v next => (next,write s (a.eval s) (v.eval s))
  | .alu r k a b next => (next,setReg s r (math k (a.eval s) (b.eval s)))
  | .branch k a b yes no => (if guard k (a.eval s) (b.eval s) i then yes else no,s)

def run (p : Code) (i : Lane) : Nat → Config → Config
  | 0,c => c
  | n+1,c => run p i n (step p i c)

def output (p : Code) (l : Label) (n : Nat) (c : Config) (i : Lane) : Outcome :=
  terminal p l (run p i n c).1

theorem splitRun (p : Code) (i : Lane) (n t) (c : Config) :
    run p i (n+t) c = run p i t (run p i n c) := by
  induction n generalizing c with
  | zero => simp only [Nat.zero_add,run]
  | succ n ih => simp only [Nat.succ_add,run,ih]

def Bounded (s : State) (i : Lane) : Prop :=
  (∀r, s.regs r i < 256) ∧ (∀a, s.mem i a < 256)

theorem argBound {s i} (h : Bounded s i) (a : Arg) : a.eval s i < 256 := by
  cases a with | imm b => exact b.isLt | reg r => exact h.1 r

theorem setBound {s i} (h : Bounded s i) (r) {v : Val} (hv : v i < 256) :
    Bounded (setReg s r v) i := by
  refine ⟨fun j => ?_,h.2⟩
  by_cases he : j=r
  · simpa [setReg,he] using hv
  · simpa [setReg,he] using h.1 j

theorem writeBound {s i} (h : Bounded s i) (a v : Val) (hv : v i < 256) :
    Bounded (write s a v) i := by
  refine ⟨h.1,fun j => ?_⟩
  by_cases he : j=a i
  · simpa [write,he] using hv
  · simpa [write,he] using h.2 j

theorem boundStep (p : Code) (i : Lane) (c : Config) (h : Bounded c.2 i) :
    Bounded (step p i c).2 i := by
  cases e : p c.1 with
  | stop => simpa [step,e] using h
  | load r a next => exact (by simpa only [step,e] using setBound h r (h.2 (a.eval c.2 i)) :
      Bounded (step p i c).2 i)
  | store a v next => simpa only [step,e] using writeBound h _ _ (argBound h v)
  | alu r k a b next =>
    have ht : math k (a.eval c.2) (b.eval c.2) i < 256 :=
      nativeByte k ⟨_,argBound h a⟩ ⟨_,argBound h b⟩
    simpa only [step,e] using setBound h r ht
  | branch k a b yes no => simpa only [step,e] using h

inductive ValueForm : (Line → Nat) → Prop
  | fixed (b : Byte) : ValueForm (fun _ => b.val)
  | payload : ValueForm byte

structure Fiber (i : Lane) (s : State) (v : Line → State) : Prop where
  regs : ∀ j r, (v j).regs r i = s.regs r i
  elsewhere : ∀ j a, a ≠ dest i → (v j).mem i a = s.mem i a
  selected : ValueForm (fun j => (v j).mem i (dest i))

theorem sameArg {i s v} (h : Fiber i s v) (a : Arg) (j) :
    a.eval (v j) i = a.eval s i := by
  cases a with | imm _ => rfl | reg r => exact h.regs j r

theorem sameGuard {i s v} (h : Fiber i s v) (k : Fin 6) (a b : Arg) (j) :
    guard k (a.eval (v j)) (b.eval (v j)) i ↔ guard k (a.eval s) (b.eval s) i := by
  unfold FiveSelectorNativeTree.guard; rw [sameArg h, sameArg h]

theorem setFiber {i s v} (h : Fiber i s v) (r) (w : Val) (vs : Line → Val)
    (same : ∀j, vs j i=w i) :
    Fiber i (setReg s r w) (fun j => setReg (v j) r (vs j)) := by
  refine ⟨fun j k => ?_,h.elsewhere,h.selected⟩
  by_cases he : k=r
  · simp [setReg,he,same]
  · simpa [setReg,he] using h.regs j k

theorem storeFiber {i s v} (h : Fiber i s v) (bound : Bounded s i) (a b : Arg) :
    Fiber i (write s (a.eval s) (b.eval s))
      (fun j => write (v j) (a.eval (v j)) (b.eval (v j))) := by
  refine ⟨h.regs,fun j t ht => ?_,?_⟩
  · by_cases he : t=a.eval s i
    · simp [write,sameArg h,he]
    · simpa [write,sameArg h,he] using h.elsewhere j t ht
  · by_cases he : dest i=a.eval s i
    · have eq : (fun j => (write (v j) (a.eval (v j)) (b.eval (v j))).mem i (dest i)) =
          (fun _ : Line => b.eval s i) := by funext j; simp [write,sameArg h,he]
      rw [eq]; exact .fixed ⟨_,argBound bound b⟩
    · have eq : (fun j => (write (v j) (a.eval (v j)) (b.eval (v j))).mem i (dest i)) =
          (fun j => (v j).mem i (dest i)) := by funext j; simp [write,sameArg h,he]
      rw [eq]; exact h.selected

def nowRead (p : Code) (c : Config) (i : Lane) : Prop :=
  match p c.1 with | .load _ a _ => hit (a.eval c.2) i | _ => False

theorem pullRead (p : Code) (i : Lane) (n) (c : Config)
    (miss : ¬pcReads p (n+1) c.1 c.2 i) :
    ¬nowRead p c i ∧ ¬pcReads p n (step p i c).1 (step p i c).2 i := by
  cases e : p c.1 with
  | stop =>
    simp only [nowRead,e,not_false_eq_true,step,true_and]
    cases n <;> simp only [pcReads,e,not_false_eq_true]
  | load r a next =>
    simpa only [pcReads,e,nowRead,step,not_or] using miss
  | store a b next =>
    simpa only [pcReads,e,nowRead,step,not_false_eq_true,true_and] using miss
  | alu r k a b next =>
    simpa only [pcReads,e,nowRead,step,not_false_eq_true,true_and] using miss
  | branch k a b yes no =>
    by_cases he : guard k (a.eval c.2) (b.eval c.2) i <;>
      simpa only [pcReads,e,nowRead,step,not_false_eq_true,true_and,he,if_true,if_false] using miss

theorem prefixStep {i s v} (h : Fiber i s v) (bound : Bounded s i) (p : Code) (pc : Nat)
    (miss : ¬nowRead p (pc,s) i) :
    (∀j, (step p i (pc,v j)).1 = (step p i (pc,s)).1) ∧
    Fiber i (step p i (pc,s)).2 (fun j => (step p i (pc,v j)).2) := by
  cases eq : p pc with
  | stop => exact ⟨fun _ => by simp [step,eq],by simpa only [step,eq] using h⟩
  | load r a next =>
    have hm : a.eval s i ≠ dest i := by simpa only [nowRead,eq,hit] using miss
    have hl j : fetch (v j) (a.eval (v j)) i = fetch s (a.eval s) i := by
      simpa only [fetch,sameArg h] using h.elsewhere j (a.eval s i) hm
    simpa only [step,eq] using And.intro (fun (_ : Line) => rfl : ∀_ : Line,next=next)
      (setFiber h r _ _ hl)
  | store a b next =>
    simpa only [step,eq] using And.intro (fun (_ : Line) => rfl : ∀_ : Line,next=next) (storeFiber h bound a b)
  | alu r k a b next =>
    have hl j : math k (a.eval (v j)) (b.eval (v j)) i = math k (a.eval s) (b.eval s) i := by
      simp only [math,sameArg h]
    simpa only [step,eq] using And.intro (fun (_ : Line) => rfl : ∀_ : Line,next=next) (setFiber h r _ _ hl)
  | branch k a b yes no =>
    refine ⟨fun j => ?_,?_⟩
    · simp only [step,eq,sameGuard h]
    · simpa only [step,eq] using h

theorem prefixCoupled (p : Code) (i : Lane) (n pc s v)
    (h : Fiber i s v) (bound : Bounded s i) (miss : ¬pcReads p n pc s i) :
    (∀j, (run p i n (pc,v j)).1 = (run p i n (pc,s)).1) ∧
    Fiber i (run p i n (pc,s)).2 (fun j => (run p i n (pc,v j)).2) ∧
    Bounded (run p i n (pc,s)).2 i := by
  induction n generalizing pc s v with
  | zero => exact ⟨fun _ => rfl,h,bound⟩
  | succ n ih =>
    obtain ⟨fresh,tail⟩ := pullRead p i n (pc,s) miss
    obtain ⟨pcEq,hf⟩ := prefixStep h bound p pc fresh
    let base := step p i (pc,s)
    let rows := fun j => (step p i (pc,v j)).2
    have pairEq j : step p i (pc,v j) = (base.1,rows j) := Prod.ext (pcEq j) rfl
    have sameRun j : run p i n (step p i (pc,v j)) = run p i n (base.1,rows j) :=
      congrArg (run p i n) (pairEq j)
    simp only [run,sameRun]
    exact ih base.1 base.2 rows hf (boundStep p i _ bound) tail

def FormRegs (i : Lane) (v : Line → State) := ∀r, ValueForm (fun j => (v j).regs r i)

theorem fromConstants {i s v} (h : Fiber i s v) (bounded : Bounded s i) : FormRegs i v := by
  intro r
  have eq : (fun j => (v j).regs r i) = (fun _ => s.regs r i) := funext (fun j => h.regs j r)
  rw [eq]
  exact .fixed ⟨_,bounded.1 r⟩

theorem formSet {i v} (h : FormRegs i v) (r) (p : Line → Val)
    (hp : ValueForm (fun j => p j i)) :
    FormRegs i (fun j => setReg (v j) r (p j)) := by
  intro x; by_cases he : x=r
  · have eq : (fun j => (setReg (v j) r (p j)).regs x i) = (fun j => p j i) := by
      funext j; simp [setReg,he]
    rw [eq]; exact hp
  · have eq : (fun j => (setReg (v j) r (p j)).regs x i) = (fun j => (v j).regs x i) := by
      funext j; simp [setReg,he]
    rw [eq]; exact h x

theorem nextRegisterForms {i s v} (h : Fiber i s v) (bounded : Bounded s i) (p : Code) (pc : Nat) :
    (∀j, (step p i (pc,v j)).1 = (step p i (pc,s)).1) ∧
    FormRegs i (fun j => (step p i (pc,v j)).2) := by
  cases eq : p pc with
  | stop => exact ⟨fun _ => by simp [step,eq],by simpa only [step,eq] using fromConstants h bounded⟩
  | load r a next =>
    refine ⟨fun _ => by simp [step,eq],?_⟩
    simp only [step,eq]
    apply formSet (fromConstants h bounded)
    by_cases loc : a.eval s i = dest i
    · have hv : (fun j => fetch (v j) (a.eval (v j)) i) = (fun j => (v j).mem i (dest i)) := by
        funext j; simp only [fetch,sameArg h,loc]
      rw [hv]; exact h.selected
    · have hv : (fun j => fetch (v j) (a.eval (v j)) i) = (fun _ => s.mem i (a.eval s i)) := by
        funext j; simpa only [fetch,sameArg h] using h.elsewhere j _ loc
      rw [hv]; exact .fixed ⟨_,bounded.2 _⟩
  | store a b next =>
    refine ⟨fun _ => by simp [step,eq],?_⟩
    simpa only [step,eq] using (fromConstants h bounded)
  | alu r k a b next =>
    refine ⟨fun _ => by simp [step,eq],?_⟩
    simp only [step,eq]
    apply formSet (fromConstants h bounded)
    have hv : (fun j => math k (a.eval (v j)) (b.eval (v j)) i) =
        (fun _ => math k (a.eval s) (b.eval s) i) := by funext j; simp only [math,sameArg h]
    rw [hv]
    exact .fixed ⟨_,nativeByte k ⟨_,argBound bounded a⟩ ⟨_,argBound bounded b⟩⟩
  | branch k a b yes no =>
    refine ⟨fun j => ?_,?_⟩
    · simp only [step,eq,sameGuard h]
    · simpa only [step,eq] using fromConstants h bounded

abbrev Good (f : Line → Outcome) := ∀j, f j = 0 ∨ f j = target j
abbrev Single (f : Line → Outcome) := ∀ i j, f i ≠ 0 → f j ≠ 0 → i=j

def pick (k : Fin 6) (a b : Line → Nat) (yes no : Outcome) (j : Line) : Outcome :=
  if native (14+k.val) (a j) (b j) = 1 then yes else no

theorem constantFast : ∀ c : Outcome, Good (fun _ => c) → Single (fun _ => c) := by native_decide

theorem repeatedFast : ∀ (k : Fin 6) (y n : Outcome),
    Good (pick k byte byte y n) → Single (pick k byte byte y n) := by native_decide

theorem literalFast : ∀ (k : Fin 6) (c : Byte) (rev : Bool) (y n : Outcome),
    let a := if rev then byte else fun _ => c.val
    let b := if rev then fun _ => c.val else byte
    Good (pick k a b y n) → Single (pick k a b y n) := by native_decide

theorem formedCut {a b} (ha : ValueForm a) (hb : ValueForm b) (k : Fin 6) (y n : Outcome) :
    Good (pick k a b y n) → Single (pick k a b y n) := by
  cases ha with
  | payload =>
    cases hb with
    | payload => exact repeatedFast k y n
    | fixed c => exact literalFast k c true y n
  | fixed c =>
    cases hb with
    | payload => exact literalFast k c false y n
    | fixed d => exact constantFast _

theorem formArg {i v} (h : FormRegs i v) (a : Arg) : ValueForm (fun j => a.eval (v j) i) := by
  cases a with | imm b => exact .fixed b | reg r => exact h r

theorem finalTick (p : Code) (l : Label) (pc : Nat) (i : Lane) (v : Line → State)
    (h : FormRegs i v) :
    Good (fun j => output p l 1 (pc,v j) i) → Single (fun j => output p l 1 (pc,v j) i) := by
  cases eq : p pc with
  | stop => simpa only [output,run,step,eq] using constantFast (terminal p l pc)
  | load _ _ next => simpa only [output,run,step,eq] using constantFast (terminal p l next)
  | store _ _ next => simpa only [output,run,step,eq] using constantFast (terminal p l next)
  | alu _ _ _ _ next => simpa only [output,run,step,eq] using constantFast (terminal p l next)
  | branch k a b yes no =>
    have e j : output p l 1 (pc,v j) i =
        pick k (fun z => a.eval (v z) i) (fun z => b.eval (v z) i)
          (terminal p l yes) (terminal p l no) j := by
      simp only [output,run,step,eq,pick,FiveSelectorNativeTree.guard]
      split <;> rfl
    simpa only [e] using formedCut (formArg h a) (formArg h b) k (terminal p l yes) (terminal p l no)

theorem lastTwo (p : Code) (l : Label) (pc : Nat) {i s v} (h : Fiber i s v) (bounded : Bounded s i) :
    Good (fun j => output p l 2 (pc,v j) i) → Single (fun j => output p l 2 (pc,v j) i) := by
  obtain ⟨hp,hv⟩ := nextRegisterForms h bounded p pc
  let next := (step p i (pc,s)).1
  let rows := fun j => (step p i (pc,v j)).2
  have cfg j : step p i (pc,v j) = (next,rows j) := Prod.ext (hp j) rfl
  have eq j : output p l 2 (pc,v j) i = output p l 1 (next,rows j) i :=
    congrArg (fun c => terminal p l (run p i 1 c).1) (cfg j)
  simpa only [eq] using finalTick p l next i rows hv

def baseline : State := ⟨fun _ => word 0,memory0⟩
def initial (j : Line) : State :=
  ⟨fun _ => word 0, fun i a => if a=dest i then byte j else memory0 i a⟩

theorem startBound (i : Lane) : Bounded baseline i := by
  refine ⟨fun _ => (by decide : 0 < 256),fun a => ?_⟩
  have hx : ∀q : Lane, sel q < 256 := by native_decide
  by_cases h : a=255
  · simpa [baseline,memory0,h] using hx i
  · by_cases hz : a=0 <;> simp [baseline,memory0,h,hz]

theorem startFiber (i : Lane) : Fiber i baseline initial := by
  refine ⟨fun _ _ => rfl,fun j a ha => ?_,?_⟩
  · simp [initial,baseline,ha]
  · have hv : (fun j => (initial j).mem i (dest i)) = byte := by funext j; simp [initial]
    rw [hv]; exact .payload

/-- Even allowing arbitrary later running time, being correct on all timely
    answers forces an opposite-verdict, one-high-bit pair to miss six ticks. -/
theorem delayedAntipodalPair (p : Code) (l : Label) (pc : Nat)
    (timelySound : ∀ i : Lane, Good (fun j => output p l 6 (pc,initial j) i)) :
    ∃ i : Lane,
      (output p l 6 (pc,initial 0) i = 0 ∧ output p l 6 (pc,initial 2) i = 0) ∨
      (output p l 6 (pc,initial 1) i = 0 ∧ output p l 6 (pc,initial 3) i = 0) := by
  obtain ⟨i,miss⟩ := fourTickPcMiss p pc baseline (fun _ => ⟨0,rfl⟩) rfl
  obtain ⟨pcs,hf,hb⟩ := prefixCoupled p i 4 pc baseline initial (startFiber i) (startBound i) miss
  let base := run p i 4 (pc,baseline)
  let rows := fun j => (run p i 4 (pc,initial j)).2
  have cfg j : run p i 4 (pc,initial j) = (base.1,rows j) := Prod.ext (pcs j) rfl
  have eq j : output p l 6 (pc,initial j) i = output p l 2 (base.1,rows j) i := by
    change terminal p l (run p i (4+2) (pc,initial j)).1 = _
    rw [splitRun,cfg]; rfl
  have good : Good (fun j => output p l 2 (base.1,rows j) i) := by
    simpa only [eq] using timelySound i
  have hs := lastTwo p l base.1 hf hb good
  let early := fun j => decide (output p l 2 (base.1,rows j) i ≠ 0)
  have one : ∀ j k, early j = true → early k = true → j=k :=
    fun j k ej ek => hs j k (of_decide_eq_true ej) (of_decide_eq_true ek)
  refine ⟨i,?_⟩
  simpa [early,eq] using FourPayloadsOnOneDelayedSelector.untouchedPair early one

theorem noSixStepDecider (p : Code) (l : Label) (pc : Nat) :
    ¬∀ i : Lane, ∀ j : Line, output p l 6 (pc,initial j) i = target j := by
  intro decider
  have sound : ∀ i : Lane, Good (fun j => output p l 6 (pc,initial j) i) :=
    fun i j => Or.inr (decider i j)
  obtain ⟨i,h⟩ := delayedAntipodalPair p l pc sound
  rcases h with h|h
  · have nz : target 0 ≠ 0 := by decide
    exact nz ((decider i 0).symm.trans h.1)
  · have nz : target 1 ≠ 0 := by decide
    exact nz ((decider i 1).symm.trans h.1)

theorem onlySelectedWordChanges (i : Lane) (j k : Line) (a : Nat) (h : a ≠ dest i) :
    (initial j).mem i a = (initial k).mem i a := by simp [initial,h]

theorem changedByteAndVerdict : ∀ i : Lane,
    (((initial 0).mem i (dest i)) ^^^ 128 = (initial 2).mem i (dest i)) ∧
    (((initial 1).mem i (dest i)) ^^^ 128 = (initial 3).mem i (dest i)) ∧
    target 0 ≠ target 2 ∧ target 1 ≠ target 3 := by native_decide

def seven : Code
  | 0 => .load 0 (.imm 255) 1
  | 1 => .alu 1 0 (.reg 0) (.imm 6) 2
  | 2 => .alu 2 9 (.imm 64) (.reg 0) 3
  | 3 => .load 3 (.reg 1) 4
  | 4 => .load 4 (.reg 2) 5
  | 5 => .alu 5 3 (.reg 3) (.reg 4) 6
  | 6 => .branch 1 (.reg 5) (.imm 128) 7 8
  | _ => .stop

theorem sevenSuffices : ∀ i : Lane, ∀ j : Line,
    output seven (fun pc => pc == 7) 7 (0,initial j) i = target j := by native_decide

end TwentyInputsForceSevenNativeTicks
