import FiveSelectorThreeTickAcquisition

namespace FiveSelectorNativeTree
open OneMoreWordWithoutAnExtraTick

/- The new register 0 permanently caches the original selector. Old register r
   otherwise lives at address r+1 in the new register file. Masked operands
   read the cache until the next explicit write to their old destination. -/

abbrev Names := Nat → Bool
def mark (m : Names) (r : Nat) (v : Bool) := fun j => if j = r then v else m j
def renameArg (m : Names) : Arg → Arg
  | .imm b => .imm b
  | .reg r => if m r then .reg 0 else .reg (r+1)

def renameTree : {n : Nat} → Names → Tree n → Tree n
  | _, _, .stop => .stop
  | _, m, .load r a t => .load (r+1) (renameArg m a) (renameTree (mark m r false) t)
  | _, m, .store a v t => .store (renameArg m a) (renameArg m v) (renameTree m t)
  | _, m, .alu r k a b t => .alu (r+1) k (renameArg m a) (renameArg m b) (renameTree (mark m r false) t)
  | _, m, .branch k a b t f =>
    .branch k (renameArg m a) (renameArg m b) (renameTree m t) (renameTree m f)

structure Mirrors (m : Names) (old fresh : State) : Prop where
  mem : fresh.mem = old.mem
  cache : fresh.regs 0 = sel
  regs : ∀ j, old.regs j = (if m j then fresh.regs 0 else fresh.regs (j+1))

theorem sameOperand {m old fresh} (h : Mirrors m old fresh) (a : Arg) :
    (renameArg m a).eval fresh = a.eval old := by
  cases a with
  | imm _ => rfl
  | reg r => cases eq : m r <;> simpa [renameArg,Arg.eval,eq] using (h.regs r).symm

theorem mirrorWrite {m old fresh} (h : Mirrors m old fresh) (r : Nat) (v : Val) :
    Mirrors (mark m r false) (setReg old r v) (setReg fresh (r+1) v) := by
  refine ⟨h.mem, ?_, ?_⟩
  · simpa [setReg] using h.cache
  · intro j
    by_cases eq : j=r
    · subst j; simp [mark,setReg]
    · simpa [mark,setReg,eq] using h.regs j

theorem mirrorStore {m old fresh} (h : Mirrors m old fresh) (a v : Val) :
    Mirrors m (write old a v) (write fresh a v) := by
  exact ⟨by simp only [write,h.mem],h.cache,h.regs⟩

theorem mirrorSkip {m old fresh} (h : Mirrors m old fresh) (r : Nat) :
    Mirrors (mark m r true) (setReg old r sel) fresh := by
  refine ⟨h.mem,h.cache,fun j => ?_⟩
  by_cases eq : j=r
  · subst j; simp [mark,setReg,h.cache]
  · simpa [mark,setReg,eq] using h.regs j

theorem renamedReads {n} (q : Tree n) {m old fresh} (h : Mirrors m old fresh) (i : Lane) :
    reaches (renameTree m q) fresh i ↔ reaches q old i := by
  induction q generalizing m old fresh with
  | stop => rfl
  | load r a t ih =>
    have eq := sameOperand h a
    have ef : fetch fresh (a.eval old) = fetch old (a.eval old) := by funext j; exact congrFun (congrFun h.mem j) _
    simp only [renameTree,reaches,eq,ef]
    exact or_congr_right (ih (mirrorWrite h r _))
  | store a v t ih =>
    simp only [renameTree,reaches,sameOperand h]
    exact ih (mirrorStore h _ _)
  | alu r k a b t ih =>
    simp only [renameTree,reaches,sameOperand h]
    exact ih (mirrorWrite h r _)
  | branch k a b t f ht hf =>
    simp only [renameTree,reaches,sameOperand h]
    split
    · exact ht h
    · exact hf h

def Uniform (v : Val) : Prop := ∃ b : Byte, v=word b
def ConstRegs (s : State) : Prop := ∀r, Uniform (s.regs r)
def Hidden (s : State) : Prop := ∀b : Byte,
  Uniform (fetch s (word b)) ∨ (b.val=255 ∧ fetch s (word b)=sel)

theorem uniformArg {s : State} (h : ConstRegs s) (a : Arg) : Uniform (a.eval s) := by
  cases a with
  | imm b => exact ⟨b,rfl⟩
  | reg j => exact h j

theorem uniformSet {s : State} (h : ConstRegs s) (r : Nat) {v} (hv : Uniform v) :
    ConstRegs (setReg s r v) := by
  intro j; by_cases e:j=r
  · simpa [setReg,e] using hv
  · simpa [setReg,e] using h j

theorem uniformMath (k : Fin 24) {u v} (hu : Uniform u) (hv : Uniform v) :
    Uniform (math k u v) := by
  obtain ⟨a,rfl⟩ := hu; obtain ⟨b,rfl⟩ := hv
  exact ⟨⟨_, nativeByte k a b⟩,rfl⟩

theorem hiddenStore {s : State} (h : Hidden s) {a v} (ha : Uniform a) (hv : Uniform v) :
    Hidden (write s a v) := by
  obtain ⟨b,rfl⟩ := ha
  intro j; by_cases eq : j.val=b.val
  · have hf : fetch (write s (word b) v) (word j) = v := by funext i; simp [fetch,write,word,eq]
    rw [hf]; exact Or.inl hv
  · have hf : fetch (write s (word b) v) (word j) = fetch s (word j) := by
      funext i; simp [fetch,write,word,eq]
    rw [hf]; exact h j

theorem hiddenBase {s : State} (hm : s.mem = memory0) : Hidden s := by
  intro b
  by_cases e : b.val=255
  · right; exact ⟨e,by funext i; simp [fetch,word,hm,memory0,e]⟩
  · left
    by_cases z : b.val=0
    · exact ⟨1,by funext i; simp [fetch,word,hm,memory0,z]⟩
    · exact ⟨0,by funext i; simp [fetch,word,hm,memory0,z,e]⟩

/-- The static alternative has at most n selector rows where a target is hit. -/
def Static (n : Nat) (S : Lane → Prop) : Prop :=
  ∃ f : Fin n → Lane, ∀ i, S i → ∃ j, f j=i

theorem staticEmpty (n) {S} (h : ∀i, S i → False) : Static n S :=
  ⟨fun _ => 0, fun i hi => (h i hi).elim⟩

theorem staticCons {n S T} (s : Static n S) (z : Lane)
    (h : ∀ i, T i → i=z ∨ S i) : Static (n+1) T := by
  obtain ⟨f,hf⟩ := s
  refine ⟨Fin.cases z f,fun i hi => ?_⟩
  rcases h i hi with he|hs
  · exact ⟨0,he.symm⟩
  · obtain ⟨j,hj⟩ := hf i hs
    exact ⟨j.succ,hj⟩

theorem staticStep {n S T} (s : Static n S) (h : ∀ i, T i → S i) : Static (n+1) T :=
  staticCons s 0 (fun i hi => Or.inr (h i hi))

def Shorter {n} (q : Tree n) (old fresh : State) : Prop :=
  ∃ d, d<n ∧ ∃ t : Tree d, ∀ i, reaches q old i → reaches t fresh i

/-- Until the selector is first exposed, all resolved data are static.
    In the shortening case the new run replays the preceding real stores. -/
theorem normalizeRead {n} (q : Tree n) {old fresh m} (hc : ConstRegs old)
    (hm : Hidden old) (hr : Mirrors m old fresh) :
    Static n (reaches q old) ∨ Shorter q old fresh := by
  induction q generalizing old fresh m with
  | stop => exact Or.inl (staticEmpty _ (fun _ h => h))
  | @load n r a t ih =>
    obtain ⟨b,hb⟩ := uniformArg hc a
    have he := sameOperand hr a
    have ef : fetch fresh (a.eval old) = fetch old (a.eval old) := by
      funext i; exact congrFun (congrFun hr.mem i) _
    rcases hm b with hv | ⟨site,hx⟩
    · have hval : Uniform (fetch old (a.eval old)) := hb ▸ hv
      rcases ih (uniformSet hc r hval) (show Hidden (setReg old r _) from hm)
        (mirrorWrite hr r (fetch old (a.eval old))) with stat | ⟨d,hd,u,hu⟩
      · obtain ⟨z,hz⟩ := rawSingle (Raw.literal b)
        left; apply staticCons stat z
        intro i h
        exact h.imp (fun hhit => hz i (hb ▸ hhit)) id
      · right; refine ⟨d+1,by omega,.load (r+1) (renameArg m a) u,fun i h => ?_⟩
        simp only [reaches,he,ef] at ⊢
        exact h.imp id (hu i)
    · right
      have hx' : fetch old (a.eval old) = sel := hb ▸ hx
      refine ⟨n,by omega,renameTree (mark m r true) t,fun i h => ?_⟩
      rcases h with hitAddr | tail
      · have h255 : (255 : Nat) = dest i := by simpa only [hit,hb,word,site] using hitAddr
        have hbad : ∀ j : Lane, (255 : Nat) ≠ dest j := by native_decide
        exact False.elim (hbad i h255)
      · rw [hx'] at tail
        exact (renamedReads t (mirrorSkip hr r) i).mpr tail
  | @store n a v t ih =>
    let ad := a.eval old
    let payload := v.eval old
    rcases ih (show ConstRegs (write old ad payload) from hc)
      (hiddenStore hm (uniformArg hc a) (uniformArg hc v)) (mirrorStore hr ad payload) with
      stat | ⟨d,hd,u,hu⟩
    · exact Or.inl (staticStep stat (fun _ h => h))
    · right; refine ⟨d+1,by omega,.store (renameArg m a) (renameArg m v) u,fun i h => ?_⟩
      simp only [reaches,sameOperand hr]
      exact hu i h
  | @alu n r k a b t ih =>
    let w := math k (a.eval old) (b.eval old)
    have hw : Uniform w := uniformMath k (uniformArg hc a) (uniformArg hc b)
    rcases ih (uniformSet hc r hw) (show Hidden (setReg old r w) from hm) (mirrorWrite hr r w) with
      stat | ⟨d,hd,u,hu⟩
    · exact Or.inl (staticStep stat (fun _ h => h))
    · right; refine ⟨d+1,by omega,.alu (r+1) k (renameArg m a) (renameArg m b) u,fun i h => ?_⟩
      simp only [reaches,sameOperand hr]
      exact hu i h
  | @branch n k a b t f it iff =>
    obtain ⟨aa,ha⟩ := uniformArg hc a
    obtain ⟨bb,hb⟩ := uniformArg hc b
    by_cases g : native (14+k.val) aa.val bb.val = 1
    · have hg (i : Lane) : guard k (a.eval old) (b.eval old) i := by
        rw [ha,hb]; exact g
      have ht (i : Lane) (h : reaches (Tree.branch k a b t f) old i) : reaches t old i := by
        simpa only [reaches,if_pos (hg i)] using h
      rcases it hc hm hr with stat | ⟨d,hd,u,hu⟩
      · exact Or.inl (staticStep stat ht)
      · exact Or.inr ⟨d,by omega,u,fun i h => hu i (ht i h)⟩
    · have hg (i : Lane) : ¬guard k (a.eval old) (b.eval old) i := by
        rw [ha,hb]; exact g
      have hf (i : Lane) (h : reaches (Tree.branch k a b t f) old i) : reaches f old i := by
        simpa only [reaches,if_neg (hg i)] using h
      rcases iff hc hm hr with stat | ⟨d,hd,u,hu⟩
      · exact Or.inl (staticStep stat hf)
      · exact Or.inr ⟨d,by omega,u,fun i h => hu i (hf i h)⟩

def widen {n : Nat} (q : Tree n) : (k : Nat) → Tree (n+k)
  | 0 => q
  | k+1 => .branch 0 (.imm 0) (.imm 0) (widen q k) (widen q k)

theorem widenReads {n} (q : Tree n) (k) (s) (i) : reaches (widen q k) s i ↔ reaches q s i := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [widen,reaches,ite_self,ih]

def cached (s : State) : State :=
  { s with regs := fun j => match j with | 0 => sel | t+1 => s.regs t }

theorem cachedMirror (s : State) : Mirrors (fun _ => false) s (cached s) := ⟨rfl,rfl,fun _ => rfl⟩

theorem cachedRaw (s : State) (h : ConstRegs s) : RawArgs (cached s) := by
  intro a
  cases a with
  | imm b => exact .literal b
  | reg j =>
    cases j with
    | zero => exact .selector
    | succ t =>
      obtain ⟨b,hb⟩ := h t
      change Raw (s.regs t)
      rw [hb]; exact .literal b

theorem fourMissOne : ∀ a b c d : Lane, ¬∀ i : Lane, i=a ∨ i=b ∨ i=c ∨ i=d := by native_decide

theorem noFourTickAcquisition (q : Tree 4) (s : State) (h : ConstRegs s) (mem : s.mem=memory0) :
    ¬∀ i : Lane, reaches q s i := by
  intro all
  rcases normalizeRead q h (hiddenBase mem) (cachedMirror s) with ⟨f,hf⟩ | ⟨d,hd,t,ht⟩
  · apply fourMissOne (f 0) (f 1) (f 2) (f 3)
    intro i
    obtain ⟨j,hj⟩ := hf i (all i)
    have four : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
    rcases four j with rfl | rfl | rfl | rfl
    all_goals simp [hj]
  · have le : d≤3 := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
    have timed : ∀ i, reaches (widen t k) (cached s) i := fun i => (widenReads t k _ i).mpr (ht i (all i))
    have three : ∀ (z : Tree (d+k)), ¬∀ i, reaches z (cached s) i := by
      rw [←hk]; exact fun z => noThreeTickAcquisition z _ (cachedRaw _ h) mem
    exact three _ timed

theorem fourTickPcMiss (prog : Code) (pc : Nat) (s : State)
    (h : ConstRegs s) (hm : s.mem = memory0) : ∃ i : Lane, ¬pcReads prog 4 pc s i := by
  classical
  exact Classical.not_forall.mp (fun all => noFourTickAcquisition _ s h hm
    (fun i => (pcUnroll prog 4 pc s i).mp (all i)))

end FiveSelectorNativeTree
