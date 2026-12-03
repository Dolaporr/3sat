import SixSlotNativeCarryRAM

namespace SixSlotNativeCarry.AlssXP
open LangtonsAntArithRefinement

/-- One continuing LOAD turn with zero marker and the cursor STORE last. -/
def turn (f : Nat → Nat) (s : DualState) : DualState :=
  let x := s.M s.p
  ⟨memWrite (memWrite s.M x 0) s.p s.p, f x, x⟩

theorem turn_eq (f : Nat → Nat) (s : DualState) :
    turn f s = stepDual .alssXP .p .c 0 (fun _ x => f x) s := rfl

theorem self_stamp (f : Nat → Nat) (s : DualState) (h : s.M s.p = s.p) :
    turn f s = ⟨s.M, f s.p, s.p⟩ := by
  simp only [turn, h]
  congr 1
  funext a
  by_cases eq : a = s.p
  · subst a
    simp [memWrite, h]
  · simp [memWrite, eq]

abbrev run (f : Nat → Nat) :=
  runDual .alssXP .p .c 0 (fun _ x => f x)

private theorem run_snoc (f : Nat → Nat) (j : Nat) (s : DualState) :
    run f (j+1) s = turn f (run f j s) := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    change run f (j+1) (turn f s) = turn f (run f j (turn f s))
    exact ih _

private theorem run_from_two (f : Nat → Nat) (j : Nat) (s : DualState) :
    run f (j+2) s = run f j (turn f (turn f s)) := rfl

/-- Number of LOADs in the first t complete exterior passes. -/
def triangle : Nat → Nat
  | 0 => 0
  | t+1 => triangle t + t+1

theorem triangle_double (t : Nat) : 2 * triangle t = t*(t+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [triangle, Nat.mul_add, Nat.mul_add, ih, Nat.add_mul, Nat.mul_add t (t+1) 1]
    omega

private theorem triangle_mono : ∀ {a b}, a ≤ b → triangle a ≤ triangle b := by
  intro a b h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (by simp [triangle]; omega)

/-- The first i addresses of a pass have been read. The first t exterior addresses
    are stamped, and the rest of the certified range still reply zero. -/
def atPass (addr : Nat → Nat) (n j : Nat) (s : DualState) : Prop :=
  ∃ t i, i ≤ t ∧ t ≤ n ∧ j = triangle t+i ∧
    s.p = addr i ∧ ∀ a, a < n → s.M (addr a) = if a < t then addr a else 0

theorem passes (addr : Nat → Nat) (n : Nat) (f : Nat → Nat)
    (reset : f 0 = addr 0)
    (advance : ∀ i, i < n → f (addr i) = addr (i+1))
    (nonzero : ∀ i, i < n → addr i ≠ 0)
    (inj : ∀ a b, a < n → b < n → addr a = addr b → a = b)
    (s : DualState) (start : s.p = addr 0) (blank : ∀ i, i < n → s.M (addr i) = 0) :
    ∀ j, j ≤ triangle n → atPass addr n j (run f j s) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨0, 0, by omega, by omega, rfl, start, fun i hi => by simpa using blank i hi⟩
  | succ j ih =>
    intro within
    obtain ⟨t,i,hit,htn,hj,hp,hm⟩ := ih (by omega)
    have ht : t < n := by
      by_cases he : t < n
      · exact he
      · have := triangle_mono (show n ≤ t by omega)
        omega
    have hi : i < n := by omega
    rw [run_snoc]
    let r := run f j s
    change r.p = addr i at hp
    change ∀ a, a < n → r.M (addr a) = if a < t then addr a else 0 at hm
    change atPass addr n (j+1) (turn f r)
    by_cases h : i < t
    · have self : r.M r.p = r.p := by rw [hp, hm i hi, if_pos h]
      rw [self_stamp f r self]
      exact ⟨t,i+1,by omega,htn,by omega,by simp [hp,advance i hi],hm⟩
    · have eq : i = t := by omega
      subst i
      have reply : r.M r.p = 0 := by rw [hp,hm t ht,if_neg (Nat.lt_irrefl _)]
      refine ⟨t+1,0,by omega,by omega,by simp [triangle]; omega,
        by simp [turn,reply,reset],?_⟩
      intro a ha
      by_cases same : a = t
      · subst a
        simp [turn,reply,hp,memWrite]
      · have different : addr a ≠ addr t := fun e => same (inj a t ha ht e)
        have unchanged : (a < t+1) = (a < t) := propext (by omega)
        have hr : r.M (addr t) = 0 := hp ▸ reply
        simp [turn,hp,hr,memWrite,different,nonzero a ha,hm a ha,unchanged]

/-- Initial LOAD of the common header, then LOAD of the blank at H-k. -/
private theorem boot (m : Nat → Nat) (H a : Nat) (f : Nat → Nat) (addr : Nat → Nat)
    (hdr : m 0 = H) (jump : f H = a) (blank : m a = 0)
    (ha : 0 < a) (haH : a < H) (reset : f 0 = addr 0) :
    turn f (turn f ⟨m,0,0⟩) =
      ⟨memWrite (memWrite (memWrite (memWrite m H 0) 0 0) 0 0) a a, addr 0, 0⟩ := by
  simp [turn, hdr, jump, memWrite, Nat.ne_of_gt ha, Nat.ne_of_lt haH, blank, reset]

/-- Number of addressed LOAD replies certified equal, including the two boot LOADs. -/
def delayBudget (N k : Nat) := triangle (carryBits N k) + 2

theorem avoids_edit {N k : Nat} (pair : PackedPair N)
    (hk : 0 < k) (small : 16*k+32 ≤ wordRange N) :
    ∀ j, j < delayBudget N k →
      (run (negStep (wordRange N) k) j ⟨nativeMemory pair.satBytes,0,0⟩).p ≠ 1 := by
  let Q := wordRange N
  let m := nativeMemory pair.satBytes
  let H := m 0
  let a := H-k
  let n := carryBits N k
  let addr := exteriorAddr Q k
  let f := negStep Q k
  have low : Q/8 ≤ H := pair.headerLow
  have high : H < Q/4 := pair.headerHigh
  have ha : Q/16 ≤ a := by dsimp [a]; omega
  have jump : f H = a := negStep_nowrap (by omega) (by omega)
  have reset : f 0 = addr 0 := negStep_zero hk (by omega)
  have span (i : Nat) (hi : i < n) : (i+1)*k ≤ Q/2 := by
    have le := Nat.le_trans (Nat.mul_le_mul_right (2*k) (show i+1 ≤ n by omega))
      (show n*(2*k) ≤ Q from Nat.div_mul_le_self _ _)
    rw [Nat.mul_comm 2 k, ← Nat.mul_assoc] at le
    exact (Nat.le_div_iff_mul_le (by decide)).mpr le
  have ge (i : Nat) (hi : i < n) : Q/2 ≤ addr i := by
    have := span i hi
    dsimp [addr,exteriorAddr]
    omega
  have advance (i : Nat) (hi : i < n) : f (addr i) = addr (i+1) := by
    have lb := ge i hi
    have pos := Nat.mul_pos (show 0 < i+1 by omega) hk
    have top : addr i < Q := by dsimp [addr,exteriorAddr]; omega
    rw [show f = negStep Q k from rfl, negStep_nowrap (by omega) top]
    simp [addr,exteriorAddr,Nat.succ_mul,Nat.sub_sub]
  have inj (i j : Nat) (hi : i<n) (hj : j<n) (eq : addr i = addr j) : i=j := by
    have := span i hi
    have := span j hj
    change Q-(i+1)*k = Q-(j+1)*k at eq
    have mul : (i+1)*k = (j+1)*k := by omega
    have := Nat.eq_of_mul_eq_mul_right hk mul
    omega
  have init := boot m H a f addr rfl jump (nativeMemory_zero pair.satBytes a pair.wide ha)
    (by omega) (by dsimp [a]; omega) reset
  have blank (i : Nat) (hi : i < n) : (turn f (turn f ⟨m,0,0⟩)).M (addr i) = 0 := by
    have lb := ge i hi
    have hzero := nativeMemory_zero pair.satBytes (addr i) pair.wide (by omega)
    rw [init]
    simpa [memWrite,show addr i ≠ a by dsimp [a]; omega,show addr i ≠ 0 by omega,
      show addr i ≠ H by omega] using hzero
  have pass := passes addr n f reset advance
    (fun i hi => by have := ge i hi; omega) inj _ (congrArg DualState.p init) blank
  intro j hj
  cases j with
  | zero => change 0 ≠ 1; decide
  | succ j =>
    cases j with
    | zero =>
      change f H ≠ 1
      rw [jump]
      omega
    | succ j =>
      change (run f (j+2) ⟨m,0,0⟩).p ≠ 1
      rw [run_from_two]
      change j+2 < triangle n+2 at hj
      obtain ⟨t,i,hit,ht,hj',hp,_⟩ := pass j (by omega)
      have ti : t < n := by
        by_cases l : t < n
        · exact l
        · have := triangle_mono (show n ≤ t by omega)
          omega
      rw [hp]
      have := ge i (by omega)
      omega

private theorem equal_reads_of_safe (f : Nat → Nat) (l : Nat) (s t : DualState)
    (hp : s.p = t.p) (hm : agrees 1 s.M t.M)
    (safe : ∀ j, j<l → (run f j s).p ≠ 1) :
    reads .alssXP 0 f l s = reads .alssXP 0 f l t := by
  induction l generalizing s t with
  | zero => rfl
  | succ l ih =>
    have hx : s.M s.p = t.M t.p := by rw [← hp]; exact hm _ (safe 0 (by omega))
    change (s.p,s.M s.p) :: reads .alssXP 0 f l (turn f s) =
      (t.p,t.M t.p) :: reads .alssXP 0 f l (turn f t)
    rw [ih (turn f s) (turn f t) (by simp [turn,hx]) ?_ (fun j hj => safe (j+1) (by omega)),
      hp]
    · simpa only [hp] using congrArg (fun x => (t.p,x) :: reads .alssXP 0 f l (turn f t)) hx
    · intro a ha
      have hx' : s.M t.p = t.M t.p := by simpa only [hp] using hx
      simp only [turn,memWrite,hp,hx']
      split
      · rfl
      · split
        · rfl
        · exact hm a ha

/-- The Batch 11 valid opposite-verdict pair has identical addressed replies
    through a triangular, rather than binary-carry, exterior traversal. -/
theorem alssXP_delay_bound (j k l : Nat) (hk : 0 < k)
    (small : 16*k+32 ≤ wordRange (PaddedWitness.bitLength j))
    (within : l ≤ delayBudget (PaddedWitness.bitLength j) k) :
    reads .alssXP 0 (negStep (wordRange (PaddedWitness.bitLength j)) k) l
      (NativeRAM.initial (PaddedWitness.bytes j false)) =
    reads .alssXP 0 (negStep (wordRange (PaddedWitness.bitLength j)) k) l
      (NativeRAM.initial (PaddedWitness.bytes j true)) := by
  refine equal_reads_of_safe _ _ (NativeRAM.initial (PaddedWitness.bytes j false))
    (NativeRAM.initial (PaddedWitness.bytes j true)) rfl (PaddedWitness.apart j) ?_
  intro i hi
  exact avoids_edit (PaddedWitness.packed j) hk small i (by omega)

theorem delay_in_input_bits (N k : Nat) :
    (N/(2*k))*(N/(2*k)+1) ≤ 2*(delayBudget N k-2) := by
  rw [delayBudget, Nat.add_sub_cancel, triangle_double]
  have lo := linearCarryBits N k
  exact Nat.mul_le_mul lo (by omega)

/-- The fixed-small-step hypothesis matters. Choosing k from the common header
    makes the next LOAD read the edit on either peer. -/
theorem header_dependent_two_loads (j : Nat) :
    let N := PaddedWitness.bitLength j
    let H := nativeMemory (PaddedWitness.bytes j false) 0
    let k := H-1
    let f := negStep (wordRange N) k
    let left := NativeRAM.initial (PaddedWitness.bytes j false)
    let right := NativeRAM.initial (PaddedWitness.bytes j true)
    0 < k ∧
      reads .alssXP 0 f 2 left = [(0,H),(1,left.M 1)] ∧
      reads .alssXP 0 f 2 right = [(0,H),(1,right.M 1)] ∧ left.M 1 ≠ right.M 1 := by
  dsimp only [NativeRAM.initial]
  let N := PaddedWitness.bitLength j
  let H := nativeMemory (PaddedWitness.bytes j false) 0
  have hQ : 32 ≤ wordRange N := by
    unfold N wordRange
    rw [PaddedWitness.exactWidth]
    exact Nat.pow_le_pow_of_le (a := 2) (n := 5) (by decide)
      (Nat.le_trans (show 5 ≤ 256 by decide) (PaddedWitness.widthGe j))
  obtain ⟨lo,hi⟩ := PaddedWitness.headerBounds j
  change wordRange N/8 ≤ H at lo
  change H < wordRange N/4 at hi
  have same := (PaddedWitness.apart j 0 (by decide)).symm
  have step : negStep (wordRange N) (H-1) H = 1 := by
    rw [negStep_nowrap (by omega) (by omega)]
    omega
  have notOne : 1 ≠ H := by omega
  refine ⟨by omega,?_,?_,NativeDIMACS.wordOneDiffers j⟩
  · simp [reads,stepDual,evalTok,memWrite,step,notOne,H,N]
  · simp [reads,stepDual,evalTok,memWrite,same,step,notOne,H,N]

/-- Zero has score one, a nonzero self-stamp score two, and every
    other word score zero. A raw clear can lose at most one point. -/
private def cellScore (a v : Nat) : Nat :=
  if v = 0 then 1 else if v = a then 2 else 0

private def score (m : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => score m n + cellScore n (m n)

private theorem cell_bound (a v : Nat) : cellScore a v ≤ 2 := by
  unfold cellScore
  split <;> (try split) <;> omega

private theorem score_bound (m : Nat → Nat) (n : Nat) : score m n ≤ 2*n := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    have := cell_bound n (m n)
    simp only [score]
    omega

private theorem score_write_outside (m : Nat → Nat) (a v n : Nat) (h : n ≤ a) :
    score (memWrite m a v) n = score m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [score,score,ih (by omega)]
    simp [memWrite,show n ≠ a by omega]

private theorem score_write (m : Nat → Nat) (a v n : Nat) (h : a < n) :
    score (memWrite m a v) n + cellScore a (m a) = score m n + cellScore a v := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : a = n
    · subst a
      simp only [score,score_write_outside _ _ _ _ (Nat.le_refl _),memWrite,if_true]
      omega
    · have he := ih (by omega)
      simp only [score,memWrite,if_neg (Ne.symm eq)]
      omega

private def cursorRank (Q p : Nat) := if p = 0 then Q else p

private def rank (Q : Nat) (s : DualState) :=
  (2*Q - score s.M Q)*(Q+1) + cursorRank Q s.p

private def safeWords (Q : Nat) (s : DualState) : Prop :=
  s.p < Q ∧ ∀ a, a < Q → s.M a < Q ∧ s.M a ≠ 1

private theorem advance_unit (Q : Nat) (hq : 2 ≤ Q) (x : Nat) (hx : x < Q) :
    negStep Q 1 x = if x = 0 then Q-1 else x-1 := by
  by_cases hz : x = 0
  · subst x
    simpa [exteriorAddr] using negStep_zero (Q := Q) (k := 1) (by decide) (by omega)
  · simp only [if_neg hz]
    exact negStep_nowrap (by omega) hx

private theorem rank_decreases (Q : Nat) (hq : 2 ≤ Q) (s : DualState)
    (safe : safeWords Q s) (before : s.p ≠ 1) :
    safeWords Q (turn (negStep Q 1) s) ∧ rank Q (turn (negStep Q 1) s) < rank Q s := by
  obtain ⟨hp,hm⟩ := safe
  let x := s.M s.p
  obtain ⟨hx,hx1⟩ := hm s.p hp
  change x < Q at hx
  change x ≠ 1 at hx1
  have next := advance_unit Q hq x hx
  constructor
  · refine ⟨?_,?_⟩
    · change negStep Q 1 x < Q
      rw [next]
      split <;> omega
    · intro a ha
      change memWrite (memWrite s.M x 0) s.p s.p a < Q ∧
        memWrite (memWrite s.M x 0) s.p s.p a ≠ 1
      simp only [memWrite]
      split
      · exact ⟨hp,before⟩
      · split
        · omega
        · exact hm a ha
  by_cases self : x = s.p
  · rw [self_stamp _ _ self]
    unfold rank cursorRank
    change _ + (if negStep Q 1 s.p = 0 then Q else negStep Q 1 s.p) < _
    rw [self] at next
    rw [next]
    by_cases z : s.p = 0
    · simp [z,show Q-1 ≠ 0 by omega]; omega
    · simp [z,show s.p-1 ≠ 0 by omega]
      omega
  · let cleared := memWrite s.M x 0
    let stamped := memWrite cleared s.p s.p
    have clearScore := score_write s.M x 0 Q hx
    have stampScore := score_write cleared s.p s.p Q hp
    change score cleared Q + cellScore x (s.M x) = score s.M Q + 1 at clearScore
    have old : cleared s.p = x := by simp [cleared,memWrite,Ne.symm self,x]
    rw [old] at stampScore
    change score stamped Q + cellScore s.p x = score cleared Q + cellScore s.p s.p at stampScore
    have rBound : cursorRank Q (negStep Q 1 x) ≤ Q := by
      unfold cursorRank
      rw [next]
      split <;> split <;> omega
    change (2*Q-score stamped Q)*(Q+1) + cursorRank Q (negStep Q 1 x) <
      (2*Q-score s.M Q)*(Q+1) + cursorRank Q s.p
    have bound := cell_bound x (s.M x)
    by_cases pz : s.p = 0
    · have nz : x ≠ 0 := by omega
      simp [cellScore,pz,nz] at stampScore
      have weak : score s.M Q ≤ score stamped Q := by omega
      have le := Nat.mul_le_mul_right (Q+1)
        (show 2*Q-score stamped Q ≤ 2*Q-score s.M Q by omega)
      have nz' : x-1 ≠ 0 := by omega
      simp [cursorRank,pz,next,nz,nz']
      omega
    · have gain : score s.M Q < score stamped Q := by
        by_cases z : x = 0
        · have stronger : cellScore x (s.M x) ≤ 1 := by
            rw [z]
            unfold cellScore
            split <;> omega
          simp [cellScore,z,pz] at stampScore
          omega
        · simp [cellScore,z,self,pz] at stampScore
          omega
      have less : 2*Q - score stamped Q + 1 ≤ 2*Q - score s.M Q := by
        have := score_bound stamped Q
        omega
      have mul := Nat.mul_le_mul_right (Q+1) less
      rw [Nat.add_mul, Nat.one_mul] at mul
      omega

private theorem distinguishing_run (Q : Nat) (hq : 2 ≤ Q) (fuel : Nat)
    (s t : DualState) (budget : rank Q s ≤ fuel) (ws : safeWords Q s)
    (hp : s.p = t.p) (hm : agrees 1 s.M t.M) (edit : s.M 1 ≠ t.M 1) :
    ∃ j, j ≤ fuel ∧ (run (negStep Q 1) j s).p = 1 ∧
      (run (negStep Q 1) j t).p = 1 ∧
      (run (negStep Q 1) j s).M 1 = s.M 1 ∧
      (run (negStep Q 1) j t).M 1 = t.M 1 ∧
      reads .alssXP 0 (negStep Q 1) j s = reads .alssXP 0 (negStep Q 1) j t ∧
      reads .alssXP 0 (negStep Q 1) (j+1) s ≠ reads .alssXP 0 (negStep Q 1) (j+1) t := by
  induction fuel generalizing s t with
  | zero =>
    by_cases hit : s.p = 1
    · exact ⟨0,by omega,hit,hp.symm.trans hit,rfl,rfl,rfl,by simpa [reads,hit,← hp] using edit⟩
    · have := (rank_decreases Q hq s ws hit).2
      omega
  | succ fuel ih =>
    by_cases hit : s.p = 1
    · exact ⟨0,by omega,hit,hp.symm.trans hit,rfl,rfl,rfl,by simpa [reads,hit,← hp] using edit⟩
    · let f := negStep Q 1
      let a := turn f s
      let b := turn f t
      have reply : s.M s.p = t.M t.p := by rw [← hp]; exact hm _ hit
      have hx : s.M s.p ≠ 1 := (ws.2 s.p ws.1).2
      have nextCursor : a.p = b.p := by simp [a,b,turn,reply]
      have mem (i : Nat) (hi : i ≠ 1) : a.M i = b.M i := by
        have same : s.M t.p = t.M t.p := by simpa only [hp] using reply
        simp only [a,b,turn,memWrite,hp,same]
        split
        · rfl
        · split
          · rfl
          · exact hm i hi
      have writesAvoidEdit : a.M 1 = s.M 1 ∧ b.M 1 = t.M 1 := by
        have reply' : t.M s.p = s.M s.p := by simpa only [← hp] using reply.symm
        have h1 : 1 ≠ s.p := Ne.symm hit
        have h2 : 1 ≠ s.M s.p := Ne.symm hx
        simp [a,b,turn,memWrite,← hp,reply',h1,h2]
      have nextEdit : a.M 1 ≠ b.M 1 := by simpa only [writesAvoidEdit.1,writesAvoidEdit.2] using edit
      obtain ⟨nextWords,less⟩ := rank_decreases Q hq s ws hit
      obtain ⟨j,hj,arrives,arrivesRight,original,originalRight,common,different⟩ :=
        ih a b (by change rank Q a < rank Q s at less; omega) nextWords nextCursor mem nextEdit
      refine ⟨j+1,by omega,arrives,arrivesRight,original.trans writesAvoidEdit.1,
        originalRight.trans writesAvoidEdit.2,?_,?_⟩
      · change (s.p,s.M s.p) :: reads .alssXP 0 f j a =
          (t.p,t.M t.p) :: reads .alssXP 0 f j b
        exact (List.cons.injEq ..).mpr ⟨Prod.ext hp reply,common⟩
      · intro equal
        change (s.p,s.M s.p) :: reads .alssXP 0 f (j+1) a =
          (t.p,t.M t.p) :: reads .alssXP 0 f (j+1) b at equal
        exact different (List.cons.inj equal).2

set_option maxRecDepth 4096 in
private theorem byte_ne_one (j : Nat) (peer : Bool) (i : Nat) :
    readByte (PaddedWitness.bytes j peer) i ≠ 1 := by
  open PaddedWitness in
  have h (b : ByteArray) (idx : Nat)
      (clean : ∀ k : Fin b.size, (b.get! k.val).toNat ≠ 1) :
      (b.get! idx).toNat ≠ 1 := by
    by_cases hi : idx < b.size
    · exact clean ⟨idx,hi⟩
    · change b.data[idx]!.toNat ≠ 1
      rw [getElem!_neg b.data idx (show ¬ idx < b.data.size from hi)]
      decide
  unfold readByte
  split
  · change (PaddedWitness.rawByte j peer i).toNat ≠ 1
    dsimp only [PaddedWitness.rawByte]
    split
    · exact h _ _ (by decide)
    · split
      · decide
      · split
        · apply h
          cases peer <;> decide
        · split
          · exact h _ _ (by decide)
          · split
            · decide
            · exact h _ _ (by decide)
  · decide

private theorem pack_bound {b : Nat → Nat} (small : ∀ i, b i < 256) (a n : Nat) :
    packLE b a n < 256^n := by
  induction n generalizing a with
  | zero => simp [packLE]
  | succ n ih =>
    have := ih (a+1)
    have := small a
    simp only [packLE,Nat.pow_succ]
    rw [Nat.mul_comm (256^n)]
    omega

private theorem safe_native (j : Nat) :
    safeWords (wordRange (PaddedWitness.bitLength j))
      (NativeRAM.initial (PaddedWitness.bytes j false)) := by
  let N := PaddedWitness.bitLength j
  let b := readByte (PaddedWitness.bytes j false)
  obtain ⟨n,hn⟩ := PaddedWitness.bytePositive j
  have width : nativeWidth N = 8*(n+1) := by
    rw [PaddedWitness.exactWidth]
    have h := PaddedWitness.widthGe j
    unfold PaddedWitness.width at hn h ⊢
    omega
  have Q : wordRange N = 256^(n+1) := by
    unfold wordRange
    rw [width,Nat.pow_mul]
  refine ⟨?_,?_⟩
  · change 0 < wordRange N
    rw [Q]
    exact Nat.pow_pos (by decide)
  · intro a _
    have byteSize : nativeWidth N/8 = n+1 := by omega
    change packLE b (a*(nativeWidth N/8)) (nativeWidth N/8) < wordRange N ∧
      packLE b (a*(nativeWidth N/8)) (nativeWidth N/8) ≠ 1
    rw [byteSize,Q]
    refine ⟨pack_bound (fun i => ?_) _ _, ?_⟩
    · unfold b readByte
      split
      · exact Fin.isLt _
      · decide
    · have first := byte_ne_one j false (a*(n+1))
      change b (a*(n+1)) ≠ 1 at first
      simp only [packLE]
      omega

/-- For the fixed step k=1, these exact native witnesses eventually differ.
    The bound counts continuing LOADs and is quadratic in encoded bits. -/
theorem unit_step_distinguishes (j : Nat) :
    let N := PaddedWitness.bitLength j
    let Q := wordRange N
    let left := NativeRAM.initial (PaddedWitness.bytes j false)
    let right := NativeRAM.initial (PaddedWitness.bytes j true)
    ∃ i, i+1 ≤ 2*(65536*N)*(65536*N+1)+65536*N+1 ∧
      (run (negStep Q 1) i left).p = 1 ∧ (run (negStep Q 1) i right).p = 1 ∧
      (run (negStep Q 1) i left).M 1 = left.M 1 ∧
      (run (negStep Q 1) i right).M 1 = right.M 1 ∧
      reads .alssXP 0 (negStep Q 1) i left = reads .alssXP 0 (negStep Q 1) i right ∧
      reads .alssXP 0 (negStep Q 1) (i+1) left ≠ reads .alssXP 0 (negStep Q 1) (i+1) right := by
  let N := PaddedWitness.bitLength j
  let Q := wordRange N
  let a := NativeRAM.initial (PaddedWitness.bytes j false)
  let b := NativeRAM.initial (PaddedWitness.bytes j true)
  have qlen : Q = 65536*N := by
    dsimp [Q,N,wordRange]
    rw [PaddedWitness.exactWidth]
    have hw := PaddedWitness.widthGe j
    rw [PaddedWitness.bitLength, ← show 2^16 = 65536 by decide, ← Nat.pow_add]
    exact congrArg (fun x : Nat => 2^x) (by omega)
  have qmin : 2 ≤ Q := by have := nativeFits N; omega
  have budget : rank Q a ≤ 2*Q*(Q+1)+Q := by
    have h := Nat.mul_le_mul_right (Q+1) (Nat.sub_le (2*Q) (score a.M Q))
    have hc : cursorRank Q a.p = Q := rfl
    unfold rank
    omega
  obtain ⟨i,hi,whereRead,whereRight,original,originalRight,common,diff⟩ := distinguishing_run Q qmin _ a b budget (safe_native j)
    rfl (PaddedWitness.apart j) (NativeDIMACS.wordOneDiffers j)
  refine ⟨i,?_,whereRead,whereRight,original,originalRight,common,diff⟩
  change i+1 ≤ 2*(65536*N)*(65536*N+1)+65536*N+1
  rw [← qlen]
  exact Nat.succ_le_succ hi

#print axioms self_stamp
#print axioms passes
#print axioms alssXP_delay_bound
#print axioms delay_in_input_bits
#print axioms header_dependent_two_loads
#print axioms unit_step_distinguishes

end SixSlotNativeCarry.AlssXP
