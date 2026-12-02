import SixSlotNativeCarryRAM

namespace SixSlotNativeCarry.MarkerOne
open LangtonsAntArithRefinement

private def erased (m : Nat → Nat) (H a b d : Nat) : Nat → Nat :=
  let first := memWrite (memWrite m 0 0) H 1
  let second := memWrite (memWrite first a a) 0 1
  let third := memWrite (memWrite second b b) 0 1
  let fourth := memWrite (memWrite third b b) b 1
  let fifth := memWrite (memWrite fourth d d) 0 1
  memWrite (memWrite fifth b b) 1 1

private theorem unfoldSix (m f : Nat → Nat) (H a b d : Nat)
    (h0 : m 0 = H) (ha : m a = 0) (hb : m b = 0) (hd : m d = 0)
    (ah : a ≠ H) (a0 : a ≠ 0) (bh : b ≠ H) (ba : b ≠ a) (b0 : b ≠ 0)
    (dh : d ≠ H) (da : d ≠ a) (d0 : d ≠ 0) (db : d ≠ b)
    (fa : f H = a) (fb : f 0 = b) (fd : f b = d) (l : Nat) :
    reads .alssPX 1 f (l+6) ⟨m,0,0⟩ =
      [(0,H),(a,0),(b,0),(b,b),(d,0),(b,1)] ++
        reads .alssPX 1 f l ⟨erased m H a b d,f 1,1⟩ := by
  simp only [show l+6 = (((((l+1)+1)+1)+1)+1)+1 from rfl,
    reads, stepDual, evalTok, h0, fa, List.cons_append, List.nil_append]
  simp only [memWrite, ah, a0, if_false, ha, fb, b0, ba, bh, if_true, hb,
    fd, d0, db, Ne.symm db, da, dh, hd]
  rfl

private theorem readsTake (c : Nat) (f : Nat → Nat) (n l : Nat) (s : DualState) :
    (reads .alssPX c f (l+n) s).take n = reads .alssPX c f n s := by
  induction n generalizing s with
  | zero => simp [reads]
  | succ n ih => simp [reads, ih]

/-- Any pair differing only at address 1 has an identical addressed LOAD history
    at every horizon for the marker-one raw-STORE-last schedule. -/
theorem equalReplies (Q k H : Nat) (m n : Nat → Nat) (l : Nat)
    (hk : 0 < k) (small : 16*k+32 ≤ Q) (lo : Q/8 ≤ H) (hi : H < Q/4)
    (h0 : m 0 = H) (g0 : n 0 = H)
    (zeroM : ∀ a, Q/16 ≤ a → m a = 0)
    (zeroN : ∀ a, Q/16 ≤ a → n a = 0)
    (agree : agrees 1 m n) :
    reads .alssPX 1 (negStep Q k) l ⟨m,0,0⟩ =
      reads .alssPX 1 (negStep Q k) l ⟨n,0,0⟩ := by
  let a := H-k
  let b := Q-k
  let d := Q-2*k
  have fa : negStep Q k H = a := negStep_nowrap (by omega) (by omega)
  have fb : negStep Q k 0 = b := by
    simpa [exteriorAddr,b] using (negStep_zero (Q:=Q) hk (by omega))
  have fd : negStep Q k b = d := by
    rw [negStep_nowrap (Q:=Q) (k:=k) (x:=b)
      (by dsimp [b]; omega) (by dsimp [b]; omega)]
    dsimp [b,d]
    omega
  have az : Q/16 ≤ a := by dsimp [a]; omega
  have bz : Q/16 ≤ b := by dsimp [b]; omega
  have dz : Q/16 ≤ d := by dsimp [d]; omega
  have run (M : Nat → Nat) (head : M 0 = H) (zero : ∀ t, Q/16 ≤ t → M t = 0) (j : Nat) :=
    unfoldSix M (negStep Q k) H a b d head
      (zero a az) (zero b bz) (zero d dz)
      (by dsimp [a]; omega) (by dsimp [a]; omega) (by dsimp [b]; omega)
      (by dsimp [a,b]; omega) (by dsimp [b]; omega)
      (by dsimp [d]; omega) (by dsimp [a,d]; omega) (by dsimp [d]; omega)
      (by dsimp [b,d]; omega) fa fb fd j
  have same : erased m H a b d = erased n H a b d := by
    funext t
    by_cases h : t=1
    · simp [erased,memWrite,h]
    · simp only [erased,memWrite,h,if_false,agree t h]
  have long (j : Nat) :
      reads .alssPX 1 (negStep Q k) (j+6) ⟨m,0,0⟩ =
        reads .alssPX 1 (negStep Q k) (j+6) ⟨n,0,0⟩ := by
    rw [run m h0 zeroM j,run n g0 zeroN j,same]
  have cut := congrArg (fun history : List (Nat × Nat) => history.take l) (long l)
  rw [Nat.add_comm l 6] at cut
  simpa only [readsTake] using cut

theorem nativePairEqualReplies (j k l : Nat) (hk : 0 < k)
    (small : 16*k+32 ≤ wordRange (PaddedWitness.bitLength j)) :
    reads .alssPX 1 (negStep (wordRange (PaddedWitness.bitLength j)) k) l
      (NativeRAM.initial (PaddedWitness.bytes j false)) =
    reads .alssPX 1 (negStep (wordRange (PaddedWitness.bitLength j)) k) l
      (NativeRAM.initial (PaddedWitness.bytes j true)) := by
  let w := PaddedWitness.packed j
  apply equalReplies _ k (nativeMemory w.satBytes 0) _ _ l hk small w.headerLow w.headerHigh rfl
  · exact (w.agree 0 (by decide)).symm
  · exact fun a ha => nativeMemory_zero w.satBytes a w.wide ha
  · exact fun a ha => nativeMemory_zero w.unsatBytes a w.wide ha
  · exact w.agree

/-- Both orders have the same addressed replies even with the nonzero marker. -/
theorem sameRawLastReads (c : Nat) (f : Nat → Nat) (l : Nat) (s : DualState) :
    reads .alssPX c f l s = reads .aslsLSAS c f l s := by
  induction l generalizing s with
  | zero => rfl
  | succ l ih =>
    obtain ⟨m,p,x⟩ := s
    simp only [reads, ← rawLastEqual, ih]

/-- First verdict of a controller that only sees the addressed LOAD replies. -/
def Finishes (controller : Controller) (N k : Nat) (order : DualOrder)
    (state : DualState) (loads : Nat) (answer : Bool) : Prop :=
  let history := fun l => reads order 1 (negStep (wordRange N) k) l state
  controller N (history loads) = some answer ∧
    ∀ t, t < loads → controller N (history t) = none

theorem noOppositeFirstVerdicts (controller : Controller) (j k : Nat)
    (order : DualOrder) (scope : order = .alssPX ∨ order = .aslsLSAS)
    (hk : 0 < k) (small : 16*k+32 ≤ wordRange (PaddedWitness.bitLength j))
    {a b : Nat}
    (yes : Finishes controller (PaddedWitness.bitLength j) k order
      (NativeRAM.initial (PaddedWitness.bytes j false)) a true)
    (no : Finishes controller (PaddedWitness.bitLength j) k order
      (NativeRAM.initial (PaddedWitness.bytes j true)) b false) : False := by
  have same (l : Nat) :
      reads order 1 (negStep (wordRange (PaddedWitness.bitLength j)) k) l
        (NativeRAM.initial (PaddedWitness.bytes j false)) =
      reads order 1 (negStep (wordRange (PaddedWitness.bitLength j)) k) l
        (NativeRAM.initial (PaddedWitness.bytes j true)) := by
    rcases scope with rfl | rfl
    · exact nativePairEqualReplies j k l hk small
    · simp only [← sameRawLastReads]
      exact nativePairEqualReplies j k l hk small
  simp only [Finishes] at yes no
  rcases Nat.lt_trichotomy a b with h | rfl | h
  · have clash := no.2 a h
    rw [← same a,yes.1] at clash
    contradiction
  · have clash := yes.1
    rw [same a,no.1] at clash
    contradiction
  · have clash := yes.2 b h
    rw [same b,no.1] at clash
    contradiction

#print axioms nativePairEqualReplies
#print axioms noOppositeFirstVerdicts

end SixSlotNativeCarry.MarkerOne
