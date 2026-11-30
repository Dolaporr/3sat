import LangtonsAntArithRefinement

namespace SixSlotSharedMarker
open LangtonsAntArithRefinement

def orders := [DualOrder.alssPX, .alssXP, .aslsLSAS]

def loadAddresses (order : DualOrder) (q : Nat) (m : Nat → Nat) : List Nat :=
  (List.range 15).map fun i =>
    (runDual order .c .c 1 (fun p x => subMod q x p) i ⟨m,0,0⟩).p

def memory5 (a : Nat) : Nat := if a = 0 then 16 else if a = 10 then 24 else if a = 11 then 24 else if a = 13 then 24 else if a = 14 then 24 else if a = 17 then 24 else if a = 20 then 24 else if a = 26 then 8 else 0
theorem initial5 (a : Nat) : memory5 a % 8 = 0 := by
  unfold memory5
  repeat' first | split | decide
theorem trace5 : orders.map (fun o => loadAddresses o 32 memory5) =
    List.replicate 3 [0, 16, 17, 7, 25, 7, 26, 14, 10, 14, 19, 13, 11, 13, 20] := by decide
theorem covers5 : ∀ r : Fin 8, r.val ∈ (loadAddresses .alssPX 32 memory5).map
    (· % 8) := by decide
#print axioms covers5

def memory6 (a : Nat) : Nat := if a = 0 then 40 else if a = 3 then 16 else if a = 11 then 24 else if a = 13 then 16 else if a = 25 then 40 else if a = 34 then 24 else if a = 50 then 40 else if a = 52 then 24 else if a = 54 then 24 else 0
theorem initial6 (a : Nat) : memory6 a % 8 = 0 := by
  unfold memory6
  repeat' first | split | decide
theorem trace6 : orders.map (fun o => loadAddresses o 64 memory6) =
    List.replicate 3 [0, 40, 25, 15, 49, 15, 50, 54, 34, 54, 11, 13, 3, 13, 52] := by decide
theorem covers6 : ∀ r : Fin 8, r.val ∈ (loadAddresses .alssPX 64 memory6).map
    (· % 8) := by decide
#print axioms covers6

theorem evenClosure (order : DualOrder) (q c n : Nat) (m : Nat → Nat)
    (hq : 2 ∣ q) (hc : c % 2 = 0) (hm : ∀ a, m a % 2 = 0) :
    (runDual order .c .c c (fun p x => subMod q x p) n ⟨m,0,0⟩).p % 2 = 0 := by
  have halu (p x : Nat) (hp : p % 2 = 0) (hx : x % 2 = 0) :
      subMod q x p % 2 = 0 := by
    unfold subMod
    rw [Nat.mod_mod_of_dvd _ hq]
    have hx' := (Nat.mod_mod_of_dvd x hq).trans hx
    have hp' := (Nat.mod_mod_of_dvd p hq).trans hp
    by_cases hz : q = 0
    · simp [hz] at *
      omega
    · have hlt := Nat.mod_lt p (Nat.pos_of_ne_zero hz)
      obtain ⟨k, hk⟩ := hq
      omega
  exact (dual_pred_run order .c .c c (fun p x => subMod q x p)
    (fun a => a % 2 = 0) hc halu n ⟨m,0,0⟩ hm rfl rfl).2.1

#print axioms evenClosure
end SixSlotSharedMarker
