import Information

namespace SixSlotMarkerBoundary
open LangtonsAntArithRefinement SixSlotInformation

-- The old numeric prefix theorem already accepted every c > 0.
-- Here the DIMACS layout dependency is exposed as a prefix cutoff, with
-- no lower bound of sixteen on the editable word.
theorem unary_pc_six_load_erasure (m : Nat → Nat) (q k c n H : Nat)
    (hk : 0 < k) (hc : 0 < c) (ha : c + k < H) (hd : H + k + k < q)
    (hsize : n ≤ H-k) (outside : ∀ a, n ≤ a → m a = 0) (hzero : m 0 = H) :
    let f := fun x => (x+q-k)%q
    reads .alssPX c f 6 ⟨m,0,0⟩ =
      [(0,H),(H-k,0),(q-k,0),(q-k,q-k),(q-k-k,0),(q-k,c)] ∧
    (runDual .alssPX .p .c c (fun _ x => f x) 6 ⟨m,0,0⟩).M c = c := by
  change reads .alssPX c (fun x => (x+q-k)%q) 6 ⟨m,0,0⟩ = _ ∧ _ = _
  apply overwritePrefix
  · exact hc
  · omega
  · omega
  · omega
  · omega
  · exact hzero
  · exact outside _ hsize
  · exact outside _ (by omega)
  · exact outside _ (by omega)
  · have h : H+q-k = (H-k)+q := by omega
    rw [h,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : H-k<q)]
  · simp only [Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)
  · have h : q-k+q-k = (q-k-k)+q := by omega
    rw [h,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : q-k-k<q)]

-- A repeated exact state in a deterministic transition system certifies
-- every subsequent period, regardless of how it was located.
def advance {S : Type} (step : S → S) : Nat → S → S
  | 0, s => s
  | n+1, s => step (advance step n s)

theorem repeated_period {S : Type} (step : S → S) (s : S) (period : Nat)
    (h : advance step period s = s) (n : Nat) :
    advance step (period+n) s = advance step n s := by
  induction n with
  | zero => exact h
  | succ n ih => exact congrArg step ih

#print axioms unary_pc_six_load_erasure
#print axioms repeated_period
end SixSlotMarkerBoundary
