import LangtonsAntArithRefinement
import SixSlotSingleMarkerMul

namespace SingleMarkerBridge
open LangtonsAntArithRefinement SixSlotSingleMarkerMul SixSlotResidues

/-- For all four upstream turn conventions, take the upstream ALU to be
    x ↦ kx mod Q. k and the STORE literal v are independent. -/
theorem upstreamTurns (order : DualOrder) (vp vx : Tok) (Q k v : Nat)
    (hQ : 8 ∣ Q) (m : Nat → Nat) (hm : ∀ a, m a % 8 = 0) :
    ∃ r : R, ∀ n, low (runDual order vp vx v (fun _ x => (k*x)%Q) n ⟨m,0,0⟩).p ≠ r := by
  obtain ⟨r,hr⟩ := missing (low k) (low v)
  refine ⟨r, fun n he => ?_⟩
  have h := dual_pred_run order vp vx v (fun _ x => (k*x)%Q)
    (fun z => good (low k) (low v) (low z)) (Or.inr (Or.inl rfl))
    (fun _ x _ hx => by
      change good (low k) (low v) (low ((k*x)%Q))
      rw [mulLow _ _ _ hQ]
      exact closed _ _ _ hx)
    n ⟨m,0,0⟩ (fun a => Or.inl (Fin.ext (hm a))) (Or.inl rfl) (Or.inl rfl)
  exact hr (he ▸ h.2.1)

#print axioms upstreamTurns
end SingleMarkerBridge
