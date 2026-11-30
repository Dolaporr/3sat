import SixSlotResidues

namespace SixSlotMarkerRegression
open SixSlotResidues

-- Modulo 16, initialize the only nonzero word to 8 at address 14.
-- Enter at the cursor STORE. Before the first LOAD both STOREs address zero.
def initial : Nat → Nat := put (put (fun a => if a = 14 then 8 else 0) 0 1) 0 4

def loads : Nat → Nat → (Nat → Nat) → List R
  | 0, _, _ => []
  | n+1, p, m =>
    let x := m p
    low p :: loads n ((x + 16 - p) % 16) (put (put m p 1) x 4)

theorem witnessed : loads 12 0 initial = [0,4,0,1,3,5,3,6,2,6,2,7] := by decide
theorem covers : ∀ r : R, r ∈ loads 12 0 initial := by decide

#print axioms covers
end SixSlotMarkerRegression
