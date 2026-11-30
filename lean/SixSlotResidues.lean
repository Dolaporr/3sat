import Std

namespace SixSlotResidues
abbrev R := Fin 8

def low (a : Nat) : R := ⟨a % 8, Nat.mod_lt _ (by decide)⟩

def put (m : Nat → W) (a : Nat) (v : W) := fun b => if b = a then v else m b

theorem project (a Q : Nat) (h : 8 ∣ Q) : a % Q % 8 = a % 8 :=
  Nat.mod_mod_of_dvd _ h

theorem mulLow (k x Q : Nat) (h : 8 ∣ Q) :
    low ((k*x)%Q) = low k * low x := by
  apply Fin.ext
  change (k*x)%Q%8 = (k%8*(x%8))%8
  rw [project _ _ h, Nat.mul_mod]

theorem putPreserves {P : W → Prop} {m : Nat → W} {a v}
    (hm : ∀ b, P (m b)) (hv : P v) : ∀ b, P (put m a v b) := by
  intro b
  unfold put
  split
  · exact hv
  · exact hm b
end SixSlotResidues
