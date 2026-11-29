import Std

namespace DenseSatFiberCounts

/-- Coordinates in the binary basis (1, omega), with omega² = omega + 1. -/
abbrev K := Bool × Bool

private def add (x y : K) : K := (xor x.1 y.1, xor x.2 y.2)

private def mul (x y : K) : K :=
  (xor (x.1 && y.1) (x.2 && y.2),
   xor (xor (x.1 && y.2) (x.2 && y.1)) (x.2 && y.2))

private def omegaElt : K := (false, true)
private def omegaSq : K := (true, true)
private def chi (x : K) : Int := if x.2 then -1 else 1

/-- The three nontrivial character terms in the Walsh sum on a fiber. -/
theorem threeCharacters (c d : K) :
    chi (add c d) +
    chi (add (mul omegaElt c) (mul omegaSq d)) +
    chi (add (mul omegaSq c) (mul omegaElt d)) =
      (if d = mul c c then 3 else -1) := by
  obtain ⟨a,b⟩ := c
  obtain ⟨e,f⟩ := d
  cases a <;> cases b <;> cases e <;> cases f <;> decide

private theorem partitionDivisible (u : Nat) (dimensions : List Nat)
    (allLarge : ∀ e ∈ dimensions, u ≤ e) :
    2^u ∣ (dimensions.map (fun e => (2 : Nat)^e)).sum := by
  induction dimensions with
  | nil => exact Nat.dvd_zero _
  | cons e rest ih =>
    apply Nat.dvd_add
    · exact Nat.pow_dvd_pow _ (allLarge e (by simp))
    · exact ih (fun i hi => allLarge i (List.mem_cons_of_mem e hi))

/-- Any verdict whose point count has exact 2-valuation u must have a
    leaf of binary dimension at most u in every affine leaf partition. -/
theorem smallLeaf (u j : Nat) (dimensions : List Nat)
    (count : (dimensions.map (fun e => (2 : Nat)^e)).sum = 2^u * (2*j+1)) :
    ∃ e ∈ dimensions, e ≤ u := by
  by_cases found : ∃ e ∈ dimensions, e ≤ u
  · exact found
  · exfalso
    have large : ∀ e ∈ dimensions, u+1 ≤ e := by
      intro e member
      by_cases small : e ≤ u
      · exact False.elim (found ⟨e, member, small⟩)
      · omega
    obtain ⟨k, hk⟩ := partitionDivisible (u+1) dimensions large
    rw [count, Nat.pow_succ, Nat.mul_assoc] at hk
    have oddEven := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) hk
    omega

/-- Offset from the number of bits on one side in the certificate table. -/
private def excess (zeroTarget zeroPoint equal : Bool) : Int :=
  if zeroTarget || zeroPoint then 0 else if equal then 1 else -1

/-- An extension with the same equality verdict changes the pointwise
    certificate by twice the number of planes, up to one bit in either direction. -/
theorem successorBound (j : Int) (equal oldT oldZ newT newZ : Bool) :
    2*j - 1 ≤ 2*j + excess newT newZ equal - excess oldT oldZ equal ∧
    2*j + excess newT newZ equal - excess oldT oldZ equal ≤ 2*j+1 := by
  cases equal <;> cases oldT <;> cases oldZ <;> cases newT <;> cases newZ <;>
    simp [excess] <;> omega

end DenseSatFiberCounts
