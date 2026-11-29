import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Counting exact scalar AND gates with free affine operations and auxiliary bits.

A single legal AND triple is encoded by its two independent input bits. Thus
`Word s` parametrizes *all* legal visible triples in the product of s gates.
A projected affine flat satisfies the ternary legality hypothesis below
because ternary XOR stays in the flat, including at nonzero affine offsets.
-/

namespace AndFlatBranchCover

abbrev Letter := Bool × Bool
abbrev Word (s : Nat) := Fin s → Letter
abbrev Bits (n : Nat) := Fin n → Bool

def mixBit (a b c : Bool) := (a ^^ b) ^^ c

def mixLegal (a b c : Letter) : Prop :=
  mixBit (a.1 && a.2) (b.1 && b.2) (c.1 && c.2) =
    (mixBit a.1 b.1 c.1 && mixBit a.2 b.2 c.2)

instance (a b c : Letter) : Decidable (mixLegal a b c) :=
  inferInstanceAs (Decidable (_ = _))

/-- Three distinct points of the one-coordinate graph have illegal ternary XOR. -/
theorem local_repetition : ∀ a b c : Letter, mixLegal a b c →
    a = b ∨ a = c ∨ b = c := by decide

/-- Applies even to an arbitrary subset whose ternary mixes are all legal. -/
theorem flat_card {s : Nat} (S : Finset (Word s))
    (legal : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ i, mixLegal (x i) (y i) (z i)) :
    S.card ≤ 2 ^ s := by
  classical
  let scope (i : Fin s) := S.image fun x => x i
  have size (i : Fin s) : (scope i).card ≤ 2 := by
    by_contra! hn
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
    rcases local_repetition _ _ _ (legal x hx y hy z hz i) with e | e | e
    · exact hab e
    · exact hac e
    · exact hbc e
  let encode : ↥S → ((i : Fin s) → ↥(scope i)) := fun x i =>
    ⟨x.val i, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
  have inj : Function.Injective encode := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  calc
    S.card ≤ Fintype.card ((i : Fin s) → ↥(scope i)) := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encode inj
    _ = ∏ i : Fin s, (scope i).card := by simp [Fintype.card_pi]
    _ ≤ ∏ _i : Fin s, 2 := Finset.prod_le_prod' fun i _ => size i
    _ = 2 ^ s := by simp

/-- The branch tag may be chosen separately for each visible input. Overlapping
projected branch sets are therefore permitted. -/
theorem branch_cover {s r : Nat} (tag : Word s → Bits r)
    (legal : ∀ x y z, tag x = tag y → tag x = tag z →
      ∀ i, mixLegal (x i) (y i) (z i)) : s ≤ r := by
  classical
  let fiber (b : Bits r) := Finset.univ.filter fun x => tag x = b
  have size (b : Bits r) : (fiber b).card ≤ 2 ^ s := by
    apply flat_card
    intro x hx y hy z hz
    simp [fiber] at hx hy hz
    exact legal x y z (hx.trans hy.symm) (hx.trans hz.symm)
  let encode : Word s → (Σ b : Bits r, ↥(fiber b)) := fun x =>
    ⟨tag x, ⟨x, by simp [fiber]⟩⟩
  have inj : Function.Injective encode := fun _ _ h =>
    congrArg (fun p : Σ b : Bits r, ↥(fiber b) => p.2.val) h
  have bound : 4 ^ s ≤ 2 ^ r * 2 ^ s := by
    calc
      4 ^ s = Fintype.card (Word s) := by simp [Word, Letter, Fintype.card_pi]
      _ ≤ Fintype.card (Σ b : Bits r, ↥(fiber b)) :=
        Fintype.card_le_of_injective encode inj
      _ = ∑ b : Bits r, (fiber b).card := by rw [Fintype.card_sigma]; simp
      _ ≤ ∑ _b : Bits r, 2 ^ s := Finset.sum_le_sum fun b _ => size b
      _ = 2 ^ r * 2 ^ s := by simp [Bits, Fintype.card_pi]
  have h4 : 4 ^ s = 2 ^ s * 2 ^ s := by rw [← Nat.mul_pow]
  rw [h4] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right bound (Nat.pow_pos (by decide : 0 < 2)))

/-- Every observation of a joint witness respects ternary XOR. Concrete
witnesses may assign every visible, auxiliary and gate-wire bit separately.
Arbitrarily many affine equations can be absorbed into the assignment domain:
their joint solution set is itself closed under ternary XOR. -/
structure GateSystem (A : Type*) (s r : Nat) where
  mix : A → A → A → A
  left : A → Bits s
  right : A → Bits s
  out : A → Bits s
  gateLeft : A → Bits r
  gateRight : A → Bits r
  gateOut : A → Bits r
  leftMix a b c i : left (mix a b c) i = mixBit (left a i) (left b i) (left c i)
  rightMix a b c i : right (mix a b c) i = mixBit (right a i) (right b i) (right c i)
  outMix a b c i : out (mix a b c) i = mixBit (out a i) (out b i) (out c i)
  gateLeftMix a b c i :
    gateLeft (mix a b c) i = mixBit (gateLeft a i) (gateLeft b i) (gateLeft c i)
  gateRightMix a b c i :
    gateRight (mix a b c) i = mixBit (gateRight a i) (gateRight b i) (gateRight c i)
  gateOutMix a b c i :
    gateOut (mix a b c) i = mixBit (gateOut a i) (gateOut b i) (gateOut c i)

variable {A : Type*} {s r : Nat}

def GateSystem.satisfies (F : GateSystem A s r) (a : A) : Prop :=
  ∀ j, F.gateOut a j = (F.gateLeft a j && F.gateRight a j)

theorem fixed_left : ∀ l a b c : Bool,
    mixBit (l && a) (l && b) (l && c) =
      (mixBit l l l && mixBit a b c) := by decide

/-- The nonlinear constraints alone may be arbitrary simultaneous scalar
AND equations. Soundness quantifies over every joint solution, including
unintended solutions. Completeness asks only for one witness per visible
input pair. No uniqueness, circuit acyclicity, or bound on auxiliary bits
is assumed. -/
theorem nonlinear_gate_count (F : GateSystem A s r)
    (sound : ∀ a, F.satisfies a → ∀ i, F.out a i = (F.left a i && F.right a i))
    (complete : ∀ x : Word s, ∃ a, F.satisfies a ∧
      (∀ i, F.left a i = (x i).1) ∧ (∀ i, F.right a i = (x i).2)) :
    s ≤ r := by
  classical
  choose lift sat left right using complete
  have value (x : Word s) (i : Fin s) :
      F.out (lift x) i = ((x i).1 && (x i).2) := by
    rw [sound _ (sat x), left, right]
  apply branch_cover (fun x => F.gateLeft (lift x))
  intro x y z hxy hxz i
  have ok : F.satisfies (F.mix (lift x) (lift y) (lift z)) := by
    intro j
    rw [F.gateOutMix, F.gateLeftMix, F.gateRightMix, sat x, sat y, sat z,
      ← congrFun hxy j, ← congrFun hxz j]
    exact fixed_left _ _ _ _
  have h := sound _ ok i
  rw [F.outMix, F.leftMix, F.rightMix, value, value, value, left, left, left,
    right, right, right] at h
  exact h

end AndFlatBranchCover
