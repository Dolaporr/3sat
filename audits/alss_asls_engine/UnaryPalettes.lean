import AddSubPalettes

namespace SixSlotUnary
open LangtonsAntArithRefinement SixSlotAddSub

inductive Direction | plus | minus

def rule (direction : Direction) : Rule :=
  match direction with | .plus => .plus | .minus => .minus

def translate (direction : Direction) (q k x : Nat) : Nat :=
  update (rule direction) q x k

theorem alignedOrbit (direction : Direction) (order : DualOrder) (vp vx : Tok)
    (d q k c : Nat) (hd : d ∣ q) (hq : 0 < q) (hk : k%d = 0) (hc : c%d = 0)
    (m : Nat → Nat) (hm : ∀ a, m a%d = 0) (n : Nat) :
    (runDual order vp vx c (fun _ x => translate direction q k x) n ⟨m,0,0⟩).p%d = 0 :=
  (dual_pred_run order vp vx c (fun _ x => translate direction q k x)
    (fun a => a%d = 0) hc
    (fun _ x _ hx => alignedUpdate (rule direction) d q x k hd hq hx hk)
    n ⟨m,0,0⟩ hm (Nat.zero_mod _) (Nat.zero_mod _)).2.1

theorem zeroTranslation (direction : Direction) (q x : Nat) :
    translate direction q 0 x = x%q := by
  cases direction <;> simp [translate, rule, update, subMod, Nat.add_mod_right]

theorem zeroStepPalette (direction : Direction) (order : DualOrder) (vp vx : Tok)
    (q c : Nat) (H : Nat → Prop) (h0 : H 0) (hc : H c)
    (canonical : ∀ x, H x → x < q) (m : Nat → Nat) (hm : ∀ a, H (m a)) (n : Nat) :
    H (runDual order vp vx c (fun _ x => translate direction q 0 x) n ⟨m,0,0⟩).p :=
  (dual_pred_run order vp vx c (fun _ x => translate direction q 0 x) H hc
    (fun _ x _ hx => by
      change H (translate direction q 0 x)
      rw [zeroTranslation, Nat.mod_eq_of_lt (canonical x hx)]
      exact hx)
    n ⟨m,0,0⟩ hm h0 h0).2.1


-- An early STORE only copies a register or the fixed marker. This keeps the
-- same invariant before the first LOAD, even when a partial entry runs A.
theorem prefixWrite {H : Nat → Prop} {m : Nat → Nat} (addr value : Nat)
    (hm : ∀ a, H (m a)) (hv : H value) : ∀ a, H (memWrite m addr value a) := by
  intro a
  by_cases ha : a = addr
  · simpa [memWrite,ha] using hv
  · simpa [memWrite,ha] using hm a

#print axioms alignedOrbit
#print axioms zeroStepPalette
end SixSlotUnary
