import Std.Tactic.BVDecide
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A counting bound for affine-literal templates recognizing bitwise AND.
The assignment domain is abstract. Ordinary joint assignments with affine
literal truth values have the ternary operation given by XOR of three inputs.
-/

namespace WordAndDefect

abbrev Bits (n : Nat) := Fin n → Bool
abbrev Row := Bits 3

def mixBit (a b c : Bool) := (a ^^ b) ^^ c
def parity (r : Row) := (r 0 ^^ r 1) ^^ r 2
def accepts (r : Row) := ∃ i, r i = true

theorem odd_accepts {r : Row} (hp : parity r = true) : accepts r := by
  unfold accepts
  by_contra! hn
  simp [parity, hn] at hp

theorem parity_mix (a b c : Row) :
    parity (fun i => mixBit (a i) (b i) (c i)) =
    mixBit (parity a) (parity b) (parity c) := by
  dsimp only [mixBit, parity]
  bv_decide

structure Template (A : Type) (q s : Nat) where
  mix : A → A → A → A
  lit : A → Fin q → Row
  left : A → Bits s
  right : A → Bits s
  out : A → Bits s
  litMix a b c r i : lit (mix a b c) r i = mixBit (lit a r i) (lit b r i) (lit c r i)
  lMix a b c i : left (mix a b c) i = mixBit (left a i) (left b i) (left c i)
  rMix a b c i : right (mix a b c) i = mixBit (right a i) (right b i) (right c i)
  oMix a b c i : out (mix a b c) i = mixBit (out a i) (out b i) (out c i)

variable {A : Type} {q s h : Nat}

def bad (F : Template A q s) (a : A) : Finset (Fin q) :=
  Finset.univ.filter fun r => parity (F.lit a r) = false

abbrev Input (s : Nat) := Bits s × Bits s

def base (s : Nat) (i : Fin 3) : Input s :=
  (fun _ => decide (i = 1), fun _ => decide (i = 2))

/-- A shared translation through three specified AND inputs fixes both operands. -/
theorem rigid : ∀ a b c d e f : Bool,
    mixBit false e f = (mixBit false a b && mixBit false c d) →
    mixBit false e f = (mixBit true a b && mixBit false c d) →
    mixBit false e f = (mixBit false a b && mixBit true c d) →
    a = b ∧ c = d := by decide

/-- A finite label may record independent nonlinear constraints. Its role is
precisely to preserve the extra witness predicate when a same-label pair is
mixed into any valid anchor. No promise is made on other witnesses. -/
theorem count_with_label {Tag : Type} [Fintype Tag]
    (F : Template A q s) (lift : Input s → A) (label : Input s → Tag) (good : A → Prop)
    (covered : ∀ x, good (lift x))
    (stable : ∀ a x y, good a → label x = label y → good (F.mix a (lift x) (lift y)))
    (left : ∀ x, F.left (lift x) = x.1) (right : ∀ x, F.right (lift x) = x.2)
    (sat : ∀ x r, accepts (F.lit (lift x) r))
    (cheap : ∀ x, (bad F (lift x)).card ≤ h)
    (sound : ∀ a, good a → (∀ r, accepts (F.lit a r)) → (bad F a).card ≤ h →
      ∀ i, F.out a i = (F.left a i && F.right a i)) :
    4 ^ s ≤ ((∑ j : Fin (h+1), q.choose j.val) * 2^(3*h)) * Fintype.card Tag := by
  classical
  let anchor := fun i : Fin 3 => lift (base s i)
  let marks := fun i : Fin 3 => bad F (anchor i)
  let pick := fun (i : Fin 3) (r : ↥(marks i)) =>
    Classical.choose (sat (base s i) r.val)
  let Sparse := Σ j : Fin (h+1), { B : Finset (Fin q) // B.card = j.val }
  let Sig := (i : Fin 3) → ↥(marks i) → Bool
  let encode : Input s → (Sparse × Sig) × Tag := fun x =>
    ((⟨⟨_, Nat.lt_succ_of_le (cheap x)⟩, ⟨bad F (lift x), rfl⟩⟩,
     fun i r => F.lit (lift x) r.val (pick i r)), label x)
  have inj : Function.Injective encode := by
    intro x y eq
    have labelEq : label x = label y := congrArg Prod.snd eq
    have ids := congrArg Prod.fst eq
    have same : bad F (lift x) = bad F (lift y) :=
      congrArg (fun z : Sparse × Sig => z.1.2.val) ids
    have sig : ∀ (i : Fin 3) (r : ↥(marks i)),
        F.lit (lift x) r.val (pick i r) = F.lit (lift y) r.val (pick i r) :=
      fun i r => congrArg (fun z : Sparse × Sig => z.2 i r) ids
    have ps (r : Fin q) : parity (F.lit (lift x) r) = parity (F.lit (lift y) r) := by
      have hm : r ∈ bad F (lift x) ↔ r ∈ bad F (lift y) := by rw [same]
      simpa [bad] using hm
    have unchanged (i : Fin 3) (r : Fin q) :
        parity (F.lit (F.mix (anchor i) (lift x) (lift y)) r) = parity (F.lit (anchor i) r) := by
      rw [show F.lit (F.mix (anchor i) (lift x) (lift y)) r =
              fun j => mixBit (F.lit (anchor i) r j) (F.lit (lift x) r j)
                (F.lit (lift y) r j) from funext (F.litMix _ _ _ _),
            parity_mix, ps r]
      unfold mixBit
      bv_decide
    have cheapMix (i : Fin 3) : (bad F (F.mix (anchor i) (lift x) (lift y))).card ≤ h := by
      have sameRows : bad F (F.mix (anchor i) (lift x) (lift y)) = bad F (anchor i) := by
        ext r
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, unchanged]
      rw [sameRows]
      exact cheap (base s i)
    have stays (i : Fin 3) (r : Fin q) :
        accepts (F.lit (F.mix (anchor i) (lift x) (lift y)) r) := by
      by_cases hr : r ∈ marks i
      · let v : ↥(marks i) := ⟨r,hr⟩
        refine ⟨pick i v, ?_⟩
        have ht : F.lit (anchor i) r (pick i v) = true :=
          Classical.choose_spec (sat (base s i) r)
        rw [F.litMix, ht, sig i v]
        cases F.lit (lift y) r (pick i v) <;> rfl
      · apply odd_accepts
        have odd : parity (F.lit (anchor i) r) = true := by simpa [marks, bad] using hr
        exact (unchanged i r).trans odd
    have eqbits (j : Fin s) : x.1 j = y.1 j ∧ x.2 j = y.2 j := by
      have baseOut (i : Fin 3) : F.out (anchor i) j = false := by
        rw [sound _ (covered (base s i)) (sat (base s i)) (cheap (base s i)), show F.left (anchor i) = _ from left (base s i),
            show F.right (anchor i) = _ from right (base s i)]
        fin_cases i <;> rfl
      have rel (i : Fin 3) := sound (F.mix (anchor i) (lift x) (lift y)) (stable _ x y (covered (base s i)) labelEq)
        (stays i) (cheapMix i) j
      simp only [F.oMix, F.lMix, F.rMix, baseOut, show ∀ i, F.left (anchor i) = _ from
          fun i => left (base s i), show ∀ i, F.right (anchor i) = _ from
          fun i => right (base s i), left, right] at rel
      exact rigid _ _ _ _ _ _ (rel 0) (rel 1) (rel 2)
    exact Prod.ext (funext fun j => (eqbits j).1) (funext fun j => (eqbits j).2)
  have cap := Fintype.card_le_of_injective encode inj
  have sparseC : Fintype.card Sparse = ∑ j : Fin (h+1), q.choose j.val := by
    simp [Sparse, Fintype.card_sigma, Fintype.card_finset_len]
  have sigC : Fintype.card Sig ≤ 2^(3*h) := by
    calc
      Fintype.card Sig = ∏ i : Fin 3, 2^(marks i).card := by
        simp [Sig, Fintype.card_pi]
      _ ≤ ∏ _ : Fin 3, 2^h := Finset.prod_le_prod' fun i _ =>
        Nat.pow_le_pow_right (by decide) (cheap (base s i))
      _ = 2^(3*h) := by simp [Nat.pow_mul, Nat.mul_comm]
  have dom : Fintype.card (Input s) = 4^s := by
    simp [Input, Bits, ← Nat.mul_pow]
  rw [dom, Fintype.card_prod, Fintype.card_prod, sparseC] at cap
  exact cap.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ sigC))

/-- The affine-only bound has a single label and an unrestricted extra predicate. -/
theorem count_bound (F : Template A q s) (lift : Input s → A)
    (left : ∀ x, F.left (lift x) = x.1) (right : ∀ x, F.right (lift x) = x.2)
    (sat : ∀ x r, accepts (F.lit (lift x) r))
    (cheap : ∀ x, (bad F (lift x)).card ≤ h)
    (sound : ∀ a, (∀ r, accepts (F.lit a r)) → (bad F a).card ≤ h →
      ∀ i, F.out a i = (F.left a i && F.right a i)) :
    4 ^ s ≤ (∑ j : Fin (h+1), q.choose j.val) * 2^(3*h) := by
  simpa using count_with_label F lift (fun _ => ()) (fun _ => True) (fun _ => trivial)
    (fun _ _ _ _ _ => trivial) left right sat cheap (fun a _ => sound a)

def gateLegal (g : Row) : Prop := g 2 = (g 0 && g 1)

/-- Witnesses obey arbitrary simultaneous scalar AND equations. Record both
operands of every gate; its output is then known. This common label preserves
all three gate-wire values when the difference is added to any anchor. -/
theorem count_with_and_gates {r : Nat} (F : Template A q s) (lift : Input s → A)
    (gate : A → Fin r → Row)
    (gateMix : ∀ a b c t j, gate (F.mix a b c) t j =
      mixBit (gate a t j) (gate b t j) (gate c t j))
    (gateSat : ∀ x t, gateLegal (gate (lift x) t))
    (left : ∀ x, F.left (lift x) = x.1) (right : ∀ x, F.right (lift x) = x.2)
    (sat : ∀ x u, accepts (F.lit (lift x) u))
    (cheap : ∀ x, (bad F (lift x)).card ≤ h)
    (sound : ∀ a, (∀ t, gateLegal (gate a t)) →
      (∀ u, accepts (F.lit a u)) → (bad F a).card ≤ h →
      ∀ i, F.out a i = (F.left a i && F.right a i)) :
    4 ^ s ≤ ((∑ j : Fin (h+1), q.choose j.val) * 2^(3*h)) * 4^r := by
  let tag (x : Input s) : Bits r × Bits r :=
    (fun t => gate (lift x) t 0, fun t => gate (lift x) t 1)
  have stable (a : A) (x y : Input s) (ok : ∀ t, gateLegal (gate a t))
      (same : tag x = tag y) : ∀ t, gateLegal (gate (F.mix a (lift x) (lift y)) t) := by
    intro t
    have l := congrArg (fun p : Bits r × Bits r => p.1 t) same
    have h := congrArg (fun p : Bits r × Bits r => p.2 t) same
    change gate (lift x) t 0 = gate (lift y) t 0 at l
    change gate (lift x) t 1 = gate (lift y) t 1 at h
    have o : gate (lift x) t 2 = gate (lift y) t 2 := by
      rw [gateSat x t, gateSat y t, l, h]
    have cancel (u v : Bool) : mixBit u v v = u := by cases u <;> cases v <;> rfl
    unfold gateLegal
    rw [gateMix, gateMix, gateMix, o, l, h, cancel, cancel, cancel]
    exact ok t
  simpa [Bits, ← Nat.mul_pow] using count_with_label F lift tag
    (fun a => ∀ t, gateLegal (gate a t)) gateSat stable left right sat cheap sound

end WordAndDefect
