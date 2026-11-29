import Std

namespace EightElementMatrixJets

structure Jet where
  lo : Bool
  mid : Bool
  hi : Bool
  deriving DecidableEq

def zero : Jet := ⟨false, false, false⟩
def one : Jet := ⟨true, false, false⟩

def add (a b : Jet) : Jet := ⟨a.lo ^^ b.lo, a.mid ^^ b.mid, a.hi ^^ b.hi⟩
def mul (a b : Jet) : Jet :=
  ⟨a.lo && b.lo, (a.lo && b.mid) ^^ (a.mid && b.lo),
   (a.lo && b.hi) ^^ (a.mid && b.mid) ^^ (a.hi && b.lo)⟩

def shift (a : Jet) (delta : Bool) : Jet := { a with hi := a.hi ^^ delta }

theorem onlyIdempotents (x : Jet) : mul x x = x ↔ x = zero ∨ x = one := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

theorem squareOfDirection (a b : Bool) :
    mul ⟨false,a,false⟩ ⟨false,b,false⟩ = ⟨false,false,a && b⟩ := by
  cases a <;> cases b <;> decide

/-- The Frobenius-corrected product agrees in the first-order quotient
    and has no t² value on two pure t inputs. -/
def shadow (a b : Jet) : Jet :=
  add (add (mul (mul a a) b) (mul a (mul b b))) (mul (mul a a) (mul b b))

theorem firstOrderShadow (a b : Jet) :
    (shadow a b).lo = (mul a b).lo ∧ (shadow a b).mid = (mul a b).mid := by
  rcases a with ⟨x,y,z⟩
  rcases b with ⟨u,v,w⟩
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases w <;> decide

theorem shadowFailsAtSecondOrder :
    shadow ⟨false,true,false⟩ ⟨false,true,false⟩ ≠
    mul ⟨false,true,false⟩ ⟨false,true,false⟩ := by decide

theorem shiftedAdd (a b : Jet) (u v : Bool) :
    add (shift a u) (shift b v) = shift (add a b) (u ^^ v) := by
  simp only [shift, add, Jet.mk.injEq, true_and]
  bv_decide

theorem shiftedMul (a b : Jet) (u v : Bool) :
    mul (shift a u) (shift b v) = shift (mul a b) ((a.lo && v) ^^ (b.lo && u)) := by
  simp only [shift, mul, Jet.mk.injEq, true_and]
  bv_decide

inductive Expr where
  | const (value : Jet)
  | var (id : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)

def eval (x : Nat → Jet) : Expr → Jet
  | .const v => v
  | .var i => x i
  | .add a b => add (eval x a) (eval x b)
  | .mul a b => mul (eval x a) (eval x b)

def tangent (x : Nat → Jet) (v : Nat → Bool) : Expr → Bool
  | .const _ => false
  | .var i => v i
  | .add a b => tangent x v a ^^ tangent x v b
  | .mul a b => ((eval x a).lo && tangent x v b) ^^ ((eval x b).lo && tangent x v a)

theorem polynomialOnSocle (x : Nat → Jet) (v : Nat → Bool) (e : Expr) :
    eval (fun i => shift (x i) (v i)) e = shift (eval x e) (tangent x v e) := by
  induction e with
  | const a => simp [eval, shift, tangent]
  | var i => rfl
  | add a b ia ib => simp only [eval, tangent, ia, ib, shiftedAdd]
  | mul a b ia ib => simp only [eval, tangent, ia, ib, shiftedMul]

theorem tangentAdd (x : Nat → Jet) (v w : Nat → Bool) (e : Expr) :
    tangent x (fun i => v i ^^ w i) e = (tangent x v e ^^ tangent x w e) := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | add a b ia ib =>
    simp only [tangent, ia, ib]
    bv_decide
  | mul a b ia ib =>
    simp only [tangent, ia, ib]
    bv_decide

def base (_ : Nat) : Jet := zero

def dir (v : Nat → Bool) (i : Nat) : Jet := ⟨false, v i, false⟩

theorem directionCoefficients (v : Nat → Bool) (e : Expr) :
    (eval (dir v) e).lo = (eval base e).lo ∧
    (eval (dir v) e).mid = ((eval base e).mid ^^ tangent base v e) := by
  induction e with
  | const _ => simp [eval, tangent]
  | var _ => simp [eval, tangent, base, dir, zero]
  | add a b ia ib =>
    simp only [eval, add, tangent, ia.1, ia.2, ib.1, ib.2]
    bv_decide
  | mul a b ia ib =>
    simp only [eval, mul, tangent, ia.1, ia.2, ib.1, ib.2]
    bv_decide

/-- The two new products at a multiplication gate have one input from each direction. -/
def mixed (u v : Nat → Bool) : Expr → Bool
  | .const _ | .var _ => false
  | .add a b => mixed u v a ^^ mixed u v b
  | .mul a b => ((eval base a).lo && mixed u v b) ^^ ((eval base b).lo && mixed u v a) ^^
      (tangent base u a && tangent base v b) ^^ (tangent base v a && tangent base u b)

/-- The four actual evaluations of any-degree expression isolate the formal cross coefficient. -/
theorem pureDirectionsMixed (u v : Nat → Bool) (e : Expr) :
    (eval (dir (fun i => u i ^^ v i)) e).hi =
      ((eval (dir u) e).hi ^^ (eval (dir v) e).hi ^^ (eval base e).hi ^^ mixed u v e) := by
  induction e with
  | const _ => simp only [eval, mixed]; bv_decide
  | var _ => rfl
  | add a b ia ib =>
    simp only [eval, add, mixed, ia, ib]
    bv_decide
  | mul a b ia ib =>
    simp only [eval, mul, mixed, ia, ib, (directionCoefficients _ _).1,
      (directionCoefficients _ _).2, tangentAdd]
    bv_decide

/-- Integral alternating sum over all Boolean vertices of a coordinate cube. -/
def cubeDifference : Nat → (List Bool → Int) → Int
  | 0, f => f []
  | n+1, f => cubeDifference n (fun xs => f (true :: xs)) -
      cubeDifference n (fun xs => f (false :: xs))

theorem cubeDifferenceExt (n : Nat) (f g : List Bool → Int)
    (same : ∀ xs, xs.length = n → f xs = g xs) : cubeDifference n f = cubeDifference n g := by
  induction n generalizing f g with
  | zero => exact same [] rfl
  | succ n ih =>
    simp only [cubeDifference]
    rw [ih (fun xs => f (true :: xs)) (fun xs => g (true :: xs)) (by
      intro xs hx; exact same _ (by simp [hx]))]
    rw [ih (fun xs => f (false :: xs)) (fun xs => g (false :: xs)) (by
      intro xs hx; exact same _ (by simp [hx]))]

theorem cubeDifferenceOnConstantFace (n : Nat) (f : List Bool → Int) (c : Int)
    (constant : ∀ xs, xs.length = n+1 → f xs = c) : cubeDifference (n+1) f = 0 := by
  rw [cubeDifferenceExt (n+1) f (fun _ => c) constant]
  simp [cubeDifference]

end EightElementMatrixJets
