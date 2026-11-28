import Std

namespace NineBitXorImageUpper

/-- Insert the XOR of low bits zero and one immediately after bit zero. -/
def insertXor (x : Nat) : Nat :=
  (x % 2) + 2 * (x.testBit 0 != x.testBit 1).toNat + 4 * (x / 2)

def cover (n file : Nat) : Bool :=
  (List.range n).all fun i => file.testBit i || file.testBit ((i+1)%n)

inductive Word where
  | x | y | z | imm (n : Fin 16)

inductive Op where
  | ror | band | add | mul

inductive Expr where
  | reg (r : Word)
  | op (k : Op) (a b : Word)

inductive Cmp where
  | eq | ult | slt

inductive Tree where
  | halt (answer : Bool)
  | branch (cmp : Cmp) (a b : Expr) (onTrue onFalse : Tree)

/-- Three four-bit direct loads from addresses zero, one and two. On a
nine-bit input the last word is zero-padded and has only one live bit. -/
def word (file : Nat) : Word → Nat
  | .x => file % 16
  | .y => (file >>> 4) % 16
  | .z => (file >>> 8) % 16
  | .imm n => n.val

def eval (file : Nat) : Expr → Nat
  | .reg r => word file r
  | .op k a b =>
    let u := word file a
    let v := word file b
    match k with
    | .ror =>
      let s := v % 4
      ((u >>> s) ||| (u <<< (4-s))) % 16
    | .band => u &&& v
    | .add => (u + v) % 16
    | .mul => (u * v) % 16

def compareWord : Cmp → Nat → Nat → Bool
  | .eq, a, b => a == b
  | .ult, a, b => a < b
  | .slt, a, b => (a ^^^ 8) < (b ^^^ 8)

def opCost : Expr → Nat
  | .reg _ => 0
  | .op .. => 1

/-- Every branch spends a comparison tick and one tick per arithmetic operand. -/
def run (file : Nat) : Tree → Bool × Nat
  | .halt answer => (answer, 0)
  | .branch cmp a b onTrue onFalse =>
    let child := if compareWord cmp (eval file a) (eval file b)
                 then run file onTrue else run file onFalse
    (child.1, 1 + opCost a + opCost b + child.2)

private def x := Expr.reg .x
private def y := Expr.reg .y
private def z := Expr.reg .z
private def lit (v : Fin 16) := Expr.reg (.imm v)
private def guard (c : Cmp) (a b : Expr) := Tree.branch c a b (.halt true) (.halt false)
private def rejectIf (c : Cmp) (a b : Expr) := Tree.branch c a b (.halt false) (.halt true)

def program : Tree :=
  .branch .ult x y
    (.branch .eq (lit 0) z
      (.branch .eq (lit 5) x
        (guard .ult (lit 12) (.op .ror .y (.imm 1)))
        (.branch .eq (lit 11) x (guard .ult (lit 12) y) (guard .eq (lit 13) x)))
      (.branch .slt (lit 3) x
        (guard .slt (lit 12) (.op .ror .y .y))
        (guard .ult (lit 8) (.op .band .x .y))))
    (.branch .eq (lit 0) z
      (.branch .ult (lit 10) y
        (.branch .ult (lit 13) x (.halt false) (rejectIf .eq (lit 12) y))
        (.branch .ult (lit 9) y (rejectIf .ult (lit 13) x) (.halt false)))
      (.branch .slt (lit 4) y
        (rejectIf .ult (lit 11) (.op .add .x .y))
        (guard .ult (.op .mul (.imm 5) .y) y)))

def ticks (file : Nat) := 3 + (run file program).2

theorem eight_steps_on_full_image : ∀ i : Fin 256,
    let f := insertXor i
    f < 512 ∧ cover 8 i = cover 9 f ∧ (run f program).1 = cover 9 f ∧ ticks f ≤ 8 := by
  native_decide

theorem full_image_histogram :
    ((List.range 256).filter fun i => ticks (insertXor i) == 7).length = 61 ∧
    ((List.range 256).filter fun i => ticks (insertXor i) == 8).length = 195 := by
  native_decide

theorem eight_steps_on_repeated_image : ∀ i : Fin 128,
    let f := insertXor (insertXor i)
    (run f program).1 = cover 7 i ∧ ticks f ≤ 8 := by native_decide

theorem repeated_image_histogram :
    ((List.range 128).filter fun i => ticks (insertXor (insertXor i)) == 7).length = 31 ∧
    ((List.range 128).filter fun i => ticks (insertXor (insertXor i)) == 8).length = 97 := by
  native_decide

end NineBitXorImageUpper
