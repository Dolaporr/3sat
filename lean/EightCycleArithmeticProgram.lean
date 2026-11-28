import Std

namespace EightCycleArithmeticProgram

inductive Reg where
  | x | y | z | lit (n : Fin 8)

inductive Op where
  | shl | shr | add | mul | band

inductive Expr where
  | reg (r : Reg)
  | op (k : Op) (a b : Reg)

inductive Cmp where
  | eq | lt | slt

inductive Tree where
  | leaf (answer : Bool)
  | branch (cmp : Cmp) (a b : Expr) (yes no : Tree)

def regValue (file : Fin 256) : Reg → Nat
  | .x => file.val % 8
  | .y => (file.val / 8) % 8
  | .z => file.val / 64
  | .lit v => v.val

def evalExpr (file : Fin 256) : Expr → Nat
  | .reg r => regValue file r
  | .op k a b =>
    let u := regValue file a
    let v := regValue file b
    match k with
    | .shl => (u <<< v) % 8
    | .shr => u >>> v
    | .add => (u+v) % 8
    | .mul => (u*v) % 8
    | .band => u &&& v

def compareWord : Cmp → Nat → Nat → Bool
  | .eq, a, b => a == b
  | .lt, a, b => decide (a < b)
  | .slt, a, b => decide ((a ^^^ 4) < (b ^^^ 4))

def aluCost : Expr → Nat
  | .reg _ => 0
  | .op .. => 1

def run (file : Fin 256) : Tree → Bool × Nat
  | .leaf a => (a,0)
  | .branch c a b yes no =>
    let child := if compareWord c (evalExpr file a) (evalExpr file b) then run file yes else run file no
    (child.1, 1 + aluCost a + aluCost b + child.2)

private def guard (c : Cmp) (a b : Expr) := Tree.branch c a b (.leaf true) (.leaf false)
private def x := Expr.reg .x
private def y := Expr.reg .y
private def z := Expr.reg .z
private def imm (v : Fin 8) := Expr.reg (.lit v)

def program : Tree :=
  .branch .lt (imm 4) y
    (.branch .slt (imm 6) x
      (.branch .eq (imm 6) y
        (guard .slt x (.op .shl (.lit 4) .z))
        (guard .lt (.op .shr (.lit 6) .x) z))
      (guard .lt (.op .add (.lit 3) .x) z))
    (.branch .slt z y
      (.branch .slt (imm 0) x
        (guard .eq (.op .mul .x .y) z)
        (guard .eq (.op .band .x .z) (imm 1)))
      (.branch .lt (imm 4) x
        (.branch .slt (imm 1) y
          (.branch .eq (imm 2) z (.leaf false) (.leaf true))
          (.leaf false))
        (.branch .slt x y
          (guard .slt (imm 1) x)
          (guard .slt (imm 2) y))))

def cover (file : Fin 256) : Bool :=
  (List.range 8).all fun i => file.val.testBit i || file.val.testBit ((i+1)%8)

/-- The three initial loads are charged on every input. Further on-path costs
    count every arithmetic operation and comparison, including a return guard. -/
theorem full_eight_bit_upper : ∀ f : Fin 256,
    (run f program).1 = cover f ∧ 3 + (run f program).2 ≤ 8 := by native_decide

theorem clock_histogram :
    ((List.finRange 256).filter (fun f => 3 + (run f program).2 == 7)).length = 69 ∧
    ((List.finRange 256).filter (fun f => 3 + (run f program).2 == 8)).length = 187 := by
  native_decide

end EightCycleArithmeticProgram
