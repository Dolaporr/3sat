import Std

namespace NineBitLocalInsertionClocks

/-- Word operands and the single-result numerical instructions used by the witnesses. -/
inductive Word where
  | x | y | z | lit (n : Fin 16)
  deriving DecidableEq

inductive Op where
  | band | bor | bxor | add | sub | mul | shl | shr | rol | ror | udiv | urem

inductive Expr where
  | word (a : Word)
  | alu (op : Op) (a b : Word)

inductive Guard where
  | eq | ult | slt

inductive Tree where
  | ret (value : Bool)
  | loadZ (body : Tree)
  | branch (test : Guard) (a b : Expr) (yes no : Tree)

def readWord (file : Nat) : Word → Nat
  | .x => file % 16
  | .y => (file / 16) % 16
  | .z => (file / 256) % 16
  | .lit n => n.val

def execute (file : Nat) : Expr → Nat
  | .word a => readWord file a
  | .alu op a b =>
    let x := readWord file a
    let y := readWord file b
    match op with
    | .band => x &&& y
    | .bor => x ||| y
    | .bxor => x ^^^ y
    | .add => (x+y)%16
    | .sub => (x+16-y)%16
    | .mul => (x*y)%16
    | .shl => (x <<< y)%16
    | .shr => x >>> y
    | .rol => ((x <<< (y%4)) ||| (x >>> (4-y%4)))%16
    | .ror => ((x >>> (y%4)) ||| (x <<< (4-y%4)))%16
    | .udiv => if y = 0 then 0 else x/y
    | .urem => if y = 0 then 0 else x%y

def aluCost : Expr → Nat
  | .word _ => 0
  | .alu .. => 1

def readsZ : Expr → Bool
  | .word a => a == .z
  | .alu _ a b => a == .z || b == .z

def usesThird : Tree → Bool
  | .ret _ => false
  | .loadZ _ => true
  | .branch _ a b l r => readsZ a || readsZ b || usesThird l || usesThird r

/-- Every use of the tail follows its direct load on this execution tree. -/
def ready (tailLoaded : Bool) : Tree → Bool
  | .ret _ => true
  | .loadZ body => !tailLoaded && ready true body
  | .branch _ a b l r =>
    (tailLoaded || !(readsZ a || readsZ b)) && ready tailLoaded l && ready tailLoaded r

def test : Guard → Nat → Nat → Bool
  | .eq, a, b => a == b
  | .ult, a, b => a < b
  | .slt, a, b => (a ^^^ 8) < (b ^^^ 8)

def run (f : Nat) : Tree → Bool × Nat
  | .ret v => (v, 0)
  | .loadZ body =>
    let c := run f body
    (c.1, 1+c.2)
  | .branch g a b l r =>
    let c := if test g (execute f a) (execute f b) then run f l else run f r
    (c.1, 1 + aluCost a + aluCost b + c.2)

/-- Directly load x and y and, if used anywhere in the tree, z. -/
def ticks (f : Nat) (t : Tree) : Nat := (if usesThird t then 3 else 2) + (run f t).2

def cover (n f : Nat) : Bool :=
  (List.range n).all fun j => f.testBit j || f.testBit ((j+1)%n)

def insertBit (f gap : Nat) (v : Bool) : Nat :=
  let place := 2^(gap+1)
  f%place + v.toNat*place + 2*place*(f/place)

def localBit (f gap : Nat) (useOr : Bool) : Bool :=
  let a := f.testBit gap
  let b := f.testBit ((gap+1)%8)
  if useOr then a || b else a != b

private def x := Expr.word .x
private def y := Expr.word .y
private def z := Expr.word .z
private def lit (n : Fin 16) := Expr.word (.lit n)
private def yes := Tree.ret true
private def no := Tree.ret false
private def br := Tree.branch

private def orGap0 : Tree :=
  br .ult y x
    (br .eq (lit 0) z
      (br .ult (lit 10) y
        (br .eq (lit 14) x no
          (br .eq (lit 12) y no yes))
        (br .ult (lit 9) y
          (br .eq (lit 14) x no yes) no))
      (br .slt (lit 4) y
        (br .ult (lit 12) (.alu .add .x .y) no yes)
        (br .ult (.alu .mul (.lit 5) .y) y yes no)))
    (br .eq (lit 0) z
      (br .slt (lit 6) x
        (br .slt (lit 1) (.alu .mul (.lit 9) .y) yes no)
        (br .eq (lit 11) x
          (br .eq (lit 12) y no yes)
          (br .ult (lit 14) x yes no)))
      (br .slt (lit 3) x
        (br .slt (lit 12) (.alu .ror .y .y) yes no)
        (br .ult (lit 8) (.alu .band .x .y) yes no)))

private def xorGap0 : Tree :=
  br .ult x y
    (br .eq (lit 0) z
      (br .eq (lit 5) x
        (br .ult (lit 12) (.alu .ror .y (.lit 1)) yes no)
        (br .eq (lit 11) x
          (br .ult (lit 12) y yes no)
          (br .eq (lit 13) x yes no)))
      (br .slt (lit 3) x
        (br .slt (lit 12) (.alu .ror .y .y) yes no)
        (br .ult (lit 8) (.alu .band .x .y) yes no)))
    (br .eq (lit 0) z
      (br .ult (lit 10) y
        (br .ult (lit 13) x no
          (br .eq (lit 12) y no yes))
        (br .ult (lit 9) y
          (br .ult (lit 13) x no yes) no))
      (br .slt (lit 4) y
        (br .ult (lit 11) (.alu .add .x .y) no yes)
        (br .ult (.alu .mul (.lit 5) .y) y yes no)))

private def orGap1 : Tree :=
  br .ult y x
    (br .eq (lit 0) z
      (br .slt (lit 11) y
        (br .ult (lit 12) (.alu .band .x .y) yes no)
        (br .slt y (.alu .rol (.lit 5) .x) no yes))
      (br .ult (lit 12) x
        (br .ult (lit 9) y
          (br .eq (lit 12) y no yes)
          (br .slt (lit 4) y yes no))
        (br .eq (lit 5) y
          (br .slt (lit 0) x yes no) no)))
    (br .eq (lit 0) z
      (br .slt (lit 6) x
        (br .slt (lit 1) (.alu .mul (.lit 9) .y) yes no)
        (br .ult (lit 14) (.alu .bor (.lit 2) .x) yes no))
      (br .slt (lit 1) x
        (br .slt (lit 12) (.alu .ror .y .y) yes no)
        (br .ult (lit 12) x yes no)))

private def xorGap1 : Tree :=
  br .ult x y
    (br .eq (lit 0) z
      (br .slt (lit 6) x
        (br .slt (.alu .rol (.lit 5) .y) y yes no)
        (br .eq (lit 11) x
          (br .ult (lit 12) y yes no)
          (br .ult (lit 12) x yes no)))
      (br .slt (lit 1) x
        (br .slt (.alu .rol (.lit 5) .y) y yes no)
        (br .slt (lit 11) x
          (br .ult (lit 12) x yes no)
          (br .eq (lit 12) y no yes))))
    (br .slt (lit 4) y
      (br .eq (lit 0) z no
        (br .slt (lit 0) x
          (br .eq (lit 6) y no yes)
          (br .eq (lit 12) x no yes)))
      (br .eq (lit 10) y
        (br .eq (lit 10) x
          (br .eq (lit 0) z no yes)
          (br .eq (lit 12) x no yes))
        (br .eq (lit 11) y
          (br .eq (lit 12) x no yes)
          (br .ult (lit 12) y yes no))))

private def orGap2 : Tree :=
  br .slt x y
    (br .ult (lit 11) x
      (br .eq (lit 0) z
        (br .eq (.alu .urem (.lit 13) .y) x yes no)
        (br .ult (lit 4) y
          (br .ult (lit 12) x yes no) no))
      (br .eq (lit 0) z
        (br .slt y (.alu .urem .x (.lit 11)) yes no)
        (br .ult (lit 9) x
          (br .ult (lit 3) y yes no) no)))
    (br .ult (lit 10) y
      (br .eq (lit 14) x
        (br .ult (lit 1) (.alu .rol .z .y) yes no)
        (br .ult (lit 12) x
          (br .eq (lit 12) y no yes)
          (br .eq (lit 11) x yes no)))
      (br .eq (lit 14) x
        (br .slt (.alu .ror (.lit 3) .z) y yes no)
        (br .ult (lit 9) y
          (br .ult (lit 12) x yes no) no)))

private def xorGap2 : Tree :=
  br .slt y x
    (br .ult x y
      (br .eq (lit 6) x
        (br .slt (.alu .ror (.lit 3) .z) y yes no)
        (br .ult (lit 4) x
          (br .ult (lit 9) y yes no) no))
      (br .eq (lit 10) y
        (br .eq (lit 14) x
          (br .eq (lit 0) z no yes)
          (br .ult (lit 12) x yes no))
        (br .slt (lit 3) y
          (br .eq (lit 0) z no yes)
          (br .ult (lit 12) y yes no))))
    (br .slt (lit 11) x
      (br .ult (lit 12) x
        (br .eq (lit 0) z
          (br .ult x y yes no)
          (br .ult (lit 4) y yes no))
        (br .slt (lit 4) (.alu .mul .x .z) yes no))
      (br .eq (lit 0) z
        (br .slt (.alu .urem (.lit 10) .y) x yes no)
        (br .ult (lit 9) x
          (br .ult (lit 3) y yes no) no)))

private def orGap3 : Tree :=
  br .ult x y
    (br .slt x y
      (br .slt (lit 12) x
        (br .eq (lit 0) z
          (br .eq (lit 13) x yes no)
          (br .ult (lit 4) x yes no))
        (br .slt z (.alu .ror (.lit 4) .x) no yes))
      (br .eq (lit 0) z
        (br .ult (lit 9) (.alu .rol .x .y) yes no)
        (br .ult (.alu .rol (.lit 8) .y) x yes no)))
    (br .slt (lit 3) y
      (br .slt (lit 12) x
        (br .ult (.alu .udiv (.lit 4) .y) z yes no)
        (br .eq (.alu .shr .x .z) (lit 5) yes no))
      (br .ult (lit 9) y
        (br .eq (lit 14) x
          (br .eq (lit 0) z no yes)
          (br .eq (lit 12) x no yes)) no))

private def xorGap3 : Tree :=
  br .ult y x
    (br .slt (lit 2) y
      (br .ult (lit 11) x
        (br .slt (.alu .shl (.lit 6) .z) x yes no)
        (br .ult (.alu .udiv (.lit 9) .x) z yes no))
      (br .ult (lit 9) y
        (br .eq (lit 14) x
          (br .eq (lit 0) z no yes)
          (br .eq (lit 12) x no yes)) no))
    (br .slt y x
      (br .eq (lit 0) z
        (br .ult (lit 9) (.alu .rol .x .y) yes no)
        (br .ult (.alu .rol (.lit 8) .y) x yes no))
      (br .slt (lit 12) x
        (br .eq (lit 0) z
          (br .eq (lit 13) x yes no)
          (br .ult (lit 4) x yes no))
        (br .slt z (.alu .ror (.lit 4) .x) no yes)))

private def orGap4 : Tree :=
  br .slt x y
    (br .eq (lit 0) z
      (br .eq (lit 11) x
        (br .ult (lit 7) y yes no)
        (br .eq (.alu .urem .x .y) (lit 13) yes no))
      (br .ult (lit 9) x
        (br .ult (lit 3) y
          (br .eq (lit 12) x no yes) no)
        (br .slt (.alu .urem (.lit 11) .y) x yes no)))
    (br .ult x y
      (br .eq (lit 6) x
        (br .eq (.alu .rol (.lit 2) .y) z yes no)
        (br .ult x (.alu .rol (.lit 10) .y) no yes))
      (br .ult (lit 8) y
        (br .eq (lit 14) x
          (br .eq (lit 0) z no yes)
          (br .eq (lit 12) x no yes))
        (br .ult (.alu .bxor (.lit 7) .y) z yes no)))

private def xorGap4 : Tree :=
  br .slt y x
    (br .ult x y
      (br .eq (lit 6) x
        (br .eq (.alu .band .y .z) (lit 0) no yes)
        (br .ult x (.alu .rol (.lit 10) .y) no yes))
      (br .ult (lit 8) y
        (br .eq (lit 14) x
          (br .eq (lit 0) z no yes)
          (br .ult (lit 12) x yes no))
        (br .eq (.alu .ror (.lit 2) .y) z yes no)))
    (br .eq (lit 0) z
      (br .eq (lit 11) x
        (br .ult (lit 6) y yes no)
        (br .ult x y
          (br .ult (lit 12) x yes no)
          (br .eq (lit 13) y yes no)))
      (br .ult (lit 9) x
        (br .ult (lit 3) y
          (br .eq (lit 12) x no yes) no)
        (br .eq (.alu .bor (.lit 5) .y) x yes no)))

private def orGap5 : Tree :=
  br .eq (lit 0) z
    (br .slt (lit 0) x
      (br .slt (lit 14) y
        (br .eq (.alu .bor (.lit 10) .x) y yes no)
        (br .eq (.alu .band .x .y) (lit 5) yes no))
      (br .ult x y
        (br .eq (lit 11) x
          (br .ult (lit 12) y yes no)
          (br .eq (lit 13) x yes no))
        (br .ult (lit 12) y
          (br .eq (lit 14) x no yes) no)))
    (br .ult (lit 12) y
      (br .ult (lit 9) x
        (br .eq (lit 12) x no yes)
        (br .slt (lit 4) x
          (br .eq (lit 14) y no yes) no))
      (br .ult (lit 9) x
        (br .slt (lit 1) y
          (br .eq (lit 12) x no yes) no)
        (br .slt (lit 4) x
          (br .slt (lit 6) y yes no) no)))

private def orGap6 : Tree :=
  br .slt (lit 14) x
    (br .ult (lit 12) y
      (br .eq (lit 6) x
        (br .eq (.alu .band .y .z) (lit 0) no yes)
        (br .ult x (.alu .rol (.lit 10) .y) no yes))
      (br .slt (lit 0) x
        (br .ult (lit 4) x
          (br .eq (lit 11) y yes no) no)
        (br .eq (.alu .bor (.lit 5) .y) x yes no)))
    (br .ult y x
      (br .ult (lit 11) y
        (br .eq (.alu .ror (.lit 2) .y) z yes no)
        (br .ult (lit 9) y
          (br .eq (lit 12) x no yes) no))
      (br .slt z (.alu .ror (.lit 4) .x)
        (br .eq (lit 13) x yes no)
        (br .eq (lit 12) y no yes)))

private def xorGap6 : Tree :=
  br .ult (lit 9) y
    (br .ult (lit 12) y
      (br .slt (lit 4) x
        (br .eq (lit 6) x no
          (br .eq (lit 14) y no yes))
        (br .ult (lit 12) (.alu .ror .x (.lit 1)) yes no))
      (br .ult (lit 9) x
        (br .ult (lit 1) (.alu .rol .z .x) yes no)
        (br .slt (lit 4) x
          (br .eq (lit 11) y yes no) no)))
    (br .ult (lit 10) x
      (br .slt (lit 4) y
        (br .eq (lit 12) x no yes) no)
      (br .slt (lit 4) x
        (br .slt (lit 6) (.alu .bor (.lit 2) .y) yes no)
        (br .slt (lit 4) y
          (br .ult (lit 9) x yes no) no)))

private def wrapProgram : Tree :=
  br .ult (lit 11) x
    (br .ult (lit 9) y
      (br .eq (lit 12) x no
        (br .eq (lit 12) y no yes))
      (br .eq (lit 13) x
        (br .slt (lit 4) y yes no)
        (br .slt (lit 4) y
          (br .ult (lit 14) x yes no) no)))
    (br .slt (lit 4) x
      (br .slt (lit 4) y
        (br .eq (lit 6) x no
          (br .eq (lit 6) y no yes))
        (br .ult (lit 12) (.alu .ror .y (.lit 1)) yes no))
      (br .ult x y
        (br .ult (lit 9) x
          (br .eq (lit 12) y no yes) no)
        (br .slt (lit 4) y
          (br .ult (lit 10) x yes no)
          (br .ult (lit 9) y yes no))))

private def xorGap5 : Tree :=
  br .ult y x
    (Tree.loadZ
      (br .eq (lit 0) z
        (br .slt (lit 11) y
          (br .ult (lit 12) (.alu .band .x .y) yes no)
          (br .ult z (.alu .band (.lit 1) .x) yes no))
        (br .slt (lit 1) y
          (br .ult (lit 9) x
            (br .eq (lit 12) x no yes) no)
          (br .slt (lit 11) y
            (br .ult (lit 12) y yes no)
            (br .eq (lit 12) x no yes)))))
    (br .slt (lit 4) x
      (br .eq (lit 6) x
        (Tree.loadZ
          (br .eq (.alu .band .y .z) (lit 0) no yes))
        (br .slt (lit 6) y
          (Tree.loadZ
            (br .eq (lit 0) z no yes))
          (br .ult (lit 10) y
            (br .eq (lit 12) y no yes) no)))
      (Tree.loadZ
        (br .eq (lit 10) x
          (br .ult (lit 1) (.alu .rol .z .y) yes no)
          (br .eq (lit 11) x
            (br .eq (lit 12) y no yes)
            (br .ult (lit 12) x yes no)))))

/-- This program ignores the ninth input bit for both possible values. Its
answer on any completion is precisely the cover verdict of the first eight. -/
theorem arbitrary_wrap_insertion :
    !usesThird wrapProgram ∧ ∀ (i : Fin 256) (b : Bool),
      let f := insertBit i 7 b
      (run f wrapProgram).1 = cover 8 i ∧ ticks f wrapProgram ≤ 7 := by
  native_decide

def wrapCount (k : Nat) : Nat :=
  ((List.range 512).filter fun f => ticks f wrapProgram == k).length

theorem wrap_histogram : [5,6,7].map wrapCount = [12,260,240] := by native_decide

/-- A four-entry Boolean rule is indexed by 2a+b. -/
def pairRule (t f gap : Nat) : Bool :=
  t.testBit (2*(f.testBit gap).toNat + (f.testBit ((gap+1)%8)).toNat)

theorem classify_rules : ∀ (t : Fin 16) (g : Fin 8),
    ((List.range 256).all fun f =>
      cover 9 (insertBit f g (pairRule t f g)) == cover 8 f) =
      (t.val == 6 || t.val == 14) := by native_decide


/-- The flag records whether the third direct load is charged up front. The
gap-five XOR program places it explicitly on paths which use the tail. -/
def program (gap : Fin 8) (useOr : Bool) : Bool × Tree :=
  match gap.val with
  | 0 => if useOr then (true, orGap0) else (true, xorGap0)
  | 1 => if useOr then (true, orGap1) else (true, xorGap1)
  | 2 => if useOr then (true, orGap2) else (true, xorGap2)
  | 3 => if useOr then (true, orGap3) else (true, xorGap3)
  | 4 => if useOr then (true, orGap4) else (true, xorGap4)
  | 5 => if useOr then (true, orGap5) else (false, xorGap5)
  | 6 => if useOr then (true, orGap6) else (true, xorGap6)
  | _ => (false, wrapProgram)

/-- The universal quantifier ranges over all 16 binary Boolean insertion rules.
For each rule preserving the verdict on this gap, the displayed native program
is well-loaded, returns the verdict on every actual image, and costs at most
eight executed instructions including its initial loads. -/
theorem every_endpoint_local_rule : ∀ (g : Fin 8) (rule : Fin 16),
    (∀ i : Fin 256, cover 9 (insertBit i g (pairRule rule i g)) = cover 8 i) →
      let p := program g (rule.val == 14)
      ready p.1 p.2 ∧ ∀ i : Fin 256,
        let f := insertBit i g (pairRule rule i g)
        f < 512 ∧ (run f p.2).1 = cover 9 f ∧ 2 + p.1.toNat + (run f p.2).2 ≤ 8 := by
  native_decide

def deferredCost (i : Nat) : Nat :=
  2 + (run (insertBit i 5 (localBit i 5 false)) xorGap5).2

theorem deferred_histogram :
    ([7,8].map fun k => ((List.range 256).filter fun i => deferredCost i == k).length) =
      [11,245] := by native_decide

/-- Deleting an arbitrary inserted bit recovers the original eight bits. -/
def removeInserted (file gap : Nat) : Nat :=
  let place := 2^(gap+1)
  file%place + place*(file/(2*place))

private def universalGap3 : Tree :=
  Tree.loadZ (br .eq (lit 0) z
    (br .slt (lit 4) x
      (br .ult (lit 11) y
        (br .ult (lit 13) y
          (br .eq (lit 6) x no yes) no)
        (br .ult (lit 9) y
          (br .eq (lit 6) x no yes) no))
      (br .ult (lit 12) x
        (br .ult (lit 9) y
          (br .eq (lit 14) x no yes) no)
        (br .ult (lit 9) y
          (br .eq (lit 11) x yes no) no)))
    (br .ult (lit 9) y
      (br .slt (lit 4) x
        (br .ult (lit 2) (.alu .rol (.lit 1) .y) yes no)
        (br .ult (.alu .mul (.lit 5) .x) x yes no))
      (br .ult (lit 9) x
        (br .slt (lit 3) y
          (br .eq (lit 12) x no yes) no)
        (br .slt x y
          (br .slt (lit 4) x yes no)
          (br .slt (lit 5) y yes no)))))

private def universalGap4 : Tree :=
  Tree.loadZ (br .slt y x
    (br .ult x y
      (br .eq (lit 6) x
        (br .eq (.alu .band .y .z) (lit 0) no yes)
        (br .ult x (.alu .rol (.lit 10) .y) no yes))
      (br .ult (lit 10) y
        (br .eq (lit 14) x
          (br .eq (lit 0) z no yes)
          (br .ult (lit 12) x yes no))
        (br .ult (.alu .bxor (.lit 5) .y) z yes no)))
    (br .eq (lit 0) z
      (br .ult (lit 12) x
        (br .ult (.alu .bxor (.lit 1) .x) y yes no)
        (br .ult x y
          (br .eq (lit 11) x yes no)
          (br .eq (lit 11) y yes no)))
      (br .ult (lit 9) x
        (br .ult (lit 4) y
          (br .eq (lit 12) x no yes) no)
        (br .slt (lit 4) x
          (br .eq (lit 6) y no yes) no))))


/-- The third gap recovers the old verdict even on a completion that changes the new verdict. -/
theorem every_completion_gap_three : ready false universalGap3 ∧
    ∀ (i : Fin 256) (bit : Bool), let f := insertBit i 3 bit
      (run f universalGap3).1 = cover 8 i ∧ 2 + (run f universalGap3).2 ≤ 8 := by
  native_decide

/-- The fourth gap requires agreement only on physically verdict-preserving completions. -/
theorem preserving_completions_gap_four : ready false universalGap4 ∧
    ∀ (i : Fin 256) (bit : Bool), let f := insertBit i 4 bit
      cover 9 f = cover 8 i →
        (run f universalGap4).1 = cover 9 f ∧ 2 + (run f universalGap4).2 ≤ 8 := by
  native_decide

theorem number_of_free_choices : ∀ g : Fin 8,
    ((List.range 256).filter fun i =>
      cover 9 (insertBit i g false) == cover 8 i &&
      cover 9 (insertBit i g true) == cover 8 i).length = 222 := by native_decide

/-- Complete nine-bit program and specialized first branch on the translated four-bit block. -/
private def completeNine : Tree :=
  Tree.loadZ (br .ult (lit 11) x
    (br .ult (lit 12) y
      (br .eq (lit 12) x no
        (br .eq (.alu .mul (.lit 8) .x) z no yes))
      (br .ult (lit 9) y
        (br .ult (lit 11) y no
          (br .eq (lit 14) x
            (br .eq (lit 0) z no yes)
            (br .ult (lit 12) x yes no)))
        (br .eq (lit 0) z no
          (br .slt (lit 4) y
            (br .ult (lit 12) x yes no) no))))
    (br .slt (lit 4) x
      (br .ult (lit 12) y
        (br .eq (lit 14) y no
          (br .eq (.alu .shr (.lit 6) .z) x no yes))
        (br .eq (lit 0) z
          (br .eq (lit 11) y
            (br .eq (lit 6) x no yes) no)
          (br .slt (lit 4) y
            (br .eq (lit 6) y no yes)
            (br .eq (lit 11) y yes no))))
      (br .ult x y
        (br .eq (lit 10) x
          (br .ult (lit 1) (.alu .rol .z .y) yes no)
          (br .ult (lit 9) x
            (br .ult (lit 12) y yes no) no))
        (br .eq (lit 0) z
          (br .ult (lit 9) y
            (br .ult (lit 10) x yes no) no)
          (br .slt (lit 4) y
            (br .ult (lit 9) x yes no)
            (br .ult (lit 9) y yes no))))))

private def quadraticAtTwo : Tree :=
  Tree.loadZ (br .ult x y
    (br .slt (lit 4) x
      (br .ult (lit 9) y
        (br .eq (.alu .shr (.lit 6) .z) x no yes)
        (br .ult y (.alu .ror (.lit 1) .z) yes no))
      (br .eq (lit 10) x
        (br .ult (lit 1) (.alu .rol .z .y) yes no)
        (br .eq (lit 11) x
          (br .ult (lit 12) y yes no)
          (br .ult (lit 12) x yes no))))
    (br .eq (lit 0) z
      (br .slt (lit 11) y
        (br .ult (lit 12) y
          (br .eq (lit 14) x no yes) no)
        (br .ult z (.alu .band (.lit 1) .x) yes no))
      (br .slt (lit 4) y
        (br .ult (.alu .mul (.lit 5) .x) x yes no)
        (br .slt (lit 11) y
          (br .ult (lit 12) y yes no)
          (br .eq (lit 12) x no yes)))))


theorem all_nine_bits_within_nine_steps : ready false completeNine ∧
    ∀ y : Fin 512, (run y completeNine).1 = cover 9 y ∧ 2+(run y completeNine).2 ≤ 9 := by
  native_decide

def quadraticChoice (x : Nat) (j : Fin 3) :=
  let table : Nat := match j.val with
    | 0 => 28512
    | 1 => 15420
    | _ => 53235
  table.testBit ((x/4)%16)

def selectedImage (x : Nat) (j : Fin 3) := insertBit x (j.val+2) (quadraticChoice x j)

private def specialized (j : Fin 3) := match j.val with
  | 0 => quadraticAtTwo
  | 1 => universalGap3
  | _ => universalGap4

def chooseImage (y : Nat) : Fin 3 :=
  if selectedImage (removeInserted y 2) 0 == y then 0
  else if selectedImage (removeInserted y 3) 1 == y then 1 else 2

/-- These three actual images, with the four-bit block beginning at source
position two, exhaust the full nine-bit range. Each individual image has an
eight-tick solver at the *same* target word width. -/
theorem three_easy_images_cover_all_512 :
    (∀ j : Fin 3, ready false (specialized j) ∧ ∀ x : Fin 256,
      let y := selectedImage x j
      y < 512 ∧ cover 9 y = cover 8 x ∧ (run y (specialized j)).1 = cover 9 y ∧
        2+(run y (specialized j)).2 ≤ 8) ∧
    (∀ y : Fin 512, let j := chooseImage y
      let x := removeInserted y (j.val+2)
      x < 256 ∧ selectedImage x j = y.val) := by native_decide

/-- Explicit upper bounds for the two pinned-tail continuation problems. -/
private def tail0Program : Tree :=
  br .ult (lit 11) x
    (br .eq (lit 13) x
      (br .ult (.alu .urem (.lit 12) .y) (.alu .add (.lit 6) .y) no yes)
      (br .ult (lit 11) y
        (br .ult (lit 14) x
          (br .ult (lit 12) y yes no) no)
        (br .eq (.alu .bor (.lit 5) .y) x yes no)))
    (br .slt (lit 4) x
      (br .ult (lit 12) y
        (br .eq (lit 6) x no
          (br .eq (lit 14) y no yes))
        (br .eq (lit 11) y
          (br .eq (lit 6) x no yes) no))
      (br .ult (lit 11) y
        (br .ult (lit 10) x
          (br .ult (lit 12) y yes no) no)
        (br .ult y x
          (br .ult (lit 9) y yes no)
          (br .ult (lit 10) x yes no))))

theorem pinned_tail_0_within_five : ready false tail0Program ∧
    ∀ i : Fin 256, let f := i.val + 0
      (run f tail0Program).1 = cover 9 f ∧ (run f tail0Program).2 ≤ 5 := by
  native_decide

private def tail1Program : Tree :=
  br .slt x y
    (br .slt (lit 11) x
      (br .slt (lit 4) x
        (br .ult (lit 6) y yes no)
        (br .ult (lit 4) y
          (br .ult (lit 12) x yes no) no))
      (br .ult (lit 9) x
        (br .ult (lit 4) y
          (br .eq (lit 12) y no yes) no) no))
    (br .ult (lit 10) x
      (br .ult (lit 9) y
        (br .eq (lit 12) y no
          (br .eq (lit 12) x no yes)) no)
      (br .ult (lit 9) y
        (br .ult x (.alu .rol (.lit 10) .y) no yes)
        (br .slt (lit 6) (.alu .bor (.lit 2) .y) yes no)))

theorem pinned_tail_1_within_five : ready false tail1Program ∧
    ∀ i : Fin 256, let f := i.val + 256
      (run f tail1Program).1 = cover 9 f ∧ (run f tail1Program).2 ≤ 5 := by
  native_decide

/-- Load the tail and dispatch after the two initial raw nibble loads. -/
private def tailFirstProgram := Tree.loadZ (br .eq z (lit 0) tail0Program tail1Program)

theorem tail_first_within_nine : ready false tailFirstProgram ∧
    ∀ f : Fin 512, (run f tailFirstProgram).1 = cover 9 f ∧
      2 + (run f tailFirstProgram).2 ≤ 9 := by
  native_decide

end NineBitLocalInsertionClocks
