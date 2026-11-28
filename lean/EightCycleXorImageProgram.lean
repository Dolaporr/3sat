import Std

namespace EightCycleXorImageProgram

def insertXor (x : Nat) : Nat :=
  (x % 2) + (if x.testBit 0 != x.testBit 1 then 2 else 0) + 4*(x/2)

def cover (n r : Nat) := (List.range n).all fun i =>
  r.testBit i || r.testBit ((i+1)%n)

inductive Cmp where | eq | ult | slt
inductive Tree where
  | halt (answer : Bool)
  | load (address : Fin 3) (child : Tree)
  | branch (cmp : Cmp) (a b : Fin 11) (yes no : Tree)

def value (row : Nat) (a : Fin 11) :=
  if a.val < 3 then (row >>> (3*a.val)) % 8 else a.val - 3

def available (loaded : Nat) (a : Fin 11) := decide (a.val ≥ 3) || loaded.testBit a.val

def test : Cmp → Nat → Nat → Bool
  | .eq, a, b => a == b
  | .ult, a, b => decide (a < b)
  | .slt, a, b => decide ((a ^^^ 4) < (b ^^^ 4))

/-- Fails on a read of an unloaded register. Each successful step consumes
    exactly one tick and uses fixed addresses only. -/
def run (r : Nat) : Tree → Nat → Nat → Option Bool
  | .halt a, _, _ => some a
  | .load _ _, 0, _ | .branch _ _ _ _ _, 0, _ => none
  | .load a child, k+1, loaded => run r child k (loaded ||| (1 <<< a.val))
  | .branch c a b yes no, k+1, loaded =>
    if !(available loaded a && available loaded b) then none
    else if test c (value r a) (value r b) then run r yes k loaded else run r no k loaded

def program : Tree :=
  .load 0 (.branch .eq 0 6
      (.load 1 (.branch .eq 0 1
          (.load 2 (.branch .eq 0 2
              (.halt true)
              (.branch .eq 2 3
                (.halt false)
                (.branch .eq 2 4
                  (.halt true)
                  (.halt false)))))
          (.branch .eq 1 8
            (.load 2 (.branch .eq 0 2
                (.halt true)
                (.branch .eq 2 3
                  (.halt false)
                  (.halt true))))
            (.branch .eq 1 10
              (.load 2 (.branch .eq 2 3
                  (.halt false)
                  (.halt true)))
              (.halt false)))))
      (.load 1 (.branch .ult 1 0
          (.branch .slt 1 5
            (.branch .eq 1 8
              (.load 2 (.branch .ult 2 5
                  (.halt false)
                  (.halt true)))
              (.halt false))
            (.load 2 (.branch .eq 2 4
                (.branch .eq 0 8
                  (.halt true)
                  (.halt false))
                (.branch .eq 2 6
                  (.halt true)
                  (.halt false)))))
          (.branch .eq 0 3
            (.halt false)
            (.branch .eq 0 8
              (.load 2 (.branch .eq 2 3
                  (.halt false)
                  (.halt true)))
              (.load 2 (.branch .ult 2 5
                  (.halt false)
                  (.halt true))))))))

theorem whole_cube_encoded_correctly :
    (∀ x : Fin 128, cover 7 x.val = cover 8 (insertXor x.val)) ∧
    (∀ x y : Fin 128, insertXor x.val = insertXor y.val → x = y) ∧
    (∀ y : Fin 256, ((List.range 128).any (fun x => insertXor x == y.val))
        = [0,3,5,6].contains (y.val % 8)) := by native_decide

theorem direct_upper : ∀ x : Fin 128,
    run (insertXor x.val) program 8 0 = some (cover 7 x.val) := by native_decide

theorem two_insertions_repeat_the_second_source_bit : ∀ x : Fin 128,
    (insertXor (insertXor x.val)).testBit 1 = x.val.testBit 1 := by native_decide

end EightCycleXorImageProgram
