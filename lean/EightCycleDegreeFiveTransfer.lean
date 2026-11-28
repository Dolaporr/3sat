import Std

namespace EightCycleDegreeFiveTransfer

def table : List Nat := [
  7, 252, 16, 40, 19, 236, 75, 83, 195, 198, 154, 159, 141, 163, 203, 194,
  115, 155, 229, 81, 100, 197, 64, 160, 164, 35, 26, 112, 168, 146, 132, 77,
  220, 53, 138, 92, 142, 226, 30, 207, 157, 89, 126, 107, 133, 93, 86, 91,
  242, 59, 41, 27, 216, 95, 122, 87, 139, 46, 90, 85, 47, 123, 94, 119,
  51, 228, 241, 233, 202, 209, 210, 99, 11, 67, 212, 88, 184, 17, 71, 66,
  230, 153, 185, 205, 208, 247, 222, 219, 243, 249, 238, 223, 179, 253, 250, 171,
  0, 227, 248, 69, 54, 144, 162, 147, 124, 131, 254, 187, 43, 245, 218, 255,
  25, 79, 31, 114, 224, 221, 190, 215, 217, 211, 246, 213, 34, 235, 234, 237]

def suffixWitness : List Nat := [
  31, 43, 46, 47, 53, 54, 59, 69, 71, 75, 83, 90, 91, 92, 93, 94,
  95, 99, 115, 119, 122, 123, 138, 139, 142, 154, 155, 157, 159, 168, 171, 184,
  185, 187, 197, 198, 202, 207, 209, 210, 212, 215, 216, 219, 222, 223, 229, 230,
  233, 234, 235, 237, 238, 241, 242, 245, 246, 247, 248, 250, 252, 253, 254, 255]

def cover (n x : Nat) := (List.range n).all fun i =>
  x.testBit i || x.testBit ((i+1)%n)

def prefixWitness : List Nat := [
  11, 19, 26, 27, 30, 35, 43, 51, 59, 67, 75, 83, 88, 89, 90, 91,
  94, 95, 99, 115, 123, 131, 139, 147, 155, 157, 159, 163, 179, 187, 194, 195,
  202, 203, 205, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221,
  223, 226, 227, 228, 230, 233, 235, 243, 249, 255]

/-- A covered path can interact with its exterior only through its two ends. -/
def boundary (n x : Nat) : Option (Bool × Bool) :=
  if (List.range (n-1)).all (fun i => x.testBit i || x.testBit (i+1)) then
    some (x.testBit 0, x.testBit (n-1))
  else none

def coefficient (s : Nat) := ((List.range 128).filter fun x => (x &&& s) == x).foldl
  (fun a x => a ^^^ table[x]!) 0

def weight (s : Nat) := ((List.range 7).filter fun i => s.testBit i).length

def evaluate (x : Nat) := ((List.range 128).filter fun s => (s &&& x) == s).foldl
  (fun a s => a ^^^ coefficient s) 0

/-- All source masks have distinct eight-bit outputs with the same verdict. -/
theorem encoding :
    table.length = 128 ∧ table.Nodup ∧
    ∀ x : Fin 128, table[x.val]! < 256 ∧ cover 7 x.val = cover 8 table[x.val]! := by
  native_decide

/-- The displayed Boolean polynomial reconstructs the complete table. Its
    coefficient on the monomial with support mask 47 is nonzero. -/
theorem exact_degree :
    (∀ x : Fin 128, evaluate x.val = table[x.val]!) ∧
    (∀ s : Fin 128, 5 < weight s.val → coefficient s.val = 0) ∧
    weight 47 = 5 ∧ coefficient 47 = 133 := by native_decide

theorem path_state : ∀ x : Fin 128, boundary 7 x.val = boundary 8 table[x.val]! := by
  native_decide

def closePath (test : Bool → Bool → Bool) : Option (Bool × Bool) → Bool
  | none => false
  | some (a,b) => test a b

/-- Includes the closing edge when the exterior has no vertices, and every
    assignment of an exterior path when additional vertices are present. -/
theorem preserves_any_exterior (test : Bool → Bool → Bool) (x : Fin 128) :
    closePath test (boundary 7 x.val) = closePath test (boundary 8 table[x.val]!) :=
  congrArg (closePath test) (path_state x)

def witnesses := (List.range 256).filter fun x => prefixWitness.contains x || suffixWitness.contains x

theorem covers_lower_tests :
    suffixWitness.Nodup ∧ suffixWitness.length = 64 ∧ prefixWitness.Nodup ∧ prefixWitness.length = 58 ∧ witnesses.length = 94 ∧
    (witnesses.filter (cover 8)).length = 25 ∧ witnesses.all table.contains = true := by
  native_decide

def retained (x : Nat) := table[x]! % 128

def iterate : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => retained (iterate k x)

theorem exact_uniform_state_onset :
    (∀ x : Fin 128, iterate 38 x.val = iterate 14 x.val) ∧
    (iterate 37 8 ≠ iterate 13 8) := by
  native_decide

end EightCycleDegreeFiveTransfer
