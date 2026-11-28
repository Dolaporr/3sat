import Std.Tactic
import Std.Tactic.BVDecide

namespace AffineSelectorOrbit

abbrev Pair := Bool × Bool

def Safe (bank : List Pair) : Prop :=
  ∀ p m, (p, m) ∈ bank → p = false ∨ m = false

def Free (bank : List Pair) : Prop :=
  ∃ p, (p, false) ∈ bank

def evenFits (bank : List Pair) : Prop := Safe bank ∧ Free bank

def oddFits (bank : List Pair) (tip : Bool) : Prop :=
  Safe bank ∧ (Free bank ∨ tip = false)

/-- An even-length bank may copy any existing negative selector as the odd tip. -/
theorem copy_tip (bank : List Pair) (p m : Bool) (h : (p,m) ∈ bank) :
    oddFits bank m ↔ evenFits bank := by
  constructor
  · rintro ⟨safe, free | hm⟩
    · exact ⟨safe, free⟩
    · subst m
      exact ⟨safe, p, h⟩
  · rintro ⟨safe, free⟩
    exact ⟨safe, Or.inl free⟩

/-- The head here is the newest coordinate in each mask. -/
theorem complete_tip (bank : List Pair) (tip : Bool) :
    evenFits ((!tip, tip) :: bank) ↔ oddFits bank tip := by
  cases tip <;> simp [evenFits, oddFits, Safe, Free, List.mem_cons] <;> grind

def packedVerdict (n x : Nat) : Bool :=
  let k := n / 2
  let neg := x >>> k
  (x &&& neg &&& (2^k - 1) == 0) && (neg != 2^(n-k) - 1)

def extend (n x : Nat) : Nat :=
  let k := n / 2
  if n % 2 = 0 then x ||| (((x >>> (k + (1 - k % 2))) &&& 1) <<< n)
  else (x % 2^k) ||| ((1 - (x >>> (n-1))) <<< k) ||| ((x >>> k) <<< (k+1))

def orbit : Nat → Nat
  | 0 => 223014
  | r+1 => extend (21+r) (orbit r)

example : [orbit 0, orbit 1, orbit 5, orbit 11, orbit 43, orbit 44] =
    [223014, 446246, 18560806, 2832815910, 12297827383881586470, 12297827383881586470] := by
  decide

/-- The five-bit predecessor can certify its whole four-word prefix. -/
theorem prefix21 (tail : Fin 2) :
    packedVerdict 21 (223014 % 2^20 + tail.val * 2^20) = true := by
  revert tail
  decide

/-- At 65 bits the two-bit last word can take every legal value after nine
    seven-bit words have been checked. Full recognition therefore costs 18. -/
theorem prefix65 (tail : Fin 4) :
    packedVerdict 65 (12297827383881586470 % 2^63 + tail.val * 2^63) = true := by
  revert tail
  decide

namespace At26

abbrev W := BitVec 5

def verdict26 (a b c d e : W) (tip : BitVec 1) : Bool :=
  let x := tip ++ e ++ d ++ c ++ b ++ a
  let p := x.extractLsb' 0 13
  let m := x.extractLsb' 13 13
  (p &&& m == 0) && (m != 8191)

def gate26 (a b c d e : W) (tip : BitVec 1) : Bool :=
  ((if tip == 0 then a else b) == 6) && (b == 25) && (c == 13) && (d == 22) && (e == 17)

theorem sound26 (a b c d e : W) (tip : BitVec 1) :
    gate26 a b c d e tip = true → verdict26 a b c d e tip = true := by
  simp [gate26, verdict26, W]
  bv_decide

def verdict27 (a b c d e : W) (tip : BitVec 2) : Bool :=
  let x := tip ++ e ++ d ++ c ++ b ++ a
  (x.extractLsb' 0 13 &&& x.extractLsb' 13 13 == 0) && (x.extractLsb' 13 14 != 16383)

theorem sameCofactor (a b c d e : W) :
    verdict26 a b c d e 0 = verdict27 a b c d e 2 := by
  simp only [verdict26, verdict27]
  bv_decide

def gate27 (a b c d e : W) (tip : BitVec 2) : Bool :=
  let read := if tip == 0 then a else if tip == 1 then b else if tip == 2 then c else d
  (read == 13) && (a == 6) && (b == 25) && (d == 22) && (e == 17)

theorem sound27 (a b c d e : W) (tip : BitVec 2) :
    gate27 a b c d e tip = true → verdict27 a b c d e tip = true := by
  simp [gate27, verdict27, W]
  bv_decide

example : gate26 6 25 13 22 17 0 = true ∧ gate27 6 25 13 22 17 2 = true := by decide

end At26

namespace At64

def center : Nat := 12297827383881586470
def raw (i : Nat) := (center >>> (6*i)) % 64
def limit (i : Nat) := 2^(min 6 (64-6*i))
def replace (x i a : Nat) := x - (raw i <<< (6*i)) + (a <<< (6*i))

def predWord (b : Bool) : Nat := if b then 1 else 0

def wordOp (f a b : Nat) : Nat :=
  let sh := if f < 9 then b else b % 6
  let signedRight := if a < 32 then a >>> sh else 63 - ((63-a) >>> sh)
  let rot := if f = 12 then b % 6 else (6-b%6)%6
  (match f with
   | 0 => a &&& b | 1 => a ||| b | 2 => a ^^^ b
   | 3 => a+b | 4 => 64+a-b | 5 => a*b
   | 6 | 9 => a <<< sh | 7 | 10 => a >>> sh | 8 | 11 => signedRight
   | 12 | 13 => (a <<< rot) ||| (a >>> (6-rot))
   | 14 => predWord (a == b) | 15 => predWord (a < b)
   | 16 => predWord ((a ^^^ 32) < (b ^^^ 32))
   | 17 => predWord (a != b) | 18 => predWord (a >= b)
   | _ => predWord ((a ^^^ 32) >= (b ^^^ 32))) % 64

def edits : List (Nat × Nat) :=
  [(14,9),(3,8),(35,35),(4,13),(10,7),(21,7),(12,8),(4,60),
   (7,0),(10,9),(56,10),(10,0),(11,6),(9,0),(18,1)]

def singletonOK (i : Nat) : Bool :=
  (raw i >= 11 || raw i == i) &&
  (List.range (limit i)).any fun v => !(packedVerdict 64 (replace center i v))

def pairOK (i j : Nat) : Bool :=
  i == j || (List.range 20).all fun f =>
    let target := wordOp f (raw i) (raw j)
    let pinned := f >= 14 || (target < 11 && target != i && target != j)
    edits.any fun (a,b) =>
      a < limit i && b < limit j && !(packedVerdict 64 (replace (replace center i a) j b)) &&
      (!pinned || wordOp f a b == target)

theorem singleton_edits : (List.range 11).all singletonOK = true := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem two_source_edits : (List.range 11).all (fun i => (List.range 11).all (pairOK i)) = true := by
  decide

end At64

/-- A packing bound for disjoint feasible free components implies a time lower bound. -/
theorem componentClock (m paid free cap time : Nat) (hload : m + paid ≤ time)
    (hgraph : m ≤ paid + free) (hcap : free ≤ cap) : 2*m ≤ time + cap := by omega

/-- At most E small components can use distinct exceptional observations.
    All other free components have at least three sources. -/
theorem alternatingTailClock (m paid small large e time : Nat) (hload : m+paid ≤ time)
    (hgraph : m ≤ paid+small+large) (hdisjoint : small+3*large ≤ m)
    (hpin : small ≤ e) : 5*m ≤ 3*time+2*e := by omega

end AffineSelectorOrbit
