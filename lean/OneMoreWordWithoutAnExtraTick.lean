import Std

namespace OneMoreWordWithoutAnExtraTick

-- Native unsigned eight-bit operations. Two modulo-count shifts and rotates
-- share the same public low three count bits.
def asr (a b : Nat) : Nat :=
  if a < 128 then a >>> b else 255 - ((255-a) >>> b)

def native (k a b : Nat) : Nat :=
  let j := b % 8
  match k with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ b
  | 3 => (a+b)%256
  | 4 => (256+a-b)%256
  | 5 => (a*b)%256
  | 6 => if b < 8 then (a <<< b)%256 else 0
  | 7 => a >>> b
  | 8 => asr a b
  | 9 => (a <<< j)%256
  | 10 => a >>> j
  | 11 => asr a j
  | 12 => ((a <<< j) ||| (a >>> (8-j))) % 256
  | 13 => ((a >>> j) ||| (a <<< (8-j))) % 256
  | 14 => (a == b).toNat
  | 15 => (decide (a < b)).toNat
  | 16 => (decide ((a ^^^ 128) < (b ^^^ 128))).toNat
  | 17 => (a != b).toNat
  | 18 => (decide (a ≥ b)).toNat
  | 19 => (decide ((a ^^^ 128) ≥ (b ^^^ 128))).toNat
  | 20 => if b == 0 then 0 else a/b
  | 21 => if b == 0 then 255 else a/b
  | 22 => if b == 0 then 0 else a%b
  | _ => if b == 0 then a else a%b

structure Col where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving BEq, Hashable, Repr

def x : Col := ⟨16,22,25,27,29⟩
def want : Col := ⟨64,6,128,2,4⟩
def lit (k : Nat) : Col := ⟨k,k,k,k,k⟩

def gate (k : Nat) (u v : Col) : Col :=
  ⟨native k u.a v.a, native k u.b v.b, native k u.c v.c,
   native k u.d v.d, native k u.e v.e⟩

def mask (u v : Col) : Nat :=
  (u.a == v.a).toNat + 2*(u.b == v.b).toNat + 4*(u.c == v.c).toNat +
    8*(u.d == v.d).toNat + 16*(u.e == v.e).toNat

def raw : Array Col := ((Array.range 256).map lit).push x

def first (ops : Array Nat) : Array Col := Id.run do
  let mut choices : Std.HashSet Col := {}
  for v in raw do
    for k in ops do
      choices := choices.insert (gate k x v)
      choices := choices.insert (gate k v x)
  return choices.toArray

def covers (m s : Nat) : Bool := s &&& m == s

-- Each of the five selectors asks for a different physical address.
def twoReadsOrOneAddress (hits : Array Nat) (s : Nat) : Bool :=
  (Array.range 5).any (fun i => (Array.range 5).any (fun j =>
    covers ((1 <<< i) ||| (1 <<< j)) s)) || hits.any (fun m => covers m s)

def cutsAndLiteral : Bool := Id.run do
  let hits := (first (Array.range 24)).map (mask want)
  for h in hits do
    if (Array.range 5).any (fun i => covers (h ||| (1 <<< i)) 31) then
      return false
  for v in first #[14,15,16,17,18,19] do
    let m := mask (lit 1) v
    if twoReadsOrOneAddress hits m && twoReadsOrOneAddress hits (m ^^^ 31) then
      return false
  return true

theorem five_selectors_defeat_literal_and_branch_covers : cutsAndLiteral = true := by
  native_decide

-- Compare lane by lane to avoid constructing all second-stage words.
def correctAddress (k : Nat) (u v : Col) : Bool :=
  native k u.a v.a == want.a && native k u.b v.b == want.b &&
  native k u.c v.c == want.c && native k u.d v.d == want.d &&
  native k u.e v.e == want.e

def twoGates : Bool := Id.run do
  for v in first (Array.range 24) do
    for u in (raw.push v) do
      for k in [:24] do
        if correctAddress k u v || correctAddress k v u then return false
  return true

theorem five_selectors_defeat_two_native_address_operations : twoGates = true := by
  native_decide

def addr (a : Nat) : Nat := if a % 8 < 2 then 64 <<< (a%8) else (a &&& 6)

theorem exactly_one_sentinel : (Array.range 256).all (fun a =>
    let u := native 0 a 6
    let v := native 9 64 a
    ((u == 0) != (v == 0)) && (u ||| v == addr a)) = true := by native_decide

def verdict (b : Nat) : Bool := decide ((b+1)%256 < 128)

theorem high_pin_flips_every_payload : (Array.range 256).all (fun b =>
    (verdict b != decide ((b+129)%256 < 128))) = true := by native_decide

theorem translated_half_is_not_a_final_branch :
    (Array.range 256).all (fun c => (#[14,15,16,17,18,19]).all (fun k =>
     (Array.range 256).any (fun b => native k b c != (verdict b).toNat) &&
     (Array.range 256).any (fun b => native k c b != (verdict b).toNat))) = true := by
  native_decide

end OneMoreWordWithoutAnExtraTick
