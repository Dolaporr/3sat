import Std

namespace FiveTickSentinel

-- Two selector cells at 2 and 3. Cell 4 is the zero sentinel.
-- The selected data address is 5 + index, with 0 ≤ index < 5.
def selectors (index : Nat) (reverse : Bool) : Nat × Nat :=
  if reverse then (5 + index, 4) else (4, 5 + index)

def word (index : Nat) (reverse flipped : Bool) (address : Nat) : Nat :=
  let pair := selectors index reverse
  if address == 2 then pair.1
  else if address == 3 then pair.2
  else if address == 5 + index then flipped.toNat
  else 0

def scenarios : List (Nat × Bool) :=
  (List.range 5).flatMap fun i => [(i, false), (i, true)]

-- A common first reply suffices for every possible choice of second address.
-- Both input rows in the witness then yield both of the same replies. Their
-- selected payloads are opposite. This allows free processing after each read.
def sameTwoReplies (first second : Nat) (row : Nat × Bool) : Bool :=
  let value := word row.1 row.2
  let chosenReply := if first == 2 || first == 3 then 4 else 0
  value false first == chosenReply &&
  value false first == value true first &&
  value false second == value true second

theorem some_first_reply_defeats_every_second_query :
    (List.range 16).all (fun first => (List.range 16).all
      (fun second => scenarios.any (sameTwoReplies first second))) = true := by
  native_decide

-- An argument below 16 denotes its literal address. Higher codes select
-- earlier loaded register values, in chronological order.
def address (arg : Nat) (registers : List Nat) : Nat :=
  if arg < 16 then arg else registers[arg - 16]?.getD 0

def threeLoads (a b c i : Nat) (reverse flipped : Bool) : Nat × Nat × Nat :=
  let read := word i reverse flipped
  let x := read a
  let y := read (address b [x])
  let z := read (address c [x, y])
  (x, y, z)

def missedEdge (a b c : Nat) (row : Nat × Bool) : Bool :=
  threeLoads a b c row.1 row.2 false == threeLoads a b c row.1 row.2 true

theorem every_three_load_schedule_misses_a_selected_bit :
    (List.range 16).all (fun a => (List.range 17).all
      (fun b => (List.range 18).all
        (fun c => scenarios.any (missedEdge a b c)))) = true := by
  native_decide

-- One actual comparison suffices after the four address/data loads.
theorem compare_selected_and_sentinel (x z reverse : Bool) :
    let pair := if reverse then (x, z) else (z, x)
    (pair.1 != pair.2) = Bool.xor x z := by
  cases x <;> cases z <;> cases reverse <;> rfl

-- The editable occurrence belongs to the new pivot t. The identity is
-- global over all old assignments, before imposing the fixed background.
theorem project_fresh_sign (u v p q edited : Bool) :
    (∃ t : Bool, ((t || u || p) && (!t || v || p) &&
      ((if edited then t else !t) || q || p)) = true) ↔
      ((u || v || p) && ((if edited then v else u) || q || p)) = true := by
  cases u <;> cases v <;> cases p <;> cases q <;> cases edited <;> decide

theorem one_physical_sign_bit :
    (0x2d ^^^ 0x0d : Nat) = 0x20 := by decide

end FiveTickSentinel
