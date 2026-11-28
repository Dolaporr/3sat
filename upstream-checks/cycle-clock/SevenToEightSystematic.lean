import HistoricalQuadraticContinuation
import CompleteSevenCycleClock

namespace SevenToEightSystematic
open CompleteSevenCycleClock (Program Arg run)

def source (i : Fin 16) : Nat := HistoricalQuadraticContinuation.endpoint[i.val]!

/-- Insert immediately after gap g, counting positions from the physical low bit. -/
def insert (g x : Nat) (b : Bool) : Nat :=
  let place := 2 ^ (g + 1)
  x % place + place * (b.toNat + 2 * (x / place))

def budget (g : Nat) : Nat := if g < 3 then 5 else 6

private def x : Arg := .reg 0
private def y : Arg := .reg 1
private def z : Arg := .reg 2
private def lx := Program.ld 0 (.imm 0)
private def ly := Program.ld 1 (.imm 1)
private def lz := Program.ld 2 (.imm 2)
open CompleteSevenCycleClock.Program (br yes no)

/-- Programs 0..4 cover all admissible rows in gaps 0..5 (0 and 1 share a
program). The last five suffice for every pointwise choice in the wrap gap. -/

private def program0 : Program :=
  lz (br .eq z (.imm 2)
    (ly (br .eq y (.imm 4) no
      (br .eq y (.imm 7) no yes)))
    (br .eq z (.imm 1)
      (ly (br .ult y (.imm 5) no yes))
      (lx (br .eq x (.imm 6) yes no))))

private def program1 : Program :=
  lz (br .eq z (.imm 2)
    (lx (br .eq x z no
      (br .eq x (.imm 4) no yes)))
    (br .eq z (.imm 1)
      (ly (br .ult y (.imm 5) no yes))
      (lx (br .eq x (.imm 2) yes no))))

private def program2 : Program :=
  lx (lz (br .eq z (.imm 1)
    (ly (br .eq y (.imm 6)
      (br .eq x (.imm 3) no yes)
      (br .ult y (.imm 5) no yes)))
    (br .eq x z no
      (br .eq z (.imm 2)
        (br .eq x (.imm 4) no yes)
        (br .eq x (.imm 2) yes no)))))

private def program3 : Program :=
  lx (lz (br .eq z (.imm 1)
    (ly (br .slt y x
      (br .eq y (.imm 7) yes no)
      (br .eq x (.imm 6) no yes)))
    (br .eq x z no
      (br .eq z (.imm 2)
        (br .eq x (.imm 4) no yes)
        (br .eq x (.imm 2) yes no)))))

private def program4 : Program :=
  lx (ly (br .ult y (.imm 4)
    (lz (br .ult z x
      (br .ult y z yes no)
      (br .eq x (.imm 2) no yes)))
    (br .eq x (.imm 2)
      (lz (br .ult z x no yes))
      (br .eq x (.imm 3)
        (br .eq y (.imm 7) yes no)
        (br .ult y (.imm 6) no yes)))))

private def program5 : Program :=
  lx (ly (br .ult y (.imm 4)
    (lz (br .eq z (.imm 1)
      (br .eq x (.imm 4) no yes)
      (br .eq x (.imm 6) yes no)))
    (br .eq x (.imm 2)
      (lz (br .eq z (.imm 0) no yes))
      (br .eq x (.imm 3)
        (br .eq y (.imm 7) yes no)
        (br .ult y (.imm 6) no yes)))))

private def program6 : Program :=
  lx (ly (br .ult y (.imm 4)
    (br .ult x (.imm 5)
      (lz (br .eq x z yes no))
      (lz (br .eq z (.imm 0) no yes)))
    (br .eq x (.imm 2)
      (lz (br .eq z (.imm 0) no yes))
      (br .eq x (.imm 3)
        (br .eq y (.imm 7) yes no)
        (br .ult y (.imm 6) no yes)))))

private def program7 : Program :=
  lx (ly (br .ult y (.imm 4)
    (br .eq x y
      (lz (br .eq z (.imm 1) yes no))
      (lz (br .ult y z yes no)))
    (br .eq x (.imm 2)
      (lz (br .eq z (.imm 0) no yes))
      (br .eq x (.imm 3)
        (br .eq y (.imm 7) yes no)
        (br .ult y (.imm 6) no yes)))))

private def program8 : Program :=
  lx (ly (br .ult y (.imm 4)
    (br .ult x (.imm 5)
      (lz (br .eq x z yes no))
      (lz (br .eq y z no yes)))
    (br .eq x (.imm 2)
      (lz (br .eq z (.imm 0) no yes))
      (br .eq x (.imm 3)
        (br .eq y (.imm 7) yes no)
        (br .ult y (.imm 6) no yes)))))

private def program9 : Program :=
  lx (lz (br .slt x z
    (br .eq z (.imm 2)
      (ly (br .ult y x no yes))
      (br .ult x (.imm 5)
        (br .eq x (.imm 2) yes no)
        (br .eq z (.imm 0) no yes)))
    (br .eq z (.imm 1)
      (ly (br .eq y (.imm 3) yes no))
      (ly (br .eq y (.imm 7) yes no)))))

/-- In the wrap gap the program may depend on the chosen bit at these four
source masks. All other pointwise choices share the same guarantee. -/
private def agrees (a b c d : Bool) (row : Nat) (inserted : Bool) : Bool :=
  if row == 21 then inserted == a else if row == 82 then inserted == b
  else if row == 85 then inserted == c else if row == 91 then inserted == d else true

private def choose (g : Nat) (a b c d : Bool) : Program :=
  match g with
  | 0 | 1 => program0
  | 2 => program1
  | 3 => program2
  | 4 => program3
  | 5 => program4
  | _ => if d then (if a then program8 else program6)
         else if !b then program9 else if c then program7 else program5

private theorem tables_cover : ∀ g : Fin 7, ∀ a b c d : Bool,
    ∀ i : Fin 16, ∀ e : Bool,
      CycleImageClock.cover 8 (insert g (source i) e) = CycleImageClock.cover 7 (source i) →
      (g.val = 6 → agrees a b c d (source i) e = true) →
      run (insert g (source i) e) (choose g a b c d) (fun _ => none) (budget g) =
        some (CycleImageClock.cover 7 (source i)) := by native_decide

theorem every_rule_has_a_short_program (g : Fin 7) (f : Nat → Bool)
    (valid : ∀ i : Fin 16, CycleImageClock.cover 8 (insert g (source i) (f (source i))) =
      CycleImageClock.cover 7 (source i)) :
    ∃ p : Program, ∀ i : Fin 16,
      run (insert g (source i) (f (source i))) p (fun _ => none) (budget g) =
        some (CycleImageClock.cover 7 (source i)) := by
  refine ⟨choose g (f 21) (f 82) (f 85) (f 91), fun i => ?_⟩
  apply tables_cover _ _ _ _ _ _ _ (valid i)
  intro _
  unfold agrees
  split <;> simp_all

private def localBit (useOr : Bool) (g x : Nat) : Bool :=
  let left := x.testBit g
  let right := x.testBit ((g + 1) % 7)
  if useOr then left || right else left != right

theorem xor_and_or_preserve_the_full_catalog : ∀ g : Fin 7, ∀ useOr : Bool, ∀ x : Fin 128,
    CycleImageClock.cover 8 (insert g x (localBit useOr g x)) =
      CycleImageClock.cover 7 x := by native_decide

/-- The existing all-opcode search on each actual sixteen-row image at one
step below the corresponding upper clock. -/
theorem all_fourteen_lower_replays : ∀ g : Fin 7, ∀ useOr : Bool,
    QuadraticFixedChain.boundedSearch 8 (HistoricalQuadraticContinuation.endpoint.map
      (fun x => insert g x (localBit useOr g x))) (budget g - 1) = false := by native_decide

end SevenToEightSystematic
