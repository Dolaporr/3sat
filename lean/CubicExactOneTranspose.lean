import Std.Tactic.BVDecide

namespace CubicExactOneTranspose

abbrev Mask := BitVec 12

/-- The low bit corresponds to variable 0. -/
def rows : List Mask :=
  [321, 42, 1029, 648, 82, 176, 3136, 388, 2336, 518, 1552, 2057]

def column (j : Nat) : Mask :=
  (List.range 12).foldl (fun acc i =>
    if (rows[i]!).getLsbD j then acc ||| ((1 : Mask) <<< i) else acc) 0

def columns : List Mask := (List.range 12).map column

def singleBit (x : Mask) : Bool := decide (x ≠ 0 ∧ (x &&& (x - 1)) = 0)

def accepts (table : List Mask) (x : Mask) : Bool :=
  table.all fun row => singleBit (row &&& x)

theorem transpose_values : columns =
    [2053, 530, 644, 2058, 1072, 290, 81, 168, 385, 1544, 1092, 2368] := by decide

theorem no_row_solution (x : Mask) : accepts rows x = false := by
  simp only [accepts, rows, List.all_cons, List.all_nil, singleBit]
  bv_decide

theorem unique_column_solution (x : Mask) : accepts columns x = true ↔ x = 284 := by
  rw [transpose_values]
  simp only [accepts, List.all_cons, List.all_nil, singleBit]
  bv_decide

end CubicExactOneTranspose
