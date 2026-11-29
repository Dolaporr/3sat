import Std

/- Selector identities and the arithmetic of matching across a clause replacement.
The component matching theorem is proved in the accompanying manuscript. -/
namespace PivotTreeMatching

def source (a b c d u v : Bool) : Bool :=
  (a || b || u) && (a || b || v) && (c || d || u) && (c || d || v)

def extension (a b c d u v z : Bool) : Bool :=
  (z || a || b) && (z || c || d) && (!z || u || v) &&
  (!z || u || !v) && (!z || !u || v)

theorem exact_modes (a b c d u v z : Bool) :
    extension a b c d u v z =
      (if z then u && v else (a || b) && (c || d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases u <;> cases v <;> cases z <;> decide

theorem existential_projection (a b c d u v : Bool) :
    (extension a b c d u v false || extension a b c d u v true) =
    source a b c d u v := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases u <;> cases v <;> decide

theorem pivot_rank {rows matched : Nat} (nonempty : 0 < rows) (h : matched ≤ rows) :
    min rows (matched+1) = 1 + min (rows-1) matched := by omega

/-- For an independent choice among old variables, each whole tree contributes
one loss after contracting the new selector. -/
theorem independent_gap {oldRows chosen trees : Nat} (card : chosen ≤ oldRows)
    (hle : trees ≤ chosen) :
    (chosen + 1) - (1 + min oldRows (chosen-trees)) = trees := by omega

/-- Restricting the same outside matching supplies the universal context bound. -/
theorem context_bound {oldRows outside outsideMatch previous newMatch cap : Nat}
    (oldCap : outsideMatch + previous ≤ outside + oldRows)
    (newCap : outsideMatch + newMatch ≤ outside + (oldRows+1))
    (rankLoss : previous + 1 ≤ newMatch + cap) :
    (outside + (oldRows+1) - (outsideMatch + newMatch)) ≤
    (outside + oldRows - (outsideMatch + previous)) + cap := by omega

/-- Two covered, nontrivial, disjoint tree components need at least four
separately matched vertices in old clauses. -/
theorem two_tree_minimum {a b available rows : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (disjoint : a+b ≤ available) (matchable : available ≤ rows) : 4 ≤ rows := by omega

end PivotTreeMatching
