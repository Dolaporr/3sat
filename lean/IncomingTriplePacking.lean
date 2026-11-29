import Std

namespace IncomingTriplePacking

/-- If all remaining triples using two fixed anchor rows are consistent, the
unique line through the anchors fits all those remaining rows. -/
theorem remaining_on_line {Row Line : Type} (on : Line → Row → Prop)
    (a b : Row) (rest : List Row) (anchor : Line)
    (unique : ∀ line, on line a → on line b → line = anchor)
    (noBad : ∀ r ∈ rest, ∃ line, on line a ∧ on line b ∧ on line r) :
    ∀ r ∈ rest, on anchor r := by
  intro r hr
  obtain ⟨line, ha, hb, h⟩ := noBad r hr
  simpa [unique line ha hb] using h

def errors {Row : Type} (cost : Row → Nat) : List Row → Nat
  | [] => 0
  | x :: xs => cost x + errors cost xs

theorem errors_append (cost : Row → Nat) (xs ys : List Row) :
    errors cost (xs ++ ys) = errors cost xs + errors cost ys := by
  induction xs with
  | nil => simp [errors]
  | cons _ _ ih => simp [errors, ih, Nat.add_assoc]

theorem errors_perm (cost : Row → Nat) {xs ys : List Row} (eqv : xs.Perm ys) :
    errors cost xs = errors cost ys := by
  induction eqv with
  | nil => rfl
  | cons _ _ ih => simp [errors, ih]
  | swap a b rest => simp only [errors]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def flatten (triples : List (Row × Row × Row)) : List Row :=
  match triples with
  | [] => []
  | (a,b,c) :: tail => a :: b :: c :: flatten tail

theorem lost_at_most_three (cost : Row → Nat) (unitCost : ∀ r, cost r ≤ 1)
    (triples : List (Row × Row × Row)) :
    errors cost (flatten triples) ≤ 3 * triples.length := by
  induction triples with
  | nil => simp [errors, flatten]
  | cons t tail ih =>
    obtain ⟨a, b, c⟩ := t
    have ha := unitCost a
    have hb := unitCost b
    have hc := unitCost c
    simp only [flatten, errors, List.length_cons]
    omega

theorem packing_bound (cost : Row → Nat) (unitCost : ∀ r, cost r ≤ 1)
    (rows clean : List Row) (triples : List (Row × Row × Row))
    (partition : rows.Perm (clean ++ flatten triples))
    (fit : errors cost clean = 0) :
    errors cost rows ≤ 3 * triples.length := by
  rw [errors_perm cost partition, errors_append, fit, Nat.zero_add]
  exact lost_at_most_three cost unitCost triples

end IncomingTriplePacking
