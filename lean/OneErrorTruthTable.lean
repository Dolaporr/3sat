import Std

namespace OneErrorTruthTable

inductive Slice where
  | zero | one | same | opposite
  deriving DecidableEq

def Slice.eval : Slice → Bool → Bool
  | .zero, _ => false
  | .one, _ => true
  | .same, b => b
  | .opposite, b => !b

def classify (f : Bool → Bool) : Slice :=
  match f false, f true with
  | false, false => .zero
  | true, true => .one
  | false, true => .same
  | true, false => .opposite

theorem classify_eval (f : Bool → Bool) (b : Bool) : (classify f).eval b = f b := by
  cases b <;> cases h₀ : f false <;> cases h₁ : f true <;> simp [classify, h₀, h₁, Slice.eval]

abbrev Seen := Slice → Bool
def fresh : Seen := fun _ => false
def toggle (p : Seen) (t : Slice) : Seen := fun u => if u = t then !p t else p u

/-- At a fixed input and output exactly two slice classes agree with the output. -/
def remaining (b y : Bool) (p : Seen) : Nat :=
  (if p (if y then .one else .zero) then 0 else 1) +
  (if p (if b = y then .same else .opposite) then 0 else 1)

def Inv (b y : Bool) (p : Seen) := ∀ t, p t = true → t.eval b = y

theorem next_vote (b y : Bool) (p : Seen) (t : Slice)
    (hp : Inv b y p) (row : y = (t.eval b ^^ p t)) :
    p t = false ∧ t.eval b = y ∧ Inv b y (toggle p t) ∧
        remaining b y (toggle p t) + 1 = remaining b y p := by
  have h₀ : p t = false := by
    cases h : p t with
    | false => rfl
    | true =>
      have hit := hp t h
      rw [hit, h] at row
      cases y <;> contradiction
  have ht : t.eval b = y := by simpa [h₀] using row.symm
  refine ⟨h₀, ht, ?_, ?_⟩
  · intro u hu
    by_cases eq : u = t
    · simpa [eq] using ht
    · exact hp u (by simpa [toggle, eq] using hu)
  · clear hp row
    cases b <;> cases y <;> cases t <;>
      simp [Slice.eval] at ht <;> simp [remaining, toggle, h₀] <;> omega

structure Row (w : Nat) where
  address : BitVec w
  kind : Slice
  active : Bool

def picked {w : Nat} : List (Row w) → List (BitVec w × Slice)
  | [] => []
  | r :: rs => if r.active then (r.address, r.kind) :: picked rs else picked rs

def valid {w : Nat} (b y : Bool) : Seen → List (BitVec w × Slice) → Prop
  | _, [] => True
  | p, (_, t) :: rest => y = (t.eval b ^^ p t) ∧ valid b y (toggle p t) rest

/-- Truth and even-parity conditions of the actual three-literal row. -/
def literals (active agree : Bool) : Bool × Bool × Bool := (agree, agree, !active)

theorem row_bits (active agree : Bool) :
    let r := literals active agree
    (r.1 || r.2.1 || r.2.2) = (!active || agree) ∧
      (!(r.1 ^^ r.2.1 ^^ r.2.2)) = active := by
  cases active <;> cases agree <;> decide

def physical {w : Nat} (b y : Bool) : Seen → List (Row w) → Prop
  | _, [] => True
  | p, r :: rs =>
    let agree := y == (r.kind.eval b ^^ p r.kind)
    let bits := literals r.active agree
    (bits.1 || bits.2.1 || bits.2.2) = true ∧
      physical b y (if r.active then toggle p r.kind else p) rs

theorem physical_iff {w : Nat} (rows : List (Row w)) (b y : Bool) (p : Seen) :
    physical b y p rows ↔ valid b y p (picked rows) := by
  induction rows generalizing p with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.active <;> simp [physical, picked, valid, literals, h, ih]

theorem length_bound {w : Nat} (xs : List (BitVec w × Slice)) (b y : Bool) (p : Seen)
    (hp : Inv b y p) (hv : valid b y p xs) : xs.length ≤ remaining b y p := by
  induction xs generalizing p with
  | nil => simp
  | cons r rs ih =>
    rcases r with ⟨a,t⟩
    have step := next_vote b y p t hp hv.1
    have tail := ih (toggle p t) step.2.2.1 hv.2
    simp only [List.length_cons]
    omega

def highAddress {w : Nat} : List (BitVec w × Slice) → BitVec w
  | [] => 0
  | (a, _) :: rest => a ^^^ highAddress rest

/-- Arbitrary selectors meeting the affine oddness and address requirements
    give one active row. Its slice reports the correct value of the table. -/
theorem sound {w : Nat} (F : BitVec w → Bool → Bool) (rows : List (Row w))
    (addr : BitVec w) (b y : Bool)
    (layout : ∀ v ∈ picked rows, v.2 = classify (F v.1))
    (ho : (picked rows).length % 2 = 1) (ha : highAddress (picked rows) = addr)
    (hc : physical b y fresh rows) :
    picked rows = [(addr, classify (F addr))] ∧ y = F addr b := by
  have hv := (physical_iff rows b y fresh).1 hc
  have bound := length_bound (picked rows) b y fresh (by simp [Inv, fresh]) hv
  have cap : remaining b y fresh = 2 := by simp [remaining, fresh]
  rw [cap] at bound
  cases hx : picked rows with
  | nil => simp [hx] at ho
  | cons v vs =>
    have hl : vs.length = 0 := by simp only [hx, List.length_cons] at ho bound; omega
    have he := List.eq_nil_of_length_eq_zero hl
    subst vs
    obtain ⟨a,t⟩ := v
    have ht := layout (a,t) (by simp [hx])
    simp only at ht
    have eq : a = addr := by simpa [hx, highAddress] using ha
    clear ha
    subst addr
    have ans : y = t.eval b := by simpa [hx, valid, fresh] using hv
    simp [ht, ans, classify_eval]

def tableRow {w : Nat} (F : BitVec w → Bool → Bool) (enabled : Bool) (a : BitVec w) : Row w :=
  ⟨a, classify (F a), enabled⟩

theorem picked_append {w : Nat} (rs ts : List (Row w)) :
    picked (rs ++ ts) = picked rs ++ picked ts := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases h : r.active <;> simp [picked, h, ih]

theorem inactive_rows {w : Nat} (F : BitVec w → Bool → Bool) (xs : List (BitVec w)) :
    picked (xs.map (tableRow F false)) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [picked, tableRow, ih]

/-- Choose the unique labeled position for this input. Other rows can occur in
    arbitrary numbers on either side. Exactly one physical row has even parity. -/
theorem complete {w : Nat} (F : BitVec w → Bool → Bool) (a : BitVec w) (b : Bool)
    (before after : List (BitVec w)) :
    let rows := before.map (tableRow F false) ++ tableRow F true a :: after.map (tableRow F false)
    picked rows = [(a, classify (F a))] ∧
      highAddress (picked rows) = a ∧ physical b (F a b) fresh rows := by
  dsimp only
  have single : picked (before.map (tableRow F false) ++ tableRow F true a :: after.map (tableRow F false))
      = [(a, classify (F a))] := by
    rw [picked_append, inactive_rows]
    simp only [List.nil_append, picked, tableRow, ↓reduceIte]
    rw [inactive_rows]
  refine ⟨single, ?_, ?_⟩
  · simp [single, highAddress]
  · apply (physical_iff _ _ _ _).2
    simp [single, valid, fresh, classify_eval]

/-- Count even XORs of the literal triples on the physical rows. -/
def evenCount {w : Nat} (b y : Bool) : Seen → List (Row w) → Nat
  | _, [] => 0
  | p, r :: rs =>
    let bits := literals r.active (y == (r.kind.eval b ^^ p r.kind))
    (!(bits.1 ^^ bits.2.1 ^^ bits.2.2)).toNat +
      evenCount b y (if r.active then toggle p r.kind else p) rs

theorem error_count {w : Nat} (rows : List (Row w)) (b y : Bool) (p : Seen) :
    evenCount b y p rows = (picked rows).length := by
  induction rows generalizing p with
  | nil => rfl
  | cons r rs ih =>
    simp only [evenCount, (row_bits _ _).2, ih, picked]
    cases r.active <;> simp [Nat.add_comm]

theorem sound_with_error_count {w : Nat} (F : BitVec w → Bool → Bool)
    (rows : List (Row w)) (a : BitVec w) (b y : Bool)
    (layout : ∀ v ∈ picked rows, v.2 = classify (F v.1))
    (odd : (picked rows).length % 2 = 1) (addr : highAddress (picked rows) = a)
    (ok : physical b y fresh rows) :
    evenCount b y fresh rows = 1 ∧ y = F a b := by
  have h := sound F rows a b y layout odd addr ok
  exact ⟨by simp [error_count, h.1], h.2⟩

/-- Any address enumeration containing the desired address supports a successful
    lift on that same layout. Duplicate addresses in the layout are harmless. -/
theorem complete_on_layout {w : Nat} (F : BitVec w → Bool → Bool)
    (keys : List (BitVec w)) (a : BitVec w) (b : Bool) (ha : a ∈ keys) :
    ∃ rows : List (Row w), rows.map Row.address = keys ∧
      (∀ v ∈ picked rows, v.2 = classify (F v.1)) ∧
      highAddress (picked rows) = a ∧
      evenCount b (F a b) fresh rows = 1 ∧ physical b (F a b) fresh rows := by
  obtain ⟨before, after, eq⟩ := List.append_of_mem ha
  let rows := before.map (tableRow F false) ++ tableRow F true a :: after.map (tableRow F false)
  have witness := complete F a b before after
  change picked rows = _ ∧ _ at witness
  refine ⟨rows, ?_, ?_, witness.2.1, ?_, witness.2.2⟩
  · rw [eq]
    simp [rows, tableRow, List.map_map, Function.comp_def]
  · intro v hv
    rw [witness.1] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rw [hv]
  · simp [error_count, witness.1]

/-- The version with a zero middle literal used in the table construction has
    exactly the same clause value and error indicator as the duplicated form. -/
theorem zero_middle_encoding (active agree : Bool) :
    let p := (!active ^^ agree)
    let r := literals active agree
    (agree || false || p) = (r.1 || r.2.1 || r.2.2) ∧
      (agree ^^ false ^^ p) = (r.1 ^^ r.2.1 ^^ r.2.2) := by
  cases active <;> cases agree <;> decide

end OneErrorTruthTable
