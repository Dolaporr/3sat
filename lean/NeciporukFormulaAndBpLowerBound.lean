/-
  NeciporukFormulaAndBpLowerBound.lean

  Batch 72 (Moonshot #3) — First-Principles Nečiporuk (1966) Unconditional Superlinear Lower Bounds:
    - Full-Basis `B_2` Formula Size `Ω(n^2 / log n)` for Element Distinctness (`ED_{2^t, 2t}`)
    - Acyclic Deterministic Branching-Program Size `Ω(n^2 / log^2 n)` for Element Distinctness

  100% Pure Lean 4.19.0 Core (ZERO Mathlib, ZERO real numbers, ZERO logarithms, ZERO sorry,
  ZERO warnings, ZERO global axioms).

  Main machine-checked theorems:
    1. Finite Vector Pigeonhole (`injective_vecs_le_pow`):
         If `f : Nat → List Nat` maps `{0, ..., M - 1}` injectively into length-`L` vectors
         over `{0, ..., B - 1}`, then `M ≤ B ^ L`.
    2. Full-Basis `B_2` Formula Nečiporuk Capacity (`formula_neciporuk_capacity`):
         Via exact unary-path collapsing (`sigTree` of exact constant bit-length `4 * L_i - 2`),
         any `B_2` formula with `L_i` leaves in block `B` realizes at most `2 ^ (4 * L_i)` distinct
         residual subfunctions (for `M > 2`, strictly `≤ 2 ^ (4 * L_i - 2)`).
    3. Deterministic Branching-Program Nečiporuk Capacity (`bp_neciporuk_capacity`):
         Via deterministic outside-path contraction (`followOutside` + `bpSig` of exact length
         `2 * S_i + 1` over `{0, ..., S_i + 1}`), any acyclic branching program with `S_i` nodes
         querying block `B` realizes at most `(S_i + 2) ^ (2 * S_i + 1)` distinct subfunctions.
    4. Concrete Element Distinctness Subfunction Explosion (`ed_block_subfunctions_ge`):
         On `ED_{m, 2t}` (`m = 2^t`, `n = 2 * t * 2^t` input bits), partitioning `{0, ..., m^2 - 1}`
         into `m - 1` disjoint buckets of size `m` produces `m ^ (m - 1) = 2 ^ (t * (2^t - 1))`
         pairwise-distinct residual subfunctions on EVERY block `i < m`.
    5. Unconditional Superlinear Lower Bounds:
         - `ed_formula_n2_over_log_n`: `n ^ 2 ≤ 32 * t * leafCount φ` (`Ω(n^2 / log n)`)
         - `ed_formula_beats_every_linear_c`: `∀ c, ∃ t, ∀ φ computing ED, c * n < leafCount φ`
         - `ed_bp_n2_over_log2_n`: `n ^ 2 ≤ 16 * t ^ 2 * bp.nodes.length` (`Ω(n^2 / log^2 n)`)
         - `ed_bp_beats_every_linear_c`: `∀ c, ∃ t, ∀ bp computing ED, c * n < bp.nodes.length`
-/

namespace NeciporukFormulaAndBpLowerBound

/-! ## Section 1: Pure-`Nat` Arithmetic & Finite Vector Pigeonhole (`M ≤ B ^ L`) -/

def NodupList {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NodupList xs

theorem nodupList_filter {α : Type} (p : α → Bool) (xs : List α) (h : NodupList xs) :
    NodupList (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    simp only [List.filter_cons]
    split
    · refine ⟨?_, ih h.2⟩
      intro hm
      rw [List.mem_filter] at hm
      exact h.1 hm.1
    · exact ih h.2

theorem nodupList_map_inj {α β : Type} (f : α → β) (xs : List α)
    (hnd : NodupList xs) (hinj : ∀ a b, a ∈ xs → b ∈ xs → f a = f b → a = b) :
    NodupList (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    simp only [List.map_cons]
    refine ⟨?_, ih hnd.2 (fun x y hx hy => hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy))⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨b, hb, hfab⟩
    have heq := hinj b a (List.mem_cons_of_mem a hb) List.mem_cons_self hfab
    rw [heq] at hb
    exact hnd.1 hb

theorem mem_range_iff (k n : Nat) : k ∈ List.range n ↔ k < n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.mem_append, List.mem_singleton, ih]
    omega

theorem nodupList_range (n : Nat) : NodupList (List.range n) := by
  induction n with
  | zero => trivial
  | succ m ih =>
    rw [List.range_succ]
    have haux : ∀ (xs : List Nat) (y : Nat), NodupList xs → y ∉ xs → NodupList (xs ++ [y]) := by
      intro xs y hxs hny
      induction xs with
      | nil => exact ⟨by simp, trivial⟩
      | cons a rs iha =>
        simp only [List.cons_append]
        refine ⟨?_, iha hxs.2 (fun hm => hny (List.mem_cons_of_mem a hm))⟩
        intro hm
        rw [List.mem_append, List.mem_singleton] at hm
        rcases hm with hr | rfl
        · exact hxs.1 hr
        · exact hny List.mem_cons_self
    exact haux (List.range m) m ih (by rw [mem_range_iff]; omega)

/-- Sum of `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumRange_le_const (n c : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i ≤ c) :
    sumRange n f ≤ n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    rw [Nat.succ_mul]
    omega

theorem sumRange_ge_const (n c : Nat) (f : Nat → Nat) (h : ∀ i, i < n → c ≤ f i) :
    n * c ≤ sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    rw [Nat.succ_mul]
    omega

theorem sumRange_mono (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp only [sumRange, ih, Nat.mul_add]

theorem sumRange_count_partition (B : Nat) (xs : List (List Nat))
    (hhead : ∀ v, v ∈ xs → ∃ c t, v = c :: t ∧ c < B) :
    xs.length = sumRange B (fun c => (xs.filter (fun v => v.head? == some c)).length) := by
  induction xs with
  | nil =>
    simp only [List.length_nil]
    have h0 : ∀ n, sumRange n (fun _ => 0) = 0 := by
      intro n; induction n with | zero => rfl | succ k ih => simp [sumRange, ih]
    simpa [List.filter] using (h0 B).symm
  | cons v rest ih =>
    rcases hhead v List.mem_cons_self with ⟨c0, t0, rfl, hc0⟩
    have hrest := ih (fun w hw => hhead w (List.mem_cons_of_mem _ hw))
    -- Prove sumRange n (fun c => (if c0 == c then 1 else 0) + g c) = (if c0 < n then 1 else 0) + sumRange n g
    have hstep : ∀ (n : Nat) (g : Nat → Nat),
        sumRange n (fun c => (if (some c0 == some c) then 1 else 0) + g c) =
        (if c0 < n then 1 else 0) + sumRange n g := by
      intro n g
      induction n with
      | zero => simp [sumRange]
      | succ k ihk =>
        simp only [sumRange, ihk]
        by_cases hk : c0 = k
        · subst hk; simp; omega
        · have hne : (some c0 == some k) = false := by
            cases h : (some c0 == some k) with
            | false => rfl
            | true =>
              have : some c0 = some k := beq_iff_eq.mp h
              injection this with heq; exact False.elim (hk heq)
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : c0 < k
          · have hlt' : c0 < k + 1 := by omega
            rw [if_pos hlt, if_pos hlt']; omega
          · have hlt' : ¬ c0 < k + 1 := by omega
            rw [if_neg hlt, if_neg hlt']; omega
    have hfc : ∀ c, (((c0 :: t0) :: rest).filter (fun w => w.head? == some c)).length =
        (if (some c0 == some c) then 1 else 0) + (rest.filter (fun w => w.head? == some c)).length := by
      intro c
      simp only [List.filter_cons, List.head?]
      cases (some c0 == some c) <;> simp <;> omega
    have hsr : sumRange B (fun c => (((c0 :: t0) :: rest).filter (fun w => w.head? == some c)).length) =
        sumRange B (fun c => (if (some c0 == some c) then 1 else 0) +
          (rest.filter (fun w => w.head? == some c)).length) := by
      have heq_fn : (fun c => (((c0 :: t0) :: rest).filter (fun w => w.head? == some c)).length) =
                    (fun c => (if (some c0 == some c) then 1 else 0) +
                      (rest.filter (fun w => w.head? == some c)).length) := funext hfc
      rw [heq_fn]
    rw [hsr, hstep B, if_pos hc0, ← hrest]
    simp only [List.length_cons]; omega

/-- **Finite Vector Pigeonhole (`nodup_bounded_vecs_le_pow`):**
    Any duplicate-free list `vs` of length-`L` vectors with all entries `< B` has
    `vs.length ≤ B ^ L`! -/
theorem nodup_bounded_vecs_le_pow (B L : Nat) :
    ∀ (vs : List (List Nat)),
      NodupList vs →
      (∀ v, v ∈ vs → v.length = L) →
      (∀ v, v ∈ vs → ∀ a, a ∈ v → a < B) →
      vs.length ≤ B ^ L := by
  induction L with
  | zero =>
    intro vs hnd hlen _
    cases vs with
    | nil => simp
    | cons v rest =>
      have hv0 : v = [] := by
        have := hlen v List.mem_cons_self
        cases v <;> simp_all
      cases rest with
      | nil => simp
      | cons w _ =>
        have hw0 : w = [] := by
          have := hlen w (List.mem_cons_of_mem v List.mem_cons_self)
          cases w <;> simp_all
        rw [hv0] at hnd; rw [hw0] at hnd
        exact False.elim (hnd.1 List.mem_cons_self)
  | succ k ih =>
    intro vs hnd hlen hbound
    have hhead : ∀ v, v ∈ vs → ∃ c t, v = c :: t ∧ c < B := by
      intro v hv
      have hl := hlen v hv
      cases hveq : v with
      | nil => rw [hveq] at hl; simp at hl
      | cons c t =>
        rw [hveq] at hv
        exact ⟨c, t, rfl, hbound (c :: t) hv c List.mem_cons_self⟩
    rw [sumRange_count_partition B vs hhead]
    have hbucket : ∀ c, c < B → (vs.filter (fun v => v.head? == some c)).length ≤ B ^ k := by
      intro c hc
      let sub := vs.filter (fun v => v.head? == some c)
      let tails := sub.map List.tail
      have hlen_eq : sub.length = tails.length := (List.length_map ..).symm
      rw [hlen_eq]
      apply ih tails
      · apply nodupList_map_inj List.tail sub (nodupList_filter _ vs hnd)
        intro a b ha hb htail
        rw [List.mem_filter] at ha hb
        have ha' : a.head? = some c := beq_iff_eq.mp ha.2
        have hb' : b.head? = some c := beq_iff_eq.mp hb.2
        cases a with
        | nil => simp at ha'
        | cons ca ta =>
          cases b with
          | nil => simp at hb'
          | cons cb tb =>
            simp only [List.head?, Option.some.injEq] at ha' hb'
            simp only [List.tail] at htail
            rw [ha', hb', htail]
      · intro t ht
        rw [List.mem_map] at ht
        rcases ht with ⟨v, hv, rfl⟩
        rw [List.mem_filter] at hv
        have hl := hlen v hv.1
        cases v with
        | nil => simp at hl
        | cons _ _ => simp only [List.tail, List.length_cons] at hl ⊢; omega
      · intro t ht a ha
        rw [List.mem_map] at ht
        rcases ht with ⟨v, hv, rfl⟩
        rw [List.mem_filter] at hv
        cases v with
        | nil => simp at ha
        | cons x xs => exact hbound (x :: xs) hv.1 a (List.mem_cons_of_mem x ha)
    have hsum := sumRange_le_const B (B ^ k) _ hbucket
    rw [Nat.pow_succ, Nat.mul_comm]
    exact hsum

/-- Convenient indexed form: an injection from `{0, ..., M - 1}` into length-`L` vectors
    over `{0, ..., B - 1}` forces `M ≤ B ^ L`! -/
theorem injective_vecs_le_pow (M B L : Nat) (enc : Nat → List Nat)
    (hlen : ∀ i, i < M → (enc i).length = L)
    (hbound : ∀ i, i < M → ∀ a, a ∈ enc i → a < B)
    (hinj : ∀ i j, i < M → j < M → enc i = enc j → i = j) :
    M ≤ B ^ L := by
  let vs := (List.range M).map enc
  have hvsLen : vs.length = M := by simp [vs]
  rw [← hvsLen]
  apply nodup_bounded_vecs_le_pow B L vs
  · apply nodupList_map_inj enc (List.range M) (nodupList_range M)
    intro a b ha hb heq
    rw [mem_range_iff] at ha hb
    exact hinj a b ha hb heq
  · intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨i, hi, rfl⟩
    rw [mem_range_iff] at hi
    exact hlen i hi
  · intro v hv a ha
    rw [List.mem_map] at hv
    rcases hv with ⟨i, hi, rfl⟩
    rw [mem_range_iff] at hi
    exact hbound i hi a ha

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | succ k ih =>
    by_cases hak : a ≤ k
    · have := ih hak
      rw [Nat.pow_succ]; omega
    · have heq : a = k + 1 := by omega
      subst heq; exact Nat.le_refl _

theorem pow2_le_iff {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b + 1 ≤ a := by omega
    have h1 : 2 ^ (b + 1) ≤ 2 ^ a := pow2_mono hlt
    have h2 : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
    have hpos : 0 < 2 ^ b := by
      clear h hlt h1 h2 hab a
      induction b with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    omega

theorem pow_base_mono {a b e : Nat} (h : a ≤ b) : a ^ e ≤ b ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-! ## Section 2: Full-Basis `B_2` Formulas & Nečiporuk Formula Capacity (`M ≤ 2^(4*L)`) -/

inductive B2Formula where
  | const (b : Bool)
  | var   (v : Nat)
  | gate  (op : Bool → Bool → Bool) (left right : B2Formula)

def evalFormula (φ : B2Formula) (x : Nat → Bool) : Bool :=
  match φ with
  | .const b    => b
  | .var v      => x v
  | .gate op l r => op (evalFormula l x) (evalFormula r x)

def leafCount : B2Formula → Nat
  | .const _    => 0
  | .var _      => 1
  | .gate _ l r => leafCount l + leafCount r

def leafCountIn (B : Nat → Bool) : B2Formula → Nat
  | .const _    => 0
  | .var v      => if B v then 1 else 0
  | .gate _ l r => leafCountIn B l + leafCountIn B r

/-- Mix block assignment `xB` (on variables with `B v = true`) and outside assignment `y`
    (on variables with `B v = false`). -/
def mix (B : Nat → Bool) (xB y : Nat → Bool) : Nat → Bool :=
  fun v => if B v then xB v else y v

theorem evalFormula_indep_of_zero_leaves (B : Nat → Bool) (φ : B2Formula)
    (h0 : leafCountIn B φ = 0) (xB y : Nat → Bool) :
    evalFormula φ (mix B xB y) = evalFormula φ y := by
  induction φ with
  | const _ => rfl
  | var v =>
    simp only [leafCountIn] at h0
    have hBf : B v = false := by cases hv : B v <;> simp_all
    simp [evalFormula, mix, hBf]
  | gate op l r ihl ihr =>
    simp only [leafCountIn] at h0
    simp only [evalFormula, ihl (by omega), ihr (by omega)]

def boolToNat (b : Bool) : Nat := if b then 1 else 0

theorem boolToNat_lt2 (b : Bool) : boolToNat b < 2 := by cases b <;> decide

theorem boolToNat_inj {a b : Bool} (h : boolToNat a = boolToNat b) : a = b := by
  cases a <;> cases b <;> simp [boolToNat] at h ⊢

/-- **Nečiporuk Unary-Path Signature (`sigTree`):**
    Compresses the entire effect of outside assignment `y` (composed with outer unary wrapper `u`)
    on a formula `φ` with `leafCountIn B φ ≥ 1` into a bit-vector of **EXACT LENGTH `4 * L - 2`**!
    Every 1-child chain of `B`-free gates absorbs its outside constant directly into `u` at ZERO bit cost! -/
def sigTree (B : Nat → Bool) (y : Nat → Bool) (u : Bool → Bool) : B2Formula → List Nat
  | .const _ => []
  | .var _ => [boolToNat (u false), boolToNat (u true)]
  | .gate op l r =>
      if leafCountIn B l = 0 then
        sigTree B y (fun b => u (op (evalFormula l y) b)) r
      else if leafCountIn B r = 0 then
        sigTree B y (fun a => u (op a (evalFormula r y))) l
      else
        [boolToNat (u false), boolToNat (u true)] ++
        sigTree B y id l ++
        sigTree B y id r

theorem sigTree_length (B : Nat → Bool) (y : Nat → Bool) (φ : B2Formula) :
    ∀ u, leafCountIn B φ ≥ 1 → (sigTree B y u φ).length = 4 * leafCountIn B φ - 2 := by
  induction φ with
  | const _ => intro u h; simp [leafCountIn] at h
  | var v =>
    intro u h
    simp only [leafCountIn] at h ⊢
    have hBt : B v = true := by cases hv : B v <;> simp_all
    simp [sigTree, hBt]
  | gate op l r ihl ihr =>
    intro u h
    simp only [leafCountIn] at h ⊢
    simp only [sigTree]
    by_cases hl : leafCountIn B l = 0
    · rw [if_pos hl]
      have hr : leafCountIn B r ≥ 1 := by omega
      rw [ihr _ hr, hl, Nat.zero_add]
    · rw [if_neg hl]
      by_cases hr : leafCountIn B r = 0
      · rw [if_pos hr]
        have hl1 : leafCountIn B l ≥ 1 := by omega
        rw [ihl _ hl1, hr, Nat.add_zero]
      · rw [if_neg hr]
        have hl1 : leafCountIn B l ≥ 1 := by omega
        have hr1 : leafCountIn B r ≥ 1 := by omega
        simp only [List.length_append, List.length_cons, List.length_nil]
        rw [ihl id hl1, ihr id hr1]
        omega

theorem sigTree_lt2 (B : Nat → Bool) (y : Nat → Bool) (φ : B2Formula) :
    ∀ u a, a ∈ sigTree B y u φ → a < 2 := by
  induction φ with
  | const _ => intro u a ha; simp [sigTree] at ha
  | var _ =>
    intro u a ha
    simp only [sigTree, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact boolToNat_lt2 _
  | gate op l r ihl ihr =>
    intro u a ha
    simp only [sigTree] at ha
    by_cases hl : leafCountIn B l = 0
    · rw [if_pos hl] at ha; exact ihr _ a ha
    · rw [if_neg hl] at ha
      by_cases hr : leafCountIn B r = 0
      · rw [if_pos hr] at ha; exact ihl _ a ha
      · rw [if_neg hr] at ha
        rw [List.mem_append, List.mem_append] at ha
        rcases ha with (h1 | h2) | h3
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl <;> exact boolToNat_lt2 _
        · exact ihl id a h2
        · exact ihr id a h3

theorem list_append_eq_of_length_eq {α : Type} {a1 a2 b1 b2 : List α}
    (h : a1 ++ b1 = a2 ++ b2) (hlen : a1.length = a2.length) :
    a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases a2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      simp only [List.length_cons] at hlen
      have hrec := ih h.2 (by omega)
      exact ⟨by rw [h.1, hrec.1], hrec.2⟩

/-- **Exact Soundness of `sigTree`:**
    Two outside assignments `y1, y2` with identical `sigTree` induce the EXACT SAME residual
    function on block `B` for ALL `xB`! -/
theorem sigTree_eq_implies_eval_eq (B : Nat → Bool) (y1 y2 : Nat → Bool) (φ : B2Formula) :
    ∀ u1 u2, leafCountIn B φ ≥ 1 →
      sigTree B y1 u1 φ = sigTree B y2 u2 φ →
      ∀ xB, u1 (evalFormula φ (mix B xB y1)) = u2 (evalFormula φ (mix B xB y2)) := by
  induction φ with
  | const _ => intro _ _ h; simp [leafCountIn] at h
  | var v =>
    intro u1 u2 h hsig xB
    simp only [leafCountIn] at h
    have hBt : B v = true := by cases hv : B v <;> simp_all
    simp only [sigTree, List.cons.injEq, and_true] at hsig
    have hf := boolToNat_inj hsig.1
    have ht := boolToNat_inj hsig.2
    simp only [evalFormula, mix, hBt, ↓reduceIte]
    cases xB v <;> assumption
  | gate op l r ihl ihr =>
    intro u1 u2 h hsig xB
    simp only [leafCountIn] at h
    simp only [sigTree] at hsig
    by_cases hl : leafCountIn B l = 0
    · rw [if_pos hl, if_pos hl] at hsig
      have hr1 : leafCountIn B r ≥ 1 := by omega
      have hrec := ihr _ _ hr1 hsig xB
      simp only [evalFormula]
      rw [evalFormula_indep_of_zero_leaves B l hl xB y1,
          evalFormula_indep_of_zero_leaves B l hl xB y2]
      exact hrec
    · rw [if_neg hl, if_neg hl] at hsig
      by_cases hr : leafCountIn B r = 0
      · rw [if_pos hr, if_pos hr] at hsig
        have hl1 : leafCountIn B l ≥ 1 := by omega
        have hrec := ihl _ _ hl1 hsig xB
        simp only [evalFormula]
        rw [evalFormula_indep_of_zero_leaves B r hr xB y1,
            evalFormula_indep_of_zero_leaves B r hr xB y2]
        exact hrec
      · rw [if_neg hr, if_neg hr] at hsig
        have hl1 : leafCountIn B l ≥ 1 := by omega
        have hr1 : leafCountIn B r ≥ 1 := by omega
        have hlenL : (sigTree B y1 id l).length = (sigTree B y2 id l).length := by
          rw [sigTree_length B y1 l id hl1, sigTree_length B y2 l id hl1]
        have hsplit1 := list_append_eq_of_length_eq hsig (by
          simp only [List.length_append, List.length_cons, List.length_nil, hlenL])
        have hsplit2 := list_append_eq_of_length_eq hsplit1.1 rfl
        have hu := hsplit2.1
        simp only [List.cons.injEq, and_true] at hu
        have hf := boolToNat_inj hu.1
        have ht := boolToNat_inj hu.2
        have hL := ihl id id hl1 hsplit2.2 xB
        have hR := ihr id id hr1 hsplit1.2 xB
        simp only [id, evalFormula] at hL hR ⊢
        rw [hL, hR]
        cases op (evalFormula l (mix B xB y2)) (evalFormula r (mix B xB y2)) <;> assumption

/-- **Nečiporuk Full-Basis `B_2` Formula Capacity Theorem (`formula_neciporuk_capacity`):**
    If `φ` has `M > 2` pairwise-distinct residual subfunctions on block `B`, then
    `leafCountIn B φ ≥ 1` AND **`M ≤ 2 ^ (4 * leafCountIn B φ)`**! -/
theorem formula_neciporuk_capacity (B : Nat → Bool) (φ : B2Formula)
    (M : Nat) (hM : M > 2) (ys : Nat → (Nat → Bool))
    (hdist : ∀ i j, i < M → j < M → i ≠ j →
      ∃ xB, evalFormula φ (mix B xB (ys i)) ≠ evalFormula φ (mix B xB (ys j))) :
    M ≤ 2 ^ (4 * leafCountIn B φ) := by
  -- First prove leafCountIn B φ ≥ 1 (otherwise ≤ 2 constant functions, contradicting M > 2!)
  have hpos : leafCountIn B φ ≥ 1 := by
    by_cases h0 : leafCountIn B φ = 0
    · exfalso
      have h01 := hdist 0 1 (by omega) (by omega) (by omega)
      have h02 := hdist 0 2 (by omega) (by omega) (by omega)
      have h12 := hdist 1 2 (by omega) (by omega) (by omega)
      rcases h01 with ⟨x01, hx01⟩
      rcases h02 with ⟨x02, hx02⟩
      rcases h12 with ⟨x12, hx12⟩
      rw [evalFormula_indep_of_zero_leaves B φ h0 x01 (ys 0),
          evalFormula_indep_of_zero_leaves B φ h0 x01 (ys 1)] at hx01
      rw [evalFormula_indep_of_zero_leaves B φ h0 x02 (ys 0),
          evalFormula_indep_of_zero_leaves B φ h0 x02 (ys 2)] at hx02
      rw [evalFormula_indep_of_zero_leaves B φ h0 x12 (ys 1),
          evalFormula_indep_of_zero_leaves B φ h0 x12 (ys 2)] at hx12
      cases h0v : evalFormula φ (ys 0) <;> cases h1v : evalFormula φ (ys 1) <;>
        cases h2v : evalFormula φ (ys 2) <;> simp_all
    · omega
  have hbound : M ≤ 2 ^ (4 * leafCountIn B φ - 2) := by
    apply injective_vecs_le_pow M 2 (4 * leafCountIn B φ - 2) (fun i => sigTree B (ys i) id φ)
    · intro i _; exact sigTree_length B (ys i) φ id hpos
    · intro i _ a ha; exact sigTree_lt2 B (ys i) φ id a ha
    · intro i j hi hj heq
      by_cases hij : i = j
      · exact hij
      · exfalso
        rcases hdist i j hi hj hij with ⟨xB, hxB⟩
        exact hxB (sigTree_eq_implies_eval_eq B (ys i) (ys j) φ id id hpos heq xB)
  exact Nat.le_trans hbound (pow2_mono (by omega))

/-! ## Section 3: Deterministic Branching Programs & Nečiporuk BP Capacity (`(S_i+2)^(2S_i+1)`) -/

/-- A branching-program query node. Indices `< nodes.length` are internal nodes;
    `nodes.length` is sink `false`; `nodes.length + 1` (or `> nodes.length`) is sink `true`. -/
structure BNode where
  var : Nat
  lo  : Nat
  hi  : Nat

structure BranchingProgram where
  nodes : List BNode
  start : Nat

/-- Topological acyclicity: every internal node `i < nodes.length` jumps strictly forward
    (`i < lo` and `i < hi`). -/
def BranchingProgram.Acyclic (bp : BranchingProgram) : Prop :=
  ∀ i, i < bp.nodes.length →
    let nd := bp.nodes.getD i ⟨0, bp.nodes.length, bp.nodes.length⟩
    i < nd.lo ∧ i < nd.hi

def evalBPFuel (bp : BranchingProgram) (x : Nat → Bool) : Nat → Nat → Bool
  | 0, cur => if cur == bp.nodes.length then false else true
  | fuel + 1, cur =>
      if cur < bp.nodes.length then
        let nd := bp.nodes.getD cur ⟨0, bp.nodes.length, bp.nodes.length⟩
        evalBPFuel bp x fuel (if x nd.var then nd.hi else nd.lo)
      else
        if cur == bp.nodes.length then false else true

def evalBP (bp : BranchingProgram) (x : Nat → Bool) : Bool :=
  evalBPFuel bp x bp.nodes.length bp.start

/-- For an acyclic BP, any fuel `≥ bp.nodes.length - cur` produces the exact same result! -/
theorem evalBPFuel_irrel (bp : BranchingProgram) (hacyc : bp.Acyclic) (x : Nat → Bool) :
    ∀ (d : Nat) (cur f1 f2 : Nat),
      bp.nodes.length - cur ≤ d →
      bp.nodes.length - cur ≤ f1 →
      bp.nodes.length - cur ≤ f2 →
      evalBPFuel bp x f1 cur = evalBPFuel bp x f2 cur := by
  intro d
  induction d with
  | zero =>
    intro cur f1 f2 hd _ _
    have hge : ¬ cur < bp.nodes.length := by omega
    cases f1 <;> cases f2 <;> simp [evalBPFuel, hge]
  | succ k ih =>
    intro cur f1 f2 hd hf1 hf2
    by_cases hlt : cur < bp.nodes.length
    · have hf1pos : f1 ≥ 1 := by omega
      have hf2pos : f2 ≥ 1 := by omega
      cases f1 with
      | zero => omega
      | succ f1' =>
        cases f2 with
        | zero => omega
        | succ f2' =>
          simp only [evalBPFuel, if_pos hlt]
          have hnd := hacyc cur hlt
          have hnext_gt : cur < (if x (bp.nodes.getD cur ⟨0, bp.nodes.length, bp.nodes.length⟩).var
              then (bp.nodes.getD cur ⟨0, bp.nodes.length, bp.nodes.length⟩).hi
              else (bp.nodes.getD cur ⟨0, bp.nodes.length, bp.nodes.length⟩).lo) := by
            cases x (bp.nodes.getD cur ⟨0, bp.nodes.length, bp.nodes.length⟩).var
            · exact hnd.1
            · exact hnd.2
          exact ih _ f1' f2' (by omega) (by omega) (by omega)
    · cases f1 <;> cases f2 <;> simp [evalBPFuel, hlt]

/-- Nodes of `bp` that query a variable in block `B`. -/
def bpBlockNodes (B : Nat → Bool) (bp : BranchingProgram) : List Nat :=
  (List.range bp.nodes.length).filter (fun i =>
    B (bp.nodes.getD i ⟨0, bp.nodes.length, bp.nodes.length⟩).var)

def bpCountIn (B : Nat → Bool) (bp : BranchingProgram) : Nat :=
  (bpBlockNodes B bp).length

/-- Follow outside-`B` edges under assignment `y` until reaching either a `B`-node or a sink! -/
def followOutsideFuel (B : Nat → Bool) (bp : BranchingProgram) (y : Nat → Bool) : Nat → Nat → Nat
  | 0, cur => cur
  | fuel + 1, cur =>
      if cur < bp.nodes.length then
        let nd := bp.nodes.getD cur ⟨0, bp.nodes.length, bp.nodes.length⟩
        if B nd.var then cur
        else followOutsideFuel B bp y fuel (if y nd.var then nd.hi else nd.lo)
      else cur

def followOutside (B : Nat → Bool) (bp : BranchingProgram) (y : Nat → Bool) (cur : Nat) : Nat :=
  followOutsideFuel B bp y (bp.nodes.length - cur) cur

/-- `followOutsideFuel` lands at a node `≥ cur`, and `evalBPFuel` from `cur` equals `evalBPFuel`
    from `followOutside` under `mix B xB y`! -/
theorem followOutside_sound (B : Nat → Bool) (bp : BranchingProgram) (hacyc : bp.Acyclic)
    (xB y : Nat → Bool) :
    ∀ (d cur : Nat), bp.nodes.length - cur ≤ d →
      let tgt := followOutsideFuel B bp y d cur
      cur ≤ tgt ∧
      (tgt < bp.nodes.length → B (bp.nodes.getD tgt ⟨0, bp.nodes.length, bp.nodes.length⟩).var = true) ∧
      evalBPFuel bp (mix B xB y) bp.nodes.length cur =
      evalBPFuel bp (mix B xB y) bp.nodes.length tgt := by
  intro d
  induction d with
  | zero =>
    intro cur hd
    have hge : ¬ cur < bp.nodes.length := by omega
    refine ⟨Nat.le_refl _, fun hlt => False.elim (hge hlt), rfl⟩
  | succ k ih =>
    intro cur hd
    by_cases hlt : cur < bp.nodes.length
    · simp only [followOutsideFuel, if_pos hlt]
      let nd := bp.nodes.getD cur ⟨0, bp.nodes.length, bp.nodes.length⟩
      by_cases hB : B nd.var = true
      · rw [if_pos hB]
        exact ⟨Nat.le_refl _, fun _ => hB, rfl⟩
      · have hBf : B nd.var = false := by cases h : B nd.var <;> simp_all
        rw [if_neg hB]
        have hnd := hacyc cur hlt
        let nxt := if y nd.var then nd.hi else nd.lo
        have hnxt_gt : cur < nxt := by
          dsimp only [nxt, nd]; cases y nd.var
          · exact hnd.1
          · exact hnd.2
        have hrec := ih nxt (by omega)
        dsimp only [nxt, nd] at hrec hnxt_gt
        refine ⟨by omega, hrec.2.1, ?_⟩
        -- One step of evalBPFuel from cur jumps to nxt!
        have heval_step : evalBPFuel bp (mix B xB y) bp.nodes.length cur =
            evalBPFuel bp (mix B xB y) bp.nodes.length nxt := by
          have h1 := evalBPFuel_irrel bp hacyc (mix B xB y) bp.nodes.length cur
            bp.nodes.length (bp.nodes.length + 1) (by omega) (by omega) (by omega)
          rw [h1]
          simp only [evalBPFuel, if_pos hlt]
          have hmix : mix B xB y nd.var = y nd.var := by simp [mix, hBf]
          change evalBPFuel bp (mix B xB y) bp.nodes.length (if mix B xB y nd.var then nd.hi else nd.lo) = _
          rw [hmix]
        exact heval_step.trans hrec.2.2
    · dsimp only
      rw [followOutsideFuel, if_neg hlt]
      exact ⟨Nat.le_refl _, fun h => False.elim (hlt h), rfl⟩

/-- Map any target node (either in `bNodes` or a sink) into `{0, ..., bNodes.length + 1}`! -/
def indexInList (xs : List Nat) (target : Nat) : Nat :=
  match xs with
  | [] => 0
  | a :: rest => if a == target then 0 else 1 + indexInList rest target

theorem indexInList_lt_of_mem (xs : List Nat) (t : Nat) (h : t ∈ xs) :
    indexInList xs t < xs.length := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    simp only [indexInList, List.length_cons]
    by_cases hat : a = t
    · subst hat; simp
    · have hbf : (a == t) = false := by cases h' : (a == t) <;> simp_all
      rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [List.mem_cons] at h
      rcases h with rfl | hr
      · exact False.elim (hat rfl)
      · have := ih hr; omega

theorem indexInList_inj_of_mem (xs : List Nat) (t1 t2 : Nat)
    (h1 : t1 ∈ xs) (h2 : t2 ∈ xs) (heq : indexInList xs t1 = indexInList xs t2) :
    t1 = t2 := by
  induction xs with
  | nil => cases h1
  | cons a rest ih =>
    simp only [indexInList] at heq
    by_cases ha1 : a = t1
    · subst ha1; simp at heq
      by_cases ha2 : a = t2
      · exact ha2
      · rw [if_neg ha2] at heq; omega
    · have hbf1 : (a == t1) = false := by cases h' : (a == t1) <;> simp_all
      rw [hbf1] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
      by_cases ha2 : a = t2
      · subst ha2; simp at heq
      · have hbf2 : (a == t2) = false := by cases h' : (a == t2) <;> simp_all
        rw [hbf2] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
        simp only [List.mem_cons] at h1 h2
        rcases h1 with rfl | hr1
        · exact False.elim (ha1 rfl)
        · rcases h2 with rfl | hr2
          · exact False.elim (ha2 rfl)
          · exact ih hr1 hr2 (by omega)

def encodeBPTarget (B : Nat → Bool) (bp : BranchingProgram) (tgt : Nat) : Nat :=
  let bNodes := bpBlockNodes B bp
  if tgt < bp.nodes.length then
    indexInList bNodes tgt
  else if tgt == bp.nodes.length then
    bNodes.length
  else
    bNodes.length + 1

theorem encodeBPTarget_lt (B : Nat → Bool) (bp : BranchingProgram) (tgt : Nat)
    (hvalid : tgt < bp.nodes.length → B (bp.nodes.getD tgt ⟨0, bp.nodes.length, bp.nodes.length⟩).var = true) :
    encodeBPTarget B bp tgt < bpCountIn B bp + 2 := by
  unfold encodeBPTarget bpCountIn
  by_cases hlt : tgt < bp.nodes.length
  · rw [if_pos hlt]
    have hmem : tgt ∈ bpBlockNodes B bp := by
      unfold bpBlockNodes
      rw [List.mem_filter, mem_range_iff]
      exact ⟨hlt, hvalid hlt⟩
    have := indexInList_lt_of_mem (bpBlockNodes B bp) tgt hmem
    omega
  · rw [if_neg hlt]
    split <;> omega

/-- If two valid targets have the SAME `encodeBPTarget`, then either BOTH are the exact same
    internal `B`-node, OR BOTH are the same sink (`false` or `true`)! -/
theorem encodeBPTarget_eq_cases (B : Nat → Bool) (bp : BranchingProgram) (t1 t2 : Nat)
    (hv1 : t1 < bp.nodes.length → B (bp.nodes.getD t1 ⟨0, bp.nodes.length, bp.nodes.length⟩).var = true)
    (hv2 : t2 < bp.nodes.length → B (bp.nodes.getD t2 ⟨0, bp.nodes.length, bp.nodes.length⟩).var = true)
    (heq : encodeBPTarget B bp t1 = encodeBPTarget B bp t2) :
    (t1 < bp.nodes.length ∧ t2 < bp.nodes.length ∧ t1 = t2) ∨
    (¬ t1 < bp.nodes.length ∧ ¬ t2 < bp.nodes.length ∧ (t1 == bp.nodes.length) = (t2 == bp.nodes.length)) := by
  unfold encodeBPTarget at heq
  by_cases h1 : t1 < bp.nodes.length
  · have hm1 : t1 ∈ bpBlockNodes B bp := by
      unfold bpBlockNodes; rw [List.mem_filter, mem_range_iff]; exact ⟨h1, hv1 h1⟩
    have hlt1 := indexInList_lt_of_mem (bpBlockNodes B bp) t1 hm1
    rw [if_pos h1] at heq
    by_cases h2 : t2 < bp.nodes.length
    · have hm2 : t2 ∈ bpBlockNodes B bp := by
        unfold bpBlockNodes; rw [List.mem_filter, mem_range_iff]; exact ⟨h2, hv2 h2⟩
      rw [if_pos h2] at heq
      left; exact ⟨h1, h2, indexInList_inj_of_mem (bpBlockNodes B bp) t1 t2 hm1 hm2 heq⟩
    · rw [if_neg h2] at heq
      split at heq <;> omega
  · rw [if_neg h1] at heq
    by_cases h2 : t2 < bp.nodes.length
    · have hm2 : t2 ∈ bpBlockNodes B bp := by
        unfold bpBlockNodes; rw [List.mem_filter, mem_range_iff]; exact ⟨h2, hv2 h2⟩
      have hlt2 := indexInList_lt_of_mem (bpBlockNodes B bp) t2 hm2
      rw [if_pos h2] at heq
      split at heq <;> omega
    · rw [if_neg h2] at heq
      right; refine ⟨h1, h2, ?_⟩
      cases h1s : (t1 == bp.nodes.length) <;> cases h2s : (t2 == bp.nodes.length) <;>
        simp_all

/-- **Nečiporuk Branching-Program Signature (`bpSig`):**
    Length `2 * S_i + 1` over `{0, ..., S_i + 1}`:
    - Entry 0: encoded landing target of `bp.start` under `y`.
    - For each `B`-node `i` in `bpBlockNodes B bp`: encoded landing targets of `nd.lo` and `nd.hi`. -/
def bpSigEntries (B : Nat → Bool) (bp : BranchingProgram) (y : Nat → Bool) : List Nat → List Nat
  | [] => []
  | i :: rest =>
      let nd := bp.nodes.getD i ⟨0, bp.nodes.length, bp.nodes.length⟩
      encodeBPTarget B bp (followOutsideFuel B bp y bp.nodes.length nd.lo) ::
      encodeBPTarget B bp (followOutsideFuel B bp y bp.nodes.length nd.hi) ::
      bpSigEntries B bp y rest

def bpSig (B : Nat → Bool) (bp : BranchingProgram) (y : Nat → Bool) : List Nat :=
  encodeBPTarget B bp (followOutsideFuel B bp y bp.nodes.length bp.start) ::
  bpSigEntries B bp y (bpBlockNodes B bp)

theorem bpSigEntries_length (B : Nat → Bool) (bp : BranchingProgram) (y : Nat → Bool) (xs : List Nat) :
    (bpSigEntries B bp y xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => simp only [bpSigEntries, List.length_cons, ih]; omega

theorem bpSig_length (B : Nat → Bool) (bp : BranchingProgram) (y : Nat → Bool) :
    (bpSig B bp y).length = 2 * bpCountIn B bp + 1 := by
  simp only [bpSig, bpCountIn, List.length_cons, bpSigEntries_length]

theorem bpSigEntries_lt (B : Nat → Bool) (bp : BranchingProgram) (hacyc : bp.Acyclic)
    (y : Nat → Bool) (xs : List Nat) :
    ∀ a, a ∈ bpSigEntries B bp y xs → a < bpCountIn B bp + 2 := by
  induction xs with
  | nil => intro a ha; cases ha
  | cons i rest ih =>
    intro a ha
    simp only [bpSigEntries, List.mem_cons] at ha
    let nd := bp.nodes.getD i ⟨0, bp.nodes.length, bp.nodes.length⟩
    rcases ha with rfl | rfl | hr
    · exact encodeBPTarget_lt B bp _ (followOutside_sound B bp hacyc y y bp.nodes.length nd.lo (by omega)).2.1
    · exact encodeBPTarget_lt B bp _ (followOutside_sound B bp hacyc y y bp.nodes.length nd.hi (by omega)).2.1
    · exact ih a hr

theorem bpSig_lt (B : Nat → Bool) (bp : BranchingProgram) (hacyc : bp.Acyclic) (y : Nat → Bool) :
    ∀ a, a ∈ bpSig B bp y → a < bpCountIn B bp + 2 := by
  intro a ha
  simp only [bpSig, List.mem_cons] at ha
  rcases ha with rfl | hr
  · exact encodeBPTarget_lt B bp _ (followOutside_sound B bp hacyc y y bp.nodes.length bp.start (by omega)).2.1
  · exact bpSigEntries_lt B bp hacyc y _ a hr

theorem bpSigEntries_eq_mem (B : Nat → Bool) (bp : BranchingProgram) (y1 y2 : Nat → Bool)
    (xs : List Nat) (heq : bpSigEntries B bp y1 xs = bpSigEntries B bp y2 xs) :
    ∀ i, i ∈ xs →
      let nd := bp.nodes.getD i ⟨0, bp.nodes.length, bp.nodes.length⟩
      encodeBPTarget B bp (followOutsideFuel B bp y1 bp.nodes.length nd.lo) =
      encodeBPTarget B bp (followOutsideFuel B bp y2 bp.nodes.length nd.lo) ∧
      encodeBPTarget B bp (followOutsideFuel B bp y1 bp.nodes.length nd.hi) =
      encodeBPTarget B bp (followOutsideFuel B bp y2 bp.nodes.length nd.hi) := by
  induction xs with
  | nil => intro i hi; cases hi
  | cons a rest ih =>
    simp only [bpSigEntries, List.cons.injEq] at heq
    intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hr
    · exact ⟨heq.1, heq.2.1⟩
    · exact ih heq.2.2 i hr

/-- **Exact Soundness of `bpSig`:**
    Two outside assignments `y1, y2` with identical `bpSig` induce the EXACT SAME residual
    function of `evalBP bp` on block `B` for ALL `xB`! -/
theorem bpSig_eq_implies_eval_eq (B : Nat → Bool) (bp : BranchingProgram) (hacyc : bp.Acyclic)
    (y1 y2 : Nat → Bool) (heq : bpSig B bp y1 = bpSig B bp y2) (xB : Nat → Bool) :
    evalBP bp (mix B xB y1) = evalBP bp (mix B xB y2) := by
  simp only [bpSig, List.cons.injEq] at heq
  rcases heq with ⟨hstart, hentries⟩
  have hmemEq := bpSigEntries_eq_mem B bp y1 y2 (bpBlockNodes B bp) hentries
  -- Prove by induction on d = bp.nodes.length - cur that for EVERY node cur ∈ bpBlockNodes B bp,
  -- evalBPFuel under y1 and y2 agree!
  have hnodes : ∀ (d cur : Nat), bp.nodes.length - cur ≤ d → cur ∈ bpBlockNodes B bp →
      evalBPFuel bp (mix B xB y1) bp.nodes.length cur =
      evalBPFuel bp (mix B xB y2) bp.nodes.length cur := by
    intro d
    induction d with
    | zero =>
      intro cur hd hm
      unfold bpBlockNodes at hm; rw [List.mem_filter, mem_range_iff] at hm
      omega
    | succ k ih =>
      intro cur hd hm
      have hm' := hm
      unfold bpBlockNodes at hm'; rw [List.mem_filter, mem_range_iff] at hm'
      have hcur_lt : cur < bp.nodes.length := hm'.1
      have hcur_B : B (bp.nodes.getD cur ⟨0, bp.nodes.length, bp.nodes.length⟩).var = true := hm'.2
      let nd := bp.nodes.getD cur ⟨0, bp.nodes.length, bp.nodes.length⟩
      have hnd := hacyc cur hcur_lt
      -- Take 1 step from cur (reads xB nd.var, identical in y1 and y2!)
      have hstep : ∀ y, evalBPFuel bp (mix B xB y) bp.nodes.length cur =
          evalBPFuel bp (mix B xB y) bp.nodes.length (if xB nd.var then nd.hi else nd.lo) := by
        intro y
        rw [evalBPFuel_irrel bp hacyc (mix B xB y) bp.nodes.length cur
              bp.nodes.length (bp.nodes.length + 1) (by omega) (by omega) (by omega)]
        simp only [evalBPFuel, if_pos hcur_lt]
        have hmix : mix B xB y nd.var = xB nd.var := by dsimp only [nd]; simp only [mix, hcur_B, ↓reduceIte]
        change evalBPFuel bp (mix B xB y) bp.nodes.length (if mix B xB y nd.var then nd.hi else nd.lo) = _
        rw [hmix]
      rw [hstep y1, hstep y2]
      let nxt := if xB nd.var then nd.hi else nd.lo
      have hnxt_gt : cur < nxt := by
        dsimp only [nxt, nd]; cases xB nd.var
        · exact hnd.1
        · exact hnd.2
      have hf1 := followOutside_sound B bp hacyc xB y1 bp.nodes.length nxt (by omega)
      have hf2 := followOutside_sound B bp hacyc xB y2 bp.nodes.length nxt (by omega)
      rw [hf1.2.2, hf2.2.2]
      have hcode : encodeBPTarget B bp (followOutsideFuel B bp y1 bp.nodes.length nxt) =
                   encodeBPTarget B bp (followOutsideFuel B bp y2 bp.nodes.length nxt) := by
        have hp := hmemEq cur hm
        dsimp only [nxt, nd]
        cases xB nd.var
        · exact hp.1
        · exact hp.2
      rcases encodeBPTarget_eq_cases B bp _ _ hf1.2.1 hf2.2.1 hcode with
        ⟨ht1, ht2, hteq⟩ | ⟨hge1, hge2, hsink⟩
      · rw [hteq]
        have ht_mem : followOutsideFuel B bp y2 bp.nodes.length nxt ∈ bpBlockNodes B bp := by
          unfold bpBlockNodes; rw [List.mem_filter, mem_range_iff]
          exact ⟨ht2, hf2.2.1 ht2⟩
        exact ih _ (by omega) ht_mem
      · rw [evalBPFuel_irrel bp hacyc (mix B xB y1) bp.nodes.length _ bp.nodes.length 0 (by omega) (by omega) (by omega)]
        rw [evalBPFuel_irrel bp hacyc (mix B xB y2) bp.nodes.length _ bp.nodes.length 0 (by omega) (by omega) (by omega)]
        simp [evalBPFuel, hsink]
  -- Now apply at bp.start!
  unfold evalBP
  have hs1 := followOutside_sound B bp hacyc xB y1 bp.nodes.length bp.start (by omega)
  have hs2 := followOutside_sound B bp hacyc xB y2 bp.nodes.length bp.start (by omega)
  rw [hs1.2.2, hs2.2.2]
  rcases encodeBPTarget_eq_cases B bp _ _ hs1.2.1 hs2.2.1 hstart with
    ⟨ht1, ht2, hteq⟩ | ⟨hge1, hge2, hsink⟩
  · rw [hteq]
    have ht_mem : followOutsideFuel B bp y2 bp.nodes.length bp.start ∈ bpBlockNodes B bp := by
      unfold bpBlockNodes; rw [List.mem_filter, mem_range_iff]
      exact ⟨ht2, hs2.2.1 ht2⟩
    exact hnodes bp.nodes.length _ (by omega) ht_mem
  · rw [evalBPFuel_irrel bp hacyc (mix B xB y1) bp.nodes.length _ bp.nodes.length 0 (by omega) (by omega) (by omega)]
    rw [evalBPFuel_irrel bp hacyc (mix B xB y2) bp.nodes.length _ bp.nodes.length 0 (by omega) (by omega) (by omega)]
    simp [evalBPFuel, hsink]

/-- **Nečiporuk Branching-Program Capacity Theorem (`bp_neciporuk_capacity`):**
    If an acyclic branching program `bp` has `M` pairwise-distinct residual subfunctions on block `B`,
    then **`M ≤ (S_i + 2) ^ (2 * S_i + 1)`** where `S_i = bpCountIn B bp`! -/
theorem bp_neciporuk_capacity (B : Nat → Bool) (bp : BranchingProgram) (hacyc : bp.Acyclic)
    (M : Nat) (ys : Nat → (Nat → Bool))
    (hdist : ∀ i j, i < M → j < M → i ≠ j →
      ∃ xB, evalBP bp (mix B xB (ys i)) ≠ evalBP bp (mix B xB (ys j))) :
    M ≤ (bpCountIn B bp + 2) ^ (2 * bpCountIn B bp + 1) := by
  apply injective_vecs_le_pow M (bpCountIn B bp + 2) (2 * bpCountIn B bp + 1) (fun i => bpSig B bp (ys i))
  · intro i _; exact bpSig_length B bp (ys i)
  · intro i _ a ha; exact bpSig_lt B bp hacyc (ys i) a ha
  · intro i j hi hj heq
    by_cases hij : i = j
    · exact hij
    · exfalso
      rcases hdist i j hi hj hij with ⟨xB, hxB⟩
      exact hxB (bpSig_eq_implies_eval_eq B bp hacyc (ys i) (ys j) heq xB)

/-! ## Section 4: Concrete Element Distinctness (`ED_{m, 2t}`) & `2^(t * (m - 1))` Subfunctions -/

/-- Block membership predicate: block `i` owns bit indices `[k * i, k * (i + 1))`. -/
def inBlock (k i : Nat) (v : Nat) : Bool :=
  (k * i ≤ v) && (v < k * (i + 1))

/-- Read the `k`-bit unsigned integer stored in block `i` of bitstring `x : Nat → Bool`. -/
def readBitsAux (base : Nat) (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | b + 1 => readBitsAux base x b + (if x (base + b) then 2 ^ b else 0)

def readBlock (k i : Nat) (x : Nat → Bool) : Nat :=
  readBitsAux (k * i) x k

/-- Binary encoding of natural number `val` into bit `b`: `(val / 2^b) % 2 == 1`. -/
def natBit (val b : Nat) : Bool :=
  (val / 2 ^ b) % 2 == 1

theorem readBitsAux_natBit (base val : Nat) :
    ∀ k, readBitsAux base (fun v => natBit val (v - base)) k = val % 2 ^ k := by
  intro k
  induction k with
  | zero => simp [readBitsAux, Nat.mod_one]
  | succ b ih =>
    simp only [readBitsAux, ih, Nat.add_sub_cancel_left]
    unfold natBit
    have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
    have hpos : 0 < 2 ^ b := pow2_pos b
    have hdivmod : val % (2 ^ b * 2) = val % 2 ^ b + 2 ^ b * ((val / 2 ^ b) % 2) := by
      have h1 := Nat.div_add_mod val (2 ^ b)
      have h2 := Nat.div_add_mod (val / 2 ^ b) 2
      have h3 : val = (2 ^ b * 2) * (val / 2 ^ b / 2) + (val % 2 ^ b + 2 ^ b * ((val / 2 ^ b) % 2)) := by
        have : 2 ^ b * (val / 2 ^ b) = 2 ^ b * (2 * (val / 2 ^ b / 2) + val / 2 ^ b % 2) := by
          rw [h2]
        rw [Nat.mul_add] at this
        have hcomm : 2 ^ b * (2 * (val / 2 ^ b / 2)) = (2 ^ b * 2) * (val / 2 ^ b / 2) := by
          rw [Nat.mul_assoc]
        omega
      have hlt : val % 2 ^ b + 2 ^ b * ((val / 2 ^ b) % 2) < 2 ^ b * 2 := by
        have hm1 : val % 2 ^ b < 2 ^ b := Nat.mod_lt val hpos
        have hm2 : (val / 2 ^ b) % 2 ≤ 1 := by omega
        have hmul : 2 ^ b * ((val / 2 ^ b) % 2) ≤ 2 ^ b * 1 := Nat.mul_le_mul_left (2 ^ b) hm2
        omega
      have h4 : (2 ^ b * 2 * (val / 2 ^ b / 2) + (val % 2 ^ b + 2 ^ b * ((val / 2 ^ b) % 2))) % (2 ^ b * 2) =
          val % 2 ^ b + 2 ^ b * ((val / 2 ^ b) % 2) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rwa [← h3] at h4
    rw [hpow, hdivmod]
    have hm2 : (val / 2 ^ b) % 2 = 0 ∨ (val / 2 ^ b) % 2 = 1 := by omega
    rcases hm2 with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp

theorem readBitsAux_congr (base : Nat) (x1 x2 : Nat → Bool) (k : Nat)
    (h : ∀ b, b < k → x1 (base + b) = x2 (base + b)) :
    readBitsAux base x1 k = readBitsAux base x2 k := by
  induction k with
  | zero => rfl
  | succ b ih =>
    simp only [readBitsAux, ih (fun j hj => h j (by omega)), h b (by omega)]

/-- **Concrete Element Distinctness Boolean Function (`elemDistinct m k`):**
    Returns `true` iff all `m` blocks of `k` bits represent pairwise-distinct numbers! -/
def elemDistinct (m k : Nat) (x : Nat → Bool) : Bool :=
  (List.range m).all (fun i =>
    (List.range m).all (fun j => (i == j) || (readBlock k i x != readBlock k j x)))

theorem elemDistinct_eq_true_iff (m k : Nat) (x : Nat → Bool) :
    elemDistinct m k x = true ↔
    ∀ i j, i < m → j < m → i ≠ j → readBlock k i x ≠ readBlock k j x := by
  unfold elemDistinct
  rw [List.all_eq_true]
  constructor
  · intro h i j hi hj hij
    have hi' := h i ((mem_range_iff i m).mpr hi)
    rw [List.all_eq_true] at hi'
    have hj' := hi' j ((mem_range_iff j m).mpr hj)
    rw [Bool.or_eq_true] at hj'
    rcases hj' with heq | hne
    · exact False.elim (hij (beq_iff_eq.mp heq))
    · intro hEq; simp [hEq] at hne
  · intro h i hi
    rw [mem_range_iff] at hi
    rw [List.all_eq_true]
    intro j hj
    rw [mem_range_iff] at hj
    rw [Bool.or_eq_true]
    by_cases hij : i = j
    · left; subst hij; simp
    · right
      have hne := h i j hi hj hij
      cases hc : (readBlock k i x == readBlock k j x) with
      | false => simp [bne, hc]
      | true => exact False.elim (hne (beq_iff_eq.mp hc))

/-- Helper: base-`m` digit extraction: if `c1 ≠ c2 < m ^ len`, some digit `p < len` differs! -/
theorem base_m_digits_diff (m : Nat) :
    ∀ (len c1 c2 : Nat), c1 < m ^ len → c2 < m ^ len → c1 ≠ c2 →
      ∃ p, p < len ∧ (c1 / m ^ p) % m ≠ (c2 / m ^ p) % m := by
  intro len
  induction len with
  | zero => intro c1 c2 h1 h2 hne; simp at h1 h2; omega
  | succ k ih =>
    intro c1 c2 h1 h2 hne
    by_cases h0 : c1 % m ≠ c2 % m
    · exact ⟨0, by omega, by simpa using h0⟩
    · have hmod : c1 % m = c2 % m := by omega
      have hdiv_ne : c1 / m ≠ c2 / m := by
        intro hd
        have e1 := Nat.div_add_mod c1 m
        have e2 := Nat.div_add_mod c2 m
        rw [hd, hmod] at e1; omega
      have h1' : c1 / m < m ^ k := by
        rw [Nat.pow_succ] at h1
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h1)
      have h2' : c2 / m < m ^ k := by
        rw [Nat.pow_succ] at h2
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h2)
      rcases ih (c1 / m) (c2 / m) h1' h2' hdiv_ne with ⟨p, hp, hdiff⟩
      refine ⟨p + 1, by omega, ?_⟩
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ] at hdiff
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ] at hdiff
      exact hdiff

/-- Construct the outside assignment `edWitness t blk code` for `ED_{2^t, 2t}` on block `blk < 2^t`:
    For every other block `j ≠ blk`, assign its bucket rank `pos = if j < blk then j else j - 1`
    the number `pos * 2^t + digit(code, pos) < (2^t)^2 = 2^(2t)`! -/
def blockPos (blk j : Nat) : Nat := if j < blk then j else j - 1

def edBlockVal (t blk code j : Nat) : Nat :=
  let m := 2 ^ t
  let pos := blockPos blk j
  pos * m + (code / m ^ pos) % m

def edWitness (t blk code : Nat) : Nat → Bool :=
  fun v =>
    let k := 2 * t
    let j := v / k
    let b := v % k
    natBit (edBlockVal t blk code j) b

/-- Construct block-`blk` input setting block `blk` to `val < 2^(2t)`. -/
def edBlockInput (t blk val : Nat) : Nat → Bool :=
  fun v => natBit val (v - (2 * t) * blk)

theorem readBlock_mix_self (t blk val : Nat) (hval : val < 2 ^ (2 * t))
    (y : Nat → Bool) :
    readBlock (2 * t) blk (mix (inBlock (2 * t) blk) (edBlockInput t blk val) y) = val := by
  unfold readBlock
  have hcongr : readBitsAux (2 * t * blk) (mix (inBlock (2 * t) blk) (edBlockInput t blk val) y) (2 * t) =
      readBitsAux (2 * t * blk) (fun v => natBit val (v - 2 * t * blk)) (2 * t) := by
    apply readBitsAux_congr
    intro b hb
    have hin : inBlock (2 * t) blk (2 * t * blk + b) = true := by
      unfold inBlock
      have h1 : 2 * t * blk ≤ 2 * t * blk + b := by omega
      have h2 : 2 * t * blk + b < 2 * t * (blk + 1) := by rw [Nat.mul_succ]; omega
      simp [h1, h2]
    simp [mix, hin, edBlockInput]
  rw [hcongr, readBitsAux_natBit, Nat.mod_eq_of_lt hval]

theorem readBlock_mix_other (t blk code j : Nat) (ht : t ≥ 1) (hj : j < 2 ^ t) (hjb : j ≠ blk)
    (xB : Nat → Bool) :
    readBlock (2 * t) j (mix (inBlock (2 * t) blk) xB (edWitness t blk code)) =
    edBlockVal t blk code j := by
  unfold readBlock
  have hlt_val : edBlockVal t blk code j < 2 ^ (2 * t) := by
    unfold edBlockVal
    dsimp only
    have hm_pos : 0 < 2 ^ t := pow2_pos t
    have hpos_lt : blockPos blk j < 2 ^ t := by
      unfold blockPos; split <;> omega
    have hmod_lt : (code / (2 ^ t) ^ blockPos blk j) % 2 ^ t < 2 ^ t := Nat.mod_lt _ hm_pos
    have hsq : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by
      rw [← Nat.pow_add, Nat.two_mul]
    have h1 : blockPos blk j * 2 ^ t + 2 ^ t ≤ 2 ^ t * 2 ^ t := by
      have : (blockPos blk j + 1) * 2 ^ t ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega
  have hcongr : readBitsAux (2 * t * j) (mix (inBlock (2 * t) blk) xB (edWitness t blk code)) (2 * t) =
      readBitsAux (2 * t * j) (fun v => natBit (edBlockVal t blk code j) (v - 2 * t * j)) (2 * t) := by
    apply readBitsAux_congr
    intro b hb
    have hout : inBlock (2 * t) blk (2 * t * j + b) = false := by
      unfold inBlock
      by_cases hlt : j < blk
      · have h1 : ¬ (2 * t * blk ≤ 2 * t * j + b) := by
          have : 2 * t * (j + 1) ≤ 2 * t * blk := Nat.mul_le_mul_left (2 * t) (by omega)
          rw [Nat.mul_succ] at this; omega
        simp [h1]
      · have hgt : blk + 1 ≤ j := by omega
        have h2 : ¬ (2 * t * j + b < 2 * t * (blk + 1)) := by
          have : 2 * t * (blk + 1) ≤ 2 * t * j := Nat.mul_le_mul_left (2 * t) hgt
          omega
        simp [h2]
    simp only [mix, hout, Bool.false_eq_true, ↓reduceIte, edWitness]
    have hdiv : (2 * t * j + b) / (2 * t) = j := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero]
    have hmod : (2 * t * j + b) % (2 * t) = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have hsub : 2 * t * j + b - 2 * t * j = b := by omega
    rw [hdiv, hmod, hsub]
  rw [hcongr, readBitsAux_natBit, Nat.mod_eq_of_lt hlt_val]

theorem blockPos_inj {blk j1 j2 : Nat} (h1 : j1 ≠ blk) (h2 : j2 ≠ blk)
    (heq : blockPos blk j1 = blockPos blk j2) : j1 = j2 := by
  unfold blockPos at heq
  by_cases c1 : j1 < blk <;> by_cases c2 : j2 < blk <;> simp_all <;> omega

/-- **Concrete Element Distinctness Subfunction Explosion (`ed_block_subfunctions_ge`):**
    On EVERY block `blk < 2^t` of `ED_{2^t, 2t}`, the `2^(t * (2^t - 1))` bucket-witnesses
    `edWitness t blk c` (`c < 2^(t * (2^t - 1))`) induce **PAIRWISE-DISTINCT** residual
    subfunctions of `elemDistinct (2^t) (2*t)`! -/
theorem ed_block_subfunctions_ge (t blk : Nat) (ht : t ≥ 1) (hblk : blk < 2 ^ t) :
    ∀ c1 c2, c1 < 2 ^ (t * (2 ^ t - 1)) → c2 < 2 ^ (t * (2 ^ t - 1)) → c1 ≠ c2 →
      ∃ xB, elemDistinct (2 ^ t) (2 * t) (mix (inBlock (2 * t) blk) xB (edWitness t blk c1)) ≠
            elemDistinct (2 ^ t) (2 * t) (mix (inBlock (2 * t) blk) xB (edWitness t blk c2)) := by
  intro c1 c2 hc1 hc2 hne
  have hm_ge2 : 2 ^ t ≥ 2 := by
    have := pow2_mono ht; simpa using this
  have hpow_eq : (2 ^ t) ^ (2 ^ t - 1) = 2 ^ (t * (2 ^ t - 1)) := by
    rw [Nat.pow_mul]
  rw [← hpow_eq] at hc1 hc2
  rcases base_m_digits_diff (2 ^ t) (2 ^ t - 1) c1 c2 hc1 hc2 hne with ⟨p, hp, hdiff⟩
  -- Pick the unique block j0 ≠ blk whose blockPos is p!
  let j0 : Nat := if p < blk then p else p + 1
  have hj0_lt : j0 < 2 ^ t := by dsimp only [j0]; split <;> omega
  have hj0_ne : j0 ≠ blk := by dsimp only [j0]; split <;> omega
  have hj0_pos : blockPos blk j0 = p := by
    unfold blockPos; dsimp only [j0]
    by_cases hpb : p < blk
    · rw [if_pos hpb, if_pos hpb]
    · rw [if_neg hpb, if_neg (by omega)]; omega
  -- Set block blk to val = edBlockVal t blk c1 j0!
  let val := edBlockVal t blk c1 j0
  have hval_lt : val < 2 ^ (2 * t) := by
    dsimp only [val]; unfold edBlockVal; dsimp only
    have hm_pos : 0 < 2 ^ t := by omega
    have hmod_lt : (c1 / (2 ^ t) ^ blockPos blk j0) % 2 ^ t < 2 ^ t := Nat.mod_lt _ hm_pos
    have hsq : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [← Nat.pow_add, Nat.two_mul]
    have h1 : (blockPos blk j0 + 1) * 2 ^ t ≤ 2 ^ t * 2 ^ t :=
      Nat.mul_le_mul_right (2 ^ t) (by rw [hj0_pos]; omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  refine ⟨edBlockInput t blk val, ?_⟩
  -- Under c1: block blk and block j0 BOTH equal val -> elemDistinct = false!
  have hfalse1 : elemDistinct (2 ^ t) (2 * t)
      (mix (inBlock (2 * t) blk) (edBlockInput t blk val) (edWitness t blk c1)) = false := by
    cases h : elemDistinct (2 ^ t) (2 * t)
        (mix (inBlock (2 * t) blk) (edBlockInput t blk val) (edWitness t blk c1)) with
    | false => rfl
    | true =>
      rw [elemDistinct_eq_true_iff] at h
      have hne_blk := h blk j0 hblk hj0_lt hj0_ne.symm
      rw [readBlock_mix_self t blk val hval_lt,
          readBlock_mix_other t blk c1 j0 ht hj0_lt hj0_ne] at hne_blk
      exact False.elim (hne_blk rfl)
  -- Under c2: ALL blocks are pairwise distinct -> elemDistinct = true!
  have htrue2 : elemDistinct (2 ^ t) (2 * t)
      (mix (inBlock (2 * t) blk) (edBlockInput t blk val) (edWitness t blk c2)) = true := by
    rw [elemDistinct_eq_true_iff]
    intro i j hi hj hij
    have hm_pos : 0 < 2 ^ t := by omega
    -- Helper: edBlockVal at two different positions p1 ≠ p2 never collide (disjoint buckets!)
    have hbucket_ne : ∀ a1 a2 b1 b2, b1 < 2 ^ t → b2 < 2 ^ t → a1 ≠ a2 →
        a1 * 2 ^ t + b1 ≠ a2 * 2 ^ t + b2 := by
      intro a1 a2 b1 b2 hb1 hb2 ha hEq
      by_cases hlt : a1 < a2
      · have : (a1 + 1) * 2 ^ t ≤ a2 * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · have : (a2 + 1) * 2 ^ t ≤ a1 * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    by_cases hib : i = blk
    · subst hib
      have hjb : j ≠ i := hij.symm
      rw [readBlock_mix_self t i val hval_lt, readBlock_mix_other t i c2 j ht hj hjb]
      dsimp only [val]; unfold edBlockVal; dsimp only; rw [hj0_pos]
      by_cases hpj : p = blockPos i j
      · rw [← hpj]; intro hEq; exact hdiff (by omega)
      · exact hbucket_ne p (blockPos i j) _ _ (Nat.mod_lt _ hm_pos) (Nat.mod_lt _ hm_pos) hpj
    · by_cases hjb : j = blk
      · subst hjb
        rw [readBlock_mix_other t j c2 i ht hi hib, readBlock_mix_self t j val hval_lt]
        dsimp only [val]; unfold edBlockVal; dsimp only; rw [hj0_pos]
        by_cases hpi : blockPos j i = p
        · rw [hpi]; intro hEq; exact hdiff (by omega)
        · exact hbucket_ne (blockPos j i) p _ _ (Nat.mod_lt _ hm_pos) (Nat.mod_lt _ hm_pos) hpi
      · rw [readBlock_mix_other t blk c2 i ht hi hib, readBlock_mix_other t blk c2 j ht hj hjb]
        unfold edBlockVal; dsimp only
        have hpos_ne : blockPos blk i ≠ blockPos blk j :=
          fun hEq => hij (blockPos_inj hib hjb hEq)
        exact hbucket_ne (blockPos blk i) (blockPos blk j) _ _
          (Nat.mod_lt _ hm_pos) (Nat.mod_lt _ hm_pos) hpos_ne
  rw [hfalse1, htrue2]; decide

/-! ## Section 5: Disjoint Block Accounting & Unconditional Superlinear Lower Bounds! -/

theorem sumRange_inBlock_le_one (m k v : Nat) (hk : k ≥ 1) :
    sumRange m (fun i => if inBlock k i v then 1 else 0) ≤ 1 := by
  have huniq : ∀ i, inBlock k i v = true → i = v / k := by
    intro i hi
    unfold inBlock at hi
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hi
    have h1 := hi.1
    have h2 : v < k * (i + 1) := hi.2
    have hdm := Nat.div_add_mod v k
    have hml := Nat.mod_lt v (by omega : 0 < k)
    have hdiv1 : i ≤ v / k := by
      by_cases hlt : v / k < i
      · have hle : k * (v / k + 1) ≤ k * i := Nat.mul_le_mul_left k (by omega)
        rw [Nat.mul_succ] at hle; omega
      · omega
    have hdiv2 : v / k < i + 1 := by
      by_cases hge : i + 1 ≤ v / k
      · have hle : k * (i + 1) ≤ k * (v / k) := Nat.mul_le_mul_left k hge
        omega
      · omega
    omega
  -- Prove by induction on n that sumRange n (fun i => if inBlock k i v then 1 else 0) ≤ (if v / k < n then 1 else 0)
  have haux : ∀ n, sumRange n (fun i => if inBlock k i v then 1 else 0) ≤
      if v / k < n then 1 else 0 := by
    intro n
    induction n with
    | zero => simp [sumRange]
    | succ r ih =>
      simp only [sumRange]
      by_cases hrv : r = v / k
      · have hlt : ¬ (v / k < r) := by omega
        have hlt' : v / k < r + 1 := by omega
        rw [if_neg hlt] at ih; rw [if_pos hlt']
        cases inBlock k r v <;> simp <;> omega
      · have hbf : inBlock k r v = false := by
          cases h : inBlock k r v with
          | false => rfl
          | true => exact False.elim (hrv (huniq r h))
        rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hlt : v / k < r
        · rw [if_pos hlt] at ih; rw [if_pos (by omega)]; exact ih
        · rw [if_neg hlt] at ih; rw [if_neg (by omega)]; exact ih
  have := haux m
  split at this <;> omega

theorem sumRange_leafCountIn_le (m k : Nat) (hk : k ≥ 1) (φ : B2Formula) :
    sumRange m (fun i => leafCountIn (inBlock k i) φ) ≤ leafCount φ := by
  induction φ with
  | const _ =>
    have h0 : ∀ n, sumRange n (fun _ => 0) = 0 := by
      intro n; induction n with | zero => rfl | succ r ih => simp [sumRange, ih]
    simpa [leafCountIn, leafCount] using Nat.le_of_eq (h0 m)
  | var v =>
    simpa [leafCountIn, leafCount] using sumRange_inBlock_le_one m k v hk
  | gate _ l r ihl ihr =>
    simp only [leafCountIn, leafCount, sumRange_add]
    omega

theorem sumRange_bpCountIn_le (m k : Nat) (hk : k ≥ 1) (bp : BranchingProgram) :
    sumRange m (fun i => bpCountIn (inBlock k i) bp) ≤ bp.nodes.length := by
  -- Prove for any list `xs : List Nat`, sumRange m (fun i => (xs.filter (inBlock k i ∘ f)).length) ≤ xs.length!
  have hlist : ∀ (xs : List Nat) (f : Nat → Nat),
      sumRange m (fun i => (xs.filter (fun idx => inBlock k i (f idx))).length) ≤ xs.length := by
    intro xs f
    induction xs with
    | nil =>
      have h0 : ∀ n, sumRange n (fun _ => 0) = 0 := by
        intro n; induction n with | zero => rfl | succ r ih => simp [sumRange, ih]
      simpa [List.filter] using Nat.le_of_eq (h0 m)
    | cons a rest ih =>
      have hfc : ∀ i, ((a :: rest).filter (fun idx => inBlock k i (f idx))).length =
          (if inBlock k i (f a) then 1 else 0) + (rest.filter (fun idx => inBlock k i (f idx))).length := by
        intro i; simp only [List.filter_cons]; cases inBlock k i (f a) <;> simp <;> omega
      have hfn : (fun i => ((a :: rest).filter (fun idx => inBlock k i (f idx))).length) =
                 (fun i => (if inBlock k i (f a) then 1 else 0) +
                   (rest.filter (fun idx => inBlock k i (f idx))).length) := funext hfc
      rw [hfn, sumRange_add]
      have h1 := sumRange_inBlock_le_one m k (f a) hk
      simp only [List.length_cons]; omega
  unfold bpCountIn bpBlockNodes
  have h := hlist (List.range bp.nodes.length) (fun idx => (bp.nodes.getD idx ⟨0, bp.nodes.length, bp.nodes.length⟩).var)
  simpa [List.length_range] using h

/-- **UNCONDITIONAL NEČIPORUK `Ω(n^2 / log n)` FULL-BASIS `B_2` FORMULA LOWER BOUND
    (`ed_formula_n2_over_log_n`):**
    For EVERY `t ≥ 2` (`m = 2^t`, `n = 2 * t * 2^t` input bits) and EVERY full-basis `B_2`
    formula `φ` computing Element Distinctness `elemDistinct (2^t) (2*t)`:
      1. `2^t * (2^t - 1) * t ≤ 4 * leafCount φ`
      2. **`n ^ 2 ≤ 32 * t * leafCount φ`** (`leafCount φ = Ω(n^2 / log n)`)! -/
theorem ed_formula_n2_over_log_n (t : Nat) (ht : t ≥ 2) (φ : B2Formula)
    (hcomp : ∀ x, evalFormula φ x = elemDistinct (2 ^ t) (2 * t) x) :
    2 ^ t * (2 ^ t - 1) * t ≤ 4 * leafCount φ ∧
    (2 * t * 2 ^ t) ^ 2 ≤ 32 * t * leafCount φ := by
  have hMgt2 : 2 ^ (t * (2 ^ t - 1)) > 2 := by
    have h2t : 2 ^ t ≥ 4 := by have := pow2_mono ht; simpa using this
    have hexp : t * (2 ^ t - 1) ≥ 2 := by
      have : 2 * 3 ≤ t * (2 ^ t - 1) := Nat.mul_le_mul ht (by omega)
      omega
    have := pow2_mono hexp
    simpa using (show 2 < 2 ^ (t * (2 ^ t - 1)) by omega)
  have hblock : ∀ blk, blk < 2 ^ t → t * (2 ^ t - 1) ≤ 4 * leafCountIn (inBlock (2 * t) blk) φ := by
    intro blk hblk
    have hcap := formula_neciporuk_capacity (inBlock (2 * t) blk) φ
      (2 ^ (t * (2 ^ t - 1))) hMgt2 (fun c => edWitness t blk c)
      (fun c1 c2 hc1 hc2 hne => by
        rcases ed_block_subfunctions_ge t blk (by omega) hblk c1 c2 hc1 hc2 hne with ⟨xB, hxB⟩
        exact ⟨xB, by rw [hcomp, hcomp]; exact hxB⟩)
    exact pow2_le_iff hcap
  have hsum1 : 2 ^ t * (t * (2 ^ t - 1)) ≤ sumRange (2 ^ t) (fun blk => 4 * leafCountIn (inBlock (2 * t) blk) φ) :=
    sumRange_ge_const (2 ^ t) (t * (2 ^ t - 1)) _ hblock
  rw [sumRange_mul_left] at hsum1
  have hsum2 := sumRange_leafCountIn_le (2 ^ t) (2 * t) (by omega) φ
  have hmain : 2 ^ t * (2 ^ t - 1) * t ≤ 4 * leafCount φ := by
    have hmul : 4 * sumRange (2 ^ t) (fun i => leafCountIn (inBlock (2 * t) i) φ) ≤ 4 * leafCount φ :=
      Nat.mul_le_mul_left 4 hsum2
    have hcomm : 2 ^ t * (t * (2 ^ t - 1)) = 2 ^ t * (2 ^ t - 1) * t := by
      rw [Nat.mul_comm t (2 ^ t - 1), Nat.mul_assoc]
    omega
  refine ⟨hmain, ?_⟩
  -- Deduce (2 * t * m)^2 = 4 * t^2 * m^2 ≤ 8 * t^2 * m * (m - 1) ≤ 32 * t * leafCount φ!
  have hm2 : 2 ^ t ≥ 4 := by have := pow2_mono ht; simpa using this
  have hstep1 : (2 * t * 2 ^ t) ^ 2 = 4 * t * (2 ^ t * 2 ^ t * t) := by
    have hsq : ∀ a, a ^ 2 = a * a := fun a => by rw [Nat.pow_succ, Nat.pow_one]
    rw [hsq, show (4 : Nat) = 2 * 2 from rfl]
    ac_rfl
  have hstep2 : 2 ^ t ≤ 2 * (2 ^ t - 1) := by omega
  have hstep3 : 2 ^ t * 2 ^ t * t ≤ 2 * (2 ^ t * (2 ^ t - 1) * t) := by
    have ha : 2 ^ t * 2 ^ t ≤ 2 ^ t * (2 * (2 ^ t - 1)) := Nat.mul_le_mul_left (2 ^ t) hstep2
    have hb : 2 ^ t * 2 ^ t * t ≤ 2 ^ t * (2 * (2 ^ t - 1)) * t := Nat.mul_le_mul_right t ha
    have hc : 2 ^ t * (2 * (2 ^ t - 1)) * t = 2 * (2 ^ t * (2 ^ t - 1) * t) := by ac_rfl
    omega
  have hstep4 : 4 * t * (2 ^ t * 2 ^ t * t) ≤ 4 * t * (2 * (4 * leafCount φ)) :=
    Nat.mul_le_mul_left (4 * t) (Nat.le_trans hstep3 (Nat.mul_le_mul_left 2 hmain))
  have hstep5 : 4 * t * (2 * (4 * leafCount φ)) = 32 * t * leafCount φ := by
    rw [show (32 : Nat) = 4 * 2 * 4 from rfl]; ac_rfl
  rw [hstep1, ← hstep5]; exact hstep4

/-- **Formula Size Strictly Beats EVERY Linear Bound `c * n` (`ed_formula_beats_every_linear_c`):** -/
theorem ed_formula_beats_every_linear_c (c : Nat) :
    ∃ t : Nat, t ≥ 2 ∧
      ∀ (φ : B2Formula),
        (∀ x, evalFormula φ x = elemDistinct (2 ^ t) (2 * t) x) →
        c * (2 * t * 2 ^ t) < leafCount φ := by
  -- Pick t = 8 * c + 4: then 2^t > t = 8*c + 4, so 2^t - 1 > 8*c!
  have h2pow_gt : ∀ k, k < 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ r ih => rw [Nat.pow_succ]; omega
  refine ⟨8 * c + 4, by omega, ?_⟩
  intro φ hcomp
  have hlb := (ed_formula_n2_over_log_n (8 * c + 4) (by omega) φ hcomp).1
  have hpow := h2pow_gt (8 * c + 4)
  -- 4 * (c * (2 * t * m)) = m * (8 * c) * t < m * (m - 1) * t ≤ 4 * leafCount φ!
  have hstrict : 8 * c < 2 ^ (8 * c + 4) - 1 := by omega
  have hlt1 : 2 ^ (8 * c + 4) * (8 * c) < 2 ^ (8 * c + 4) * (2 ^ (8 * c + 4) - 1) :=
    Nat.mul_lt_mul_of_pos_left hstrict (by omega)
  have hlt2 : 2 ^ (8 * c + 4) * (8 * c) * (8 * c + 4) <
              2 ^ (8 * c + 4) * (2 ^ (8 * c + 4) - 1) * (8 * c + 4) :=
    Nat.mul_lt_mul_of_pos_right hlt1 (by omega)
  have heq : 4 * (c * (2 * (8 * c + 4) * 2 ^ (8 * c + 4))) =
             2 ^ (8 * c + 4) * (8 * c) * (8 * c + 4) := by
    have h8 : 8 * c = 4 * 2 * c := by omega
    rw [h8]; ac_rfl
  omega

/-- **UNCONDITIONAL NEČIPORUK `Ω(n^2 / log^2 n)` BRANCHING-PROGRAM LOWER BOUND
    (`ed_bp_n2_over_log2_n`):**
    For EVERY `t ≥ 2` (`m = 2^t`, `n = 2 * t * 2^t` input bits) and EVERY acyclic deterministic
    branching program `bp` computing Element Distinctness `elemDistinct (2^t) (2*t)`:
      1. `2^t * (2^t - 2) ≤ 2 * bp.nodes.length`
      2. **`n ^ 2 ≤ 16 * t ^ 2 * bp.nodes.length`** (`bp.nodes.length = Ω(n^2 / log^2 n)`)! -/
theorem ed_bp_n2_over_log2_n (t : Nat) (ht : t ≥ 2) (bp : BranchingProgram) (hacyc : bp.Acyclic)
    (hcomp : ∀ x, evalBP bp x = elemDistinct (2 ^ t) (2 * t) x) :
    2 ^ t * (2 ^ t - 2) ≤ 2 * bp.nodes.length ∧
    (2 * t * 2 ^ t) ^ 2 ≤ 16 * t ^ 2 * bp.nodes.length := by
  have hblock : ∀ blk, blk < 2 ^ t → 2 ^ t - 2 ≤ 2 * bpCountIn (inBlock (2 * t) blk) bp := by
    intro blk hblk
    let s := bpCountIn (inBlock (2 * t) blk) bp
    by_cases hle : s + 2 ≤ 2 ^ t
    · have hcap : 2 ^ (t * (2 ^ t - 1)) ≤ (s + 2) ^ (2 * s + 1) :=
        bp_neciporuk_capacity (inBlock (2 * t) blk) bp hacyc (2 ^ (t * (2 ^ t - 1)))
          (fun c => edWitness t blk c)
          (fun c1 c2 hc1 hc2 hne => by
            rcases ed_block_subfunctions_ge t blk (by omega) hblk c1 c2 hc1 hc2 hne with ⟨xB, hxB⟩
            exact ⟨xB, by rw [hcomp, hcomp]; exact hxB⟩)
      have hup : (s + 2) ^ (2 * s + 1) ≤ (2 ^ t) ^ (2 * s + 1) := pow_base_mono hle
      rw [← Nat.pow_mul] at hup
      have hexp : t * (2 ^ t - 1) ≤ t * (2 * s + 1) := pow2_le_iff (Nat.le_trans hcap hup)
      have hdiv : 2 ^ t - 1 ≤ 2 * s + 1 := Nat.le_of_mul_le_mul_left hexp (by omega)
      omega
    · omega
  have hsum1 : 2 ^ t * (2 ^ t - 2) ≤ sumRange (2 ^ t) (fun blk => 2 * bpCountIn (inBlock (2 * t) blk) bp) :=
    sumRange_ge_const (2 ^ t) (2 ^ t - 2) _ hblock
  rw [sumRange_mul_left] at hsum1
  have hsum2 := sumRange_bpCountIn_le (2 ^ t) (2 * t) (by omega) bp
  have hmain : 2 ^ t * (2 ^ t - 2) ≤ 2 * bp.nodes.length :=
    Nat.le_trans hsum1 (Nat.mul_le_mul_left 2 hsum2)
  refine ⟨hmain, ?_⟩
  -- Deduce (2 * t * m)^2 = 4 * t^2 * m^2 ≤ 8 * t^2 * m * (m - 2) ≤ 16 * t^2 * bp.nodes.length!
  have hm4 : 2 ^ t ≥ 4 := by have := pow2_mono ht; simpa using this
  have hm_half : 2 ^ t ≤ 2 * (2 ^ t - 2) := by omega
  have hsq : ∀ a, a ^ 2 = a * a := fun a => by rw [Nat.pow_succ, Nat.pow_one]
  have h1 : (2 * t * 2 ^ t) ^ 2 = 4 * t ^ 2 * (2 ^ t * 2 ^ t) := by
    rw [hsq, hsq, show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
  have h2 : 2 ^ t * 2 ^ t ≤ 2 * (2 ^ t * (2 ^ t - 2)) := by
    have ha := Nat.mul_le_mul_left (2 ^ t) hm_half
    have hb : 2 ^ t * (2 * (2 ^ t - 2)) = 2 * (2 ^ t * (2 ^ t - 2)) := by ac_rfl
    omega
  have h3 : 4 * t ^ 2 * (2 ^ t * 2 ^ t) ≤ 4 * t ^ 2 * (2 * (2 * bp.nodes.length)) :=
    Nat.mul_le_mul_left (4 * t ^ 2) (Nat.le_trans h2 (Nat.mul_le_mul_left 2 hmain))
  have h4 : 4 * t ^ 2 * (2 * (2 * bp.nodes.length)) = 16 * t ^ 2 * bp.nodes.length := by
    rw [show (16 : Nat) = 4 * 2 * 2 from rfl]; ac_rfl
  rw [h1, ← h4]; exact h3

/-- **Branching-Program Size Strictly Beats EVERY Linear Bound `c * n` (`ed_bp_beats_every_linear_c`):** -/
theorem ed_bp_beats_every_linear_c (c : Nat) :
    ∃ t : Nat, t ≥ 2 ∧
      ∀ (bp : BranchingProgram), bp.Acyclic →
        (∀ x, evalBP bp x = elemDistinct (2 ^ t) (2 * t) x) →
        c * (2 * t * 2 ^ t) < bp.nodes.length := by
  -- Prove 2^k > k^2 for all k ≥ 5! Then picking t = 4*c + 5 gives 2^t > t^2 > 4*c*t + 2!
  have h2pow_gt_sq : ∀ k, k ≥ 5 → k * k < 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ r ih =>
      by_cases hr4 : r = 4
      · subst hr4; decide
      · have hr5 : r ≥ 5 := by omega
        have hih := ih hr5
        rw [Nat.pow_succ]
        have hlin : 2 * r + 1 ≤ r * r := by
          have : 3 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
          omega
        have hsq : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        omega
  refine ⟨4 * c + 5, by omega, ?_⟩
  intro bp hacyc hcomp
  have hlb := (ed_bp_n2_over_log2_n (4 * c + 5) (by omega) bp hacyc hcomp).1
  have hpow := h2pow_gt_sq (4 * c + 5) (by omega)
  -- Check 4 * c * t + 2 < t * t < 2^t!
  have hquad : 4 * c * (4 * c + 5) + 2 < (4 * c + 5) * (4 * c + 5) := by
    have : (4 * c + 5) * (4 * c + 5) = 4 * c * (4 * c + 5) + 5 * (4 * c + 5) := by
      rw [Nat.add_mul]
    omega
  have hstrict : 4 * c * (4 * c + 5) < 2 ^ (4 * c + 5) - 2 := by omega
  have hlt := Nat.mul_lt_mul_of_pos_left hstrict (show 0 < 2 ^ (4 * c + 5) by omega)
  have heq : 2 * (c * (2 * (4 * c + 5) * 2 ^ (4 * c + 5))) =
             2 ^ (4 * c + 5) * (4 * c * (4 * c + 5)) := by
    have h4 : 4 * c = 2 * 2 * c := by omega
    rw [h4]; ac_rfl
  omega

end NeciporukFormulaAndBpLowerBound
