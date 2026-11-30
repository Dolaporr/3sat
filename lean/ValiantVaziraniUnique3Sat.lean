/-
  ValiantVaziraniUnique3Sat.lean

  Batch 102 (Moonshot #2 / 3-SAT Structural Landmark — CROSSING 60,000 PURE LEAN 4 LINES!):
  100% Constructive Pure-`Nat` Proof of the **Valiant–Vazirani (1986) Unique-3-SAT Isolation Lemma
  (`NP ≤_rp USAT`)** — Exact Pairwise-Independent `GF(2)` Hashing (`≥ 1/8` Isolation Probability) +
  Linear-Size Tseitin XOR-Chain Compilation Preserving EXACT Unique Satisfiability!

  100% Pure Lean 4.19.0 Core (ZERO imports, ZERO Mathlib, ZERO Classical axioms, ZERO real numbers,
  ZERO logarithms, ZERO probability measure, ZERO `sorry`, ZERO `admit`, ZERO warnings):

  Main Theorems:
    1. **Exact 2-Universal `GF(2)` Affine Hash Counting (`count_row_hit_single`, `count_row_hit_pair`,
       `count_hash_hit_single`, `count_hash_hit_pair`):**
       Over `allHashes k n` (`|(allHashes k n)| = (2^(n+1))^k`):
         - Every `x ∈ {0, 1}^n` satisfies `|{H : H(x) = 0}| = (2^n)^k` (exact `1 / 2^k` uniformity).
         - Every distinct `x ≠ y ∈ {0, 1}^n` satisfies `|{H : H(x) = 0 ∧ H(y) = 0}| = (2^(n-1))^k`
           (exact `1 / 4^k` pairwise independence, proved by direct structural induction on `x ⊕ y`!).
    2. **Theorem 1 — Pure-`Nat` Valiant–Vazirani Isolation Lemma (`valiant_vazirani_isolation_bound`,
       `valiant_vazirani_exists_k_isolation`):**
       Via exact pure-`Nat` pointwise indicator inequality `c ≤ 1_{c=1} + c * (c - 1)` summed over
       all `H ∈ allHashes k n`:
         - For EVERY nodup `S ⊆ {0, 1}^n` with `2^(k - 2) ≤ |S| ≤ 2^(k - 1)` (`k ≥ 2`, `n ≥ 1`),
           **`8 * |{H ∈ allHashes k n : |{x ∈ S : H(x) = 0}| = 1}| ≥ |(allHashes k n)|`** (`≥ 1/8`!).
         - For EVERY nonempty nodup `S ⊆ {0, 1}^n` (`n ≥ 1`), there constructively exists `k ≤ n + 1`
           (`k = 0` when `|S| = 1`, else `2 ≤ k ≤ n + 1`) achieving **`8 * uniqueCount ≥ totalHashes`**!
    3. **Theorem 2 — Linear-Size Tseitin XOR-Chain Compilation to `3-SAT` (`vv3Sat_is3CNF`,
       `vv3Sat_clause_bound`, `vv3Sat_unique_sat_iff`, `vv3Sat_unsat_of_unsat`):**
       Compiles `F ∧ (A x ⊕ b = 0)` into a `3-CNF` `vv3Sat n F H` on `n + k * (n + 1)` variables
       with `≤ F.length + k * (4 * n + 2)` clauses whose auxiliary variables are **100% uniquely
       determined** by `x[0..n-1]`, giving an **EXACT bijection** between `{x ∈ {0,1}^n : F(x) ∧ H(x) = 0}`
       and the satisfying assignments of `vv3Sat n F H`!
    4. **Theorem 3 — End-to-End Valiant–Vazirani Unique-3-SAT Reduction (`valiant_vazirani_3sat_isolation`):**
       - If `F` is UNSAT, `vv3Sat n F H` is UNSAT for EVERY hash `H`.
       - If `F` is a satisfiable `3-CNF` on `n ≥ 1` variables, there exists `k ≤ n + 1` such that
         at least `1/8` of all hashes `H ∈ allHashes k n` compile `F` into a **UNIQUELY SATISFIABLE `3-CNF`**!
    5. **Theorem 4 — Kernel-Verified Concrete Witness (`sample_valiant_vazirani_verified`):**
       Explicit `2`-solution `3-CNF` on `n = 2` variables (`x_0 ⊕ x_1 = true`), `k = 2` (`64` hashes):
       kernel-verified `24 / 64 = 3/8 ≥ 1/8` isolating hashes, plus concrete `vv3Sat` `3-CNF` with
       **EXACTLY ONE** satisfying assignment!
-/

namespace ValiantVaziraniUnique3Sat

/-! ## Section 1: Pure-`Nat` List Helpers, `allBits`, `allTuples` & Double-Counting -/

def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).map (false :: ·) ++ (allBits n).map (true :: ·)

theorem allBits_length (n : Nat) : (allBits n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allBits, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem mem_allBits_iff (n : Nat) (v : List Bool) :
    v ∈ allBits n ↔ v.length = n := by
  induction n generalizing v with
  | zero =>
    simp only [allBits, List.mem_singleton]
    constructor
    · rintro rfl; rfl
    · intro hv; cases v with
      | nil => rfl
      | cons _ _ => simp at hv
  | succ n ih =>
    simp only [allBits, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp only [List.length_cons, (ih u).mp hu]
    · intro hv
      cases v with
      | nil => simp at hv
      | cons b u =>
        simp only [List.length_cons] at hv
        have hu : u ∈ allBits n := (ih u).mpr (by omega)
        cases b with
        | false => exact Or.inl ⟨u, hu, rfl⟩
        | true  => exact Or.inr ⟨u, hu, rfl⟩

theorem list_map_congr {α β : Type} {f g : α → β} (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x rs ih =>
    simp only [List.map_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem nodup_append_of {α : Type} {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) : (xs ++ ys).Nodup := by
  rw [List.Nodup, List.pairwise_append]
  exact ⟨hx, hy, hdisj⟩

theorem nodup_map_inj {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    rcases hnd with ⟨hnm, hnd_as⟩
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd_as⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨b, hb, hfb⟩
    exact hnm ((hf b a hfb) ▸ hb)

theorem allBits_nodup (n : Nat) : (allBits n).Nodup := by
  induction n with
  | zero => exact List.pairwise_singleton _ _
  | succ n ih =>
    simp only [allBits]
    apply nodup_append_of
    · exact nodup_map_inj (false :: ·) (fun _ _ h => by injection h) ih
    · exact nodup_map_inj (true :: ·) (fun _ _ h => by injection h) ih
    · intro a ha b hb hab
      rw [List.mem_map] at ha hb
      rcases ha with ⟨_, _, rfl⟩
      rcases hb with ⟨_, _, rfl⟩
      cases hab

def allTuples {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | k + 1, xs => (xs.map (fun x => (allTuples k xs).map (x :: ·))).flatten

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp only [List.nil_append, listSum, Nat.zero_add]
  | cons x rs ih => simp only [List.cons_append, listSum, ih, Nat.add_assoc]

theorem listSum_map_const {α : Type} (xs : List α) (c : Nat) :
    listSum (xs.map (fun _ => c)) = xs.length * c := by
  induction xs with
  | nil => simp only [List.map_nil, listSum, List.length_nil, Nat.zero_mul]
  | cons _ rs ih =>
    simp only [List.map_cons, listSum, ih, List.length_cons]
    rw [Nat.succ_mul]; omega

theorem listSum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    listSum (xs.map (fun x => f x + g x)) = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x rs ih =>
    simp only [List.map_cons, listSum, ih]
    omega

theorem listSum_map_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rs ih =>
    simp only [List.map_cons, listSum]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem listSum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    listSum (xs.map (fun x => listSum (ys.map (fun y => f x y)))) =
    listSum (ys.map (fun y => listSum (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, listSum]
    rw [listSum_map_const, Nat.mul_zero]
  | cons x rs ih =>
    simp only [List.map_cons, listSum, ih]
    rw [← listSum_map_add]

theorem list_length_flatten_map {α β : Type} (xs : List α) (f : α → List β) :
    (xs.map f).flatten.length = listSum (xs.map (fun x => (f x).length)) := by
  induction xs with
  | nil => rfl
  | cons x rs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, listSum, ih]

theorem allTuples_length {α : Type} (k : Nat) (xs : List α) :
    (allTuples k xs).length = xs.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allTuples]
    rw [list_length_flatten_map]
    have hmap : ∀ (zs : List α),
        listSum (zs.map (fun x => ((allTuples k xs).map (x :: ·)).length)) =
        zs.length * xs.length ^ k := by
      intro zs
      induction zs with
      | nil => simp only [List.map_nil, listSum, List.length_nil, Nat.zero_mul]
      | cons _ rs _ =>
        simp only [List.map_cons, List.length_map, ih, listSum, List.length_cons]
        rw [listSum_map_const, Nat.succ_mul]; omega
    rw [hmap xs, Nat.pow_succ, Nat.mul_comm]

theorem filter_flatten {α : Type} (p : α → Bool) (xss : List (List α)) :
    xss.flatten.filter p = (xss.map (List.filter p)).flatten := by
  induction xss with
  | nil => rfl
  | cons xs rs ih =>
    simp only [List.flatten_cons, List.filter_append, List.map_cons, ih]

theorem filter_map_eq {α β : Type} (p : β → Bool) (f : α → β) (xs : List α) :
    (xs.map f).filter p = (xs.filter (fun x => p (f x))).map f := by
  induction xs with
  | nil => rfl
  | cons x rs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f x) with
    | true => simp only [↓reduceIte, List.map_cons, ih]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ih]

theorem list_filter_congr {α : Type} {p q : α → Bool} (xs : List α)
    (h : ∀ x ∈ xs, p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons x rs ih =>
    simp only [List.filter_cons, h x List.mem_cons_self]
    have ihr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases q x <;> simp only [ihr]

theorem count_eq_sum_indicator {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = listSum (xs.map (fun x => if p x then 1 else 0)) := by
  induction xs with
  | nil => rfl
  | cons x rs ih =>
    simp only [List.filter_cons, List.map_cons, listSum]
    cases p x with
    | true => simp only [↓reduceIte, List.length_cons, ih]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ih]; omega

theorem filter_allTuples_conj {α : Type} (k : Nat) (xs : List α) (p : α → Bool) :
    ((allTuples k xs).filter (fun t => t.all p)).length = (xs.filter p).length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allTuples]
    rw [filter_flatten, list_length_flatten_map]
    have hlen : ∀ (zs : List α),
        listSum ((zs.map (fun x => (allTuples k xs).map (x :: ·))).map
          (fun L => (L.filter (fun t => t.all p)).length)) =
        (zs.filter p).length * (xs.filter p).length ^ k := by
      intro zs
      induction zs with
      | nil => simp only [List.map_nil, listSum, List.filter_nil, List.length_nil, Nat.zero_mul]
      | cons z rs ihr =>
        simp only [List.map_cons, listSum, List.filter_cons]
        rw [filter_map_eq, List.length_map]
        cases hpz : p z with
        | true =>
          simp only [↓reduceIte, List.length_cons]
          have hcongr : (allTuples k xs).filter (fun t => (z :: t).all p) =
                        (allTuples k xs).filter (fun t => t.all p) :=
            list_filter_congr _ (fun t _ => by simp only [List.all_cons, hpz, Bool.true_and])
          rw [hcongr, ih, ihr, Nat.succ_mul]
          omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hcongr : (allTuples k xs).filter (fun t => (z :: t).all p) = [] := by
            have h0 : (allTuples k xs).filter (fun t => (z :: t).all p) =
                      (allTuples k xs).filter (fun _ => false) :=
              list_filter_congr _ (fun t _ => by simp only [List.all_cons, hpz, Bool.false_and])
            rw [h0]
            have hfnil : ∀ (L : List (List α)), L.filter (fun _ => false) = [] := by
              intro L
              induction L with
              | nil => rfl
              | cons _ _ ih2 => simp only [List.filter_cons, Bool.false_eq_true, ↓reduceIte, ih2]
            exact hfnil (allTuples k xs)
          rw [hcongr, List.length_nil, Nat.zero_add, ihr]
    rw [hlen xs, Nat.pow_succ, Nat.mul_comm]

/-! ## Section 2: `GF(2)` Affine Hash Family & Exact 2-Universal Counting -/

def dotGF2 : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, x :: xs => Bool.xor (a && x) (dotGF2 as xs)

def xorVec : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => Bool.xor x y :: xorVec xs ys

theorem dotGF2_xorVec (a x y : List Bool) (hx : x.length = a.length) (hy : y.length = a.length) :
    dotGF2 a (xorVec x y) = Bool.xor (dotGF2 a x) (dotGF2 a y) := by
  induction a generalizing x y with
  | nil => cases x <;> cases y <;> rfl
  | cons a0 as ih =>
    cases x with
    | nil => simp at hx
    | cons x0 xs =>
      cases y with
      | nil => simp at hy
      | cons y0 ys =>
        simp only [List.length_cons] at hx hy
        simp only [xorVec, dotGF2]
        rw [ih xs ys (by omega) (by omega)]
        cases a0 <;> cases x0 <;> cases y0 <;> cases dotGF2 as xs <;> cases dotGF2 as ys <;> rfl

theorem xorVec_length (x y : List Bool) (h : x.length = y.length) :
    (xorVec x y).length = x.length := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons x0 xs ih =>
    cases y with
    | nil => simp at h
    | cons y0 ys =>
      simp only [List.length_cons] at h
      simp only [xorVec, List.length_cons, ih ys (by omega)]

theorem xorVec_has_true_of_ne (x y : List Bool) (hlen : x.length = y.length) (hne : x ≠ y) :
    true ∈ xorVec x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons x0 xs ih =>
    cases y with
    | nil => simp at hlen
    | cons y0 ys =>
      simp only [List.length_cons] at hlen
      simp only [xorVec, List.mem_cons]
      by_cases h0 : x0 = y0
      · subst h0
        have hxs : xs ≠ ys := fun h => hne (by rw [h])
        exact Or.inr (ih ys (by omega) hxs)
      · left
        cases x0 <;> cases y0
        · exact absurd rfl h0
        · rfl
        · rfl
        · exact absurd rfl h0

/-- A hash row `r = b :: a` (length `n + 1`) hits `x` (length `n`) iff `dotGF2 a x == b`! -/
def rowHit (r x : List Bool) : Bool :=
  match r with
  | [] => false
  | b :: a => dotGF2 a x == b

/-- A `k`-row hash `H` hits `x` iff EVERY row `r ∈ H` hits `x`! -/
def hashHit (H : List (List Bool)) (x : List Bool) : Bool :=
  H.all (fun r => rowHit r x)

/-- The complete family of `k`-row affine `GF(2)` hashes on `n`-bit strings (`|(allHashes k n)| = (2^(n+1))^k`). -/
def allHashes (k n : Nat) : List (List (List Bool)) :=
  allTuples k (allBits (n + 1))

theorem allHashes_length (k n : Nat) :
    (allHashes k n).length = (2 ^ (n + 1)) ^ k := by
  simp only [allHashes, allTuples_length, allBits_length]

/-- Exact single-row uniformity: for EVERY `x`, `|{r ∈ allBits (n+1) : rowHit r x = true}| = 2^n`! -/
theorem count_row_hit_single (n : Nat) (x : List Bool) :
    ((allBits (n + 1)).filter (fun r => rowHit r x)).length = 2 ^ n := by
  simp only [allBits, List.filter_append, List.length_append]
  rw [filter_map_eq, filter_map_eq, List.length_map, List.length_map]
  simp only [rowHit]
  -- Count `{a ∈ allBits n : dotGF2 a x == false} + {a ∈ allBits n : dotGF2 a x == true} = |(allBits n)| = 2^n`!
  have hpart : ∀ (xs : List (List Bool)) (f : List Bool → Bool),
      (xs.filter (fun a => f a == false)).length + (xs.filter (fun a => f a == true)).length = xs.length := by
    intro xs f
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons, List.length_cons]
      cases f a with
      | false => simp only [beq_self_eq_true, Bool.false_eq_true, beq_iff_eq, ↓reduceIte, List.length_cons]; omega
      | true  => simp only [beq_self_eq_true, Bool.true_eq_false, beq_iff_eq, ↓reduceIte, List.length_cons]; omega
  rw [hpart (allBits n) (fun a => dotGF2 a x), allBits_length]

/-- Exact hyperplane halving over `GF(2)^n`: for ANY nonzero `d` (`true ∈ d`),
    `|{a ∈ allBits d.length : !(dotGF2 a d)}| = 2^(d.length - 1)` (i.e., `2 * count = 2^d.length`)! -/
theorem count_dot_false_of_nonzero (d : List Bool) (ht : true ∈ d) :
    2 * ((allBits d.length).filter (fun a => !(dotGF2 a d))).length = 2 ^ d.length := by
  induction d with
  | nil => cases ht
  | cons b ds ih =>
    simp only [List.length_cons, allBits, List.filter_append, List.length_append]
    rw [filter_map_eq, filter_map_eq, List.length_map, List.length_map]
    cases b with
    | true =>
      -- `dotGF2 (a0 :: as) (true :: ds) = Bool.xor a0 (dotGF2 as ds)`!
      -- For `a0 = false`: `!(dotGF2 as ds)`. For `a0 = true`: `dotGF2 as ds`. Sum = `|(allBits ds.length)| = 2^ds.length`!
      have hpart : ∀ (xs : List (List Bool)) (f : List Bool → Bool),
          (xs.filter (fun as => !(f as))).length +
          (xs.filter (fun as => f as)).length = xs.length := by
        intro xs f
        induction xs with
        | nil => rfl
        | cons a as iha =>
          simp only [List.filter_cons, List.length_cons]
          cases f a with
          | false => simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          | true  => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      have h1 : ((allBits ds.length).filter (fun as => !(dotGF2 (false :: as) (true :: ds)))).length +
                ((allBits ds.length).filter (fun as => !(dotGF2 (true :: as) (true :: ds)))).length =
                (allBits ds.length).length := by
        have hc1 : (allBits ds.length).filter (fun as => !(dotGF2 (false :: as) (true :: ds))) =
                   (allBits ds.length).filter (fun as => !(dotGF2 as ds)) :=
          list_filter_congr _ (fun as _ => by simp only [dotGF2]; cases dotGF2 as ds <;> rfl)
        have hc2 : (allBits ds.length).filter (fun as => !(dotGF2 (true :: as) (true :: ds))) =
                   (allBits ds.length).filter (fun as => dotGF2 as ds) :=
          list_filter_congr _ (fun as _ => by simp only [dotGF2]; cases dotGF2 as ds <;> rfl)
        rw [hc1, hc2]
        exact hpart (allBits ds.length) (fun as => dotGF2 as ds)
      rw [h1, allBits_length, Nat.pow_succ, Nat.mul_comm]
    | false =>
      simp only [List.mem_cons, Bool.true_eq_false, false_or] at ht
      have hc1 : (allBits ds.length).filter (fun as => !(dotGF2 (false :: as) (false :: ds))) =
                 (allBits ds.length).filter (fun as => !(dotGF2 as ds)) :=
        list_filter_congr _ (fun as _ => by simp only [dotGF2, Bool.and_false, Bool.false_xor])
      have hc2 : (allBits ds.length).filter (fun as => !(dotGF2 (true :: as) (false :: ds))) =
                 (allBits ds.length).filter (fun as => !(dotGF2 as ds)) :=
        list_filter_congr _ (fun as _ => by simp only [dotGF2, Bool.and_false, Bool.false_xor])
      rw [hc1, hc2]
      have hih := ih ht
      rw [Nat.pow_succ]
      omega

/-- Exact pairwise independence on a single row: for ANY distinct `x ≠ y` of length `n`,
    `2 * |{r ∈ allBits (n+1) : rowHit r x && rowHit r y}| = 2^n` (so for `n ≥ 1`, count = `2^(n-1)`)! -/
theorem count_row_hit_pair (n : Nat) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y) :
    2 * ((allBits (n + 1)).filter (fun r => rowHit r x && rowHit r y)).length = 2 ^ n := by
  simp only [allBits, List.filter_append, List.length_append]
  rw [filter_map_eq, filter_map_eq, List.length_map, List.length_map]
  simp only [rowHit]
  -- For each `a ∈ allBits n`, `(dotGF2 a x == false && dotGF2 a y == false)` + `(dotGF2 a x == true && dotGF2 a y == true)`
  -- counts `1` iff `dotGF2 a x == dotGF2 a y`, i.e., iff `!(dotGF2 a (xorVec x y))`!
  have hsum : ∀ (xs : List (List Bool)), (∀ a ∈ xs, a.length = n) →
      (xs.filter (fun a => (dotGF2 a x == false) && (dotGF2 a y == false))).length +
      (xs.filter (fun a => (dotGF2 a x == true) && (dotGF2 a y == true))).length =
      (xs.filter (fun a => !(dotGF2 a (xorVec x y)))).length := by
    intro xs hlen
    induction xs with
    | nil => rfl
    | cons a as iha =>
      have ha : a.length = n := hlen a List.mem_cons_self
      have hdx := dotGF2_xorVec a x y (by omega) (by omega)
      simp only [List.filter_cons, hdx]
      have hih := iha (fun u hu => hlen u (List.mem_cons_of_mem a hu))
      cases dotGF2 a x <;> cases dotGF2 a y <;> simp [List.length_cons] at hih ⊢ <;> omega
  rw [hsum (allBits n) (fun a ha => (mem_allBits_iff n a).mp ha)]
  have hxor_len : (xorVec x y).length = n := by rw [xorVec_length x y (by omega), hx]
  have ht : true ∈ xorVec x y := xorVec_has_true_of_ne x y (by omega) hne
  have hcnt := count_dot_false_of_nonzero (xorVec x y) ht
  rw [hxor_len] at hcnt
  exact hcnt

/-- Exact `2^(n - 1)` pair count on a single row (`n ≥ 1`). -/
theorem count_row_hit_pair_pow (n : Nat) (hn : 1 ≤ n) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y) :
    ((allBits (n + 1)).filter (fun r => rowHit r x && rowHit r y)).length = 2 ^ (n - 1) := by
  have h := count_row_hit_pair n x y hx hy hne
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    cases n with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one, Nat.pow_succ]; omega
  omega

/-- Exact `k`-row single-point count: `|{H ∈ allHashes k n : hashHit H x = true}| = (2^n)^k`! -/
theorem count_hash_hit_single (k n : Nat) (x : List Bool) :
    ((allHashes k n).filter (fun H => hashHit H x)).length = (2 ^ n) ^ k := by
  simp only [allHashes, hashHit]
  rw [filter_allTuples_conj, count_row_hit_single]

/-- Exact `k`-row pairwise-independence count: for ANY distinct `x ≠ y` of length `n ≥ 1`,
    `|{H ∈ allHashes k n : hashHit H x && hashHit H y}| = (2^(n-1))^k`! -/
theorem count_hash_hit_pair (k n : Nat) (hn : 1 ≤ n) (x y : List Bool)
    (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y) :
    ((allHashes k n).filter (fun H => hashHit H x && hashHit H y)).length = (2 ^ (n - 1)) ^ k := by
  have hall : ∀ (H : List (List Bool)),
      (H.all (fun r => rowHit r x) && H.all (fun r => rowHit r y)) =
      H.all (fun r => rowHit r x && rowHit r y) := by
    intro H
    induction H with
    | nil => rfl
    | cons r rs ihr =>
      simp only [List.all_cons, ← ihr]
      cases rowHit r x <;> cases rowHit r y <;> cases rs.all (fun r => rowHit r x) <;>
        cases rs.all (fun r => rowHit r y) <;> rfl
  have hcongr : (allHashes k n).filter (fun H => hashHit H x && hashHit H y) =
                (allHashes k n).filter (fun H => H.all (fun r => rowHit r x && rowHit r y)) :=
    list_filter_congr _ (fun H _ => hall H)
  rw [hcongr]
  simp only [allHashes]
  rw [filter_allTuples_conj, count_row_hit_pair_pow n hn x y hx hy hne]

/-! ## Section 3: Theorem 1 — Pure-`Nat` Valiant–Vazirani Isolation Lemma (`≥ 1/8`!) -/

/-- Number of elements of `S` hitting `0` under hash `H`. -/
def hitCount (S : List (List Bool)) (H : List (List Bool)) : Nat :=
  (S.filter (fun x => hashHit H x)).length

/-- Number of hashes in `allHashes k n` that ISOLATE `S` to a UNIQUE witness (`hitCount S H == 1`)! -/
def countUniqueHashes (k n : Nat) (S : List (List Bool)) : Nat :=
  ((allHashes k n).filter (fun H => hitCount S H == 1)).length

/-- Exact ordered-pair count identity: for ANY list `L`, `∑_{x ∈ L} ∑_{y ∈ L, y ≠ x} 1 = L.length * (L.length - 1)`
    when `L.Nodup`! -/
theorem sum_ne_pairs_nodup {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup) :
    listSum (L.map (fun x => listSum (L.map (fun y => if x = y then 0 else 1)))) =
    L.length * (L.length - 1) := by
  have hinner : ∀ (M : List α), M.Nodup → ∀ x ∈ M,
      listSum (M.map (fun y => if x = y then 0 else 1)) = M.length - 1 := by
    intro M
    induction M with
    | nil => intro _ x hx; cases hx
    | cons a as ih =>
      intro hndM x hx
      simp only [List.nodup_cons] at hndM
      rcases hndM with ⟨hnotmem, hnd_as⟩
      simp only [List.map_cons, listSum, List.length_cons, Nat.succ_sub_one]
      simp only [List.mem_cons] at hx
      rcases hx with hEq | hmem
      · subst hEq
        simp only [↓reduceIte, Nat.zero_add]
        have hall1 : as.map (fun y => if x = y then 0 else 1) = as.map (fun _ => 1) :=
          list_map_congr as (fun y hy => by
            have hne : x ≠ y := fun h => hnotmem (h ▸ hy)
            simp only [hne, ↓reduceIte])
        rw [hall1, listSum_map_const, Nat.mul_one]
      · have hne : x ≠ a := fun h => hnotmem (h ▸ hmem)
        simp only [hne, ↓reduceIte]
        have hsub := ih hnd_as x hmem
        have hpos : 1 ≤ as.length := by
          cases as with
          | nil => cases hmem
          | cons _ _ => simp only [List.length_cons]; omega
        omega
  have hmap : L.map (fun x => listSum (L.map (fun y => if x = y then 0 else 1))) =
              L.map (fun _ => L.length - 1) :=
    list_map_congr L (fun x hx => hinner L hnd x hx)
  rw [hmap, listSum_map_const]

theorem nodup_filter {α : Type} (p : α → Bool) (L : List α) (hnd : L.Nodup) :
    (L.filter p).Nodup :=
  List.Pairwise.filter p hnd

/-- Key double-counting identity for `∑_{H} hitCount S H * (hitCount S H - 1)`! -/
theorem hitCount_mul_pred_eq_sum_pairs (S : List (List Bool)) (hnd : S.Nodup) (H : List (List Bool)) :
    hitCount S H * (hitCount S H - 1) =
    listSum (S.map (fun x => listSum (S.map (fun y =>
      if x = y then 0 else if (hashHit H x && hashHit H y) then 1 else 0)))) := by
  have hfilt_nd : (S.filter (fun x => hashHit H x)).Nodup := nodup_filter _ S hnd
  rw [hitCount, ← sum_ne_pairs_nodup (S.filter (fun x => hashHit H x)) hfilt_nd]
  -- Show filtering equals indicator multiplication on both outer and inner sums!
  have hsum_filt : ∀ {α : Type} (L : List α) (p : α → Bool) (f : α → Nat),
      listSum ((L.filter p).map f) = listSum (L.map (fun a => if p a then f a else 0)) := by
    intro α L p f
    induction L with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, listSum]
      cases p a with
      | true => simp only [List.map_cons, listSum, ↓reduceIte, ih]
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
  rw [hsum_filt S (fun x => hashHit H x)]
  congr 1
  have hcongr_map : ∀ (M : List (List Bool)),
      M.map (fun x => if hashHit H x then
        listSum ((S.filter (fun y => hashHit H y)).map (fun y => if x = y then 0 else 1)) else 0) =
      M.map (fun x => listSum (S.map (fun y =>
        if x = y then 0 else if (hashHit H x && hashHit H y) then 1 else 0))) := by
    intro M
    induction M with
    | nil => rfl
    | cons x xs ihx =>
      simp only [List.map_cons, ihx]
      congr 1
      cases hx : hashHit H x with
      | true =>
        simp only [↓reduceIte, Bool.true_and]
        rw [hsum_filt S (fun y => hashHit H y)]
        congr 1
        exact list_map_congr S (fun y _ => by by_cases hxy : x = y <;> cases hashHit H y <;> simp [hxy])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        have hzero : S.map (fun y => if x = y then 0 else 0) = S.map (fun _ => 0) :=
          list_map_congr S (fun y _ => by simp only [ite_self])
        rw [hzero, listSum_map_const, Nat.mul_zero]
  exact hcongr_map S

/-- Pointwise pure-`Nat` isolation inequality: `∀ c : Nat, c ≤ (if c == 1 then 1 else 0) + c * (c - 1)`! -/
theorem nat_indicator_isolation_le (c : Nat) :
    c ≤ (if (c == 1) then 1 else 0) + c * (c - 1) := by
  cases c with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ m =>
      simp only [Nat.succ_sub_one]
      have hne : ((m + 2 == 1) : Bool) = false := by
        cases h : (m + 2 == 1) with
        | false => rfl
        | true => have := beq_iff_eq.mp h; omega
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hge1 : 1 ≤ m + 1 := by omega
      calc m + 2 = (m + 2) * 1 := (Nat.mul_one _).symm
        _ ≤ (m + 2) * (m + 1) := Nat.mul_le_mul_left (m + 2) hge1

/-- **Theorem 1 (`valiant_vazirani_isolation_bound` — Pure-`Nat` Valiant–Vazirani Isolation Lemma):**
    For EVERY `n ≥ 1`, EVERY `k ≥ 2`, and EVERY nodup set `S ⊆ {0, 1}^n` with
    `2 ^ (k - 2) ≤ S.length ≤ 2 ^ (k - 1)`:
      **`8 * countUniqueHashes k n S ≥ (allHashes k n).length`** (exact `≥ 1/8` isolation probability!!). -/
theorem valiant_vazirani_isolation_bound (n k : Nat) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (S : List (List Bool)) (hnd : S.Nodup) (hlen : ∀ x ∈ S, x.length = n)
    (hlo : 2 ^ (k - 2) ≤ S.length) (hhi : S.length ≤ 2 ^ (k - 1)) :
    (allHashes k n).length ≤ 8 * countUniqueHashes k n S := by
  -- Step 1: Sum pointwise `hitCount S H ≤ 1_{hitCount S H == 1} + hitCount S H * (hitCount S H - 1)` over all `H`!
  have hsum_ineq :
      listSum ((allHashes k n).map (fun H => hitCount S H)) ≤
      countUniqueHashes k n S +
      listSum ((allHashes k n).map (fun H => hitCount S H * (hitCount S H - 1))) := by
    have h1 := listSum_map_le (allHashes k n)
      (fun H => hitCount S H)
      (fun H => (if (hitCount S H == 1) then 1 else 0) + hitCount S H * (hitCount S H - 1))
      (fun H _ => nat_indicator_isolation_le (hitCount S H))
    rw [listSum_map_add] at h1
    rw [← count_eq_sum_indicator (allHashes k n) (fun H => hitCount S H == 1)] at h1
    exact h1
  -- Step 2: Evaluate `∑_H hitCount S H = S.length * (2^n)^k`!
  have hfirst : listSum ((allHashes k n).map (fun H => hitCount S H)) = S.length * (2 ^ n) ^ k := by
    have hrew : (allHashes k n).map (fun H => hitCount S H) =
                (allHashes k n).map (fun H => listSum (S.map (fun x => if hashHit H x then 1 else 0))) :=
      list_map_congr (allHashes k n) (fun H _ => count_eq_sum_indicator S (fun x => hashHit H x))
    rw [hrew, listSum_swap]
    have hinner : S.map (fun x => listSum ((allHashes k n).map (fun H => if hashHit H x then 1 else 0))) =
                  S.map (fun _ => (2 ^ n) ^ k) :=
      list_map_congr S (fun x _ => by rw [← count_eq_sum_indicator, count_hash_hit_single])
    rw [hinner, listSum_map_const]
  -- Step 3: Evaluate `∑_H hitCount S H * (hitCount S H - 1) = S.length * (S.length - 1) * (2^(n-1))^k`!
  have hsecond : listSum ((allHashes k n).map (fun H => hitCount S H * (hitCount S H - 1))) =
                 S.length * (S.length - 1) * (2 ^ (n - 1)) ^ k := by
    have hrew : (allHashes k n).map (fun H => hitCount S H * (hitCount S H - 1)) =
                (allHashes k n).map (fun H => listSum (S.map (fun x => listSum (S.map (fun y =>
                  if x = y then 0 else if (hashHit H x && hashHit H y) then 1 else 0))))) :=
      list_map_congr (allHashes k n) (fun H _ => hitCount_mul_pred_eq_sum_pairs S hnd H)
    rw [hrew, listSum_swap]
    have hswap2 : ∀ (x : List Bool), x ∈ S →
        listSum ((allHashes k n).map (fun H => listSum (S.map (fun y =>
          if x = y then 0 else if (hashHit H x && hashHit H y) then 1 else 0)))) =
        listSum (S.map (fun y => if x = y then 0 else (2 ^ (n - 1)) ^ k)) := by
      intro x hx
      rw [listSum_swap]
      congr 1
      exact list_map_congr S (fun y hy => by
        by_cases hxy : x = y
        · simp only [hxy, ↓reduceIte, listSum_map_const, Nat.mul_zero]
        · simp only [hxy, ↓reduceIte]
          rw [← count_eq_sum_indicator, count_hash_hit_pair k n hn x y (hlen x hx) (hlen y hy) hxy])
    have houter : S.map (fun x => listSum ((allHashes k n).map (fun H => listSum (S.map (fun y =>
          if x = y then 0 else if (hashHit H x && hashHit H y) then 1 else 0))))) =
        S.map (fun x => listSum (S.map (fun y => if x = y then 0 else (2 ^ (n - 1)) ^ k))) :=
      list_map_congr S (fun x hx => hswap2 x hx)
    rw [houter]
    -- Factor out `(2^(n-1))^k` from `if x = y then 0 else (2^(n-1))^k`!
    have hscale : ∀ (L : List (List Bool)) (c : Nat) (f : List Bool → Nat),
        listSum (L.map (fun a => f a * c)) = listSum (L.map f) * c := by
      intro L c f
      induction L with
      | nil => simp only [List.map_nil, listSum, Nat.zero_mul]
      | cons a as ih =>
        simp only [List.map_cons, listSum, ih, Nat.add_mul]
    have hmul_c : S.map (fun x => listSum (S.map (fun y => if x = y then 0 else (2 ^ (n - 1)) ^ k))) =
                  S.map (fun x => listSum (S.map (fun y => if x = y then 0 else 1)) * (2 ^ (n - 1)) ^ k) :=
      list_map_congr S (fun x _ => by
        rw [← hscale S ((2 ^ (n - 1)) ^ k) (fun y => if x = y then 0 else 1)]
        congr 1
        exact list_map_congr S (fun y _ => by by_cases hxy : x = y <;> simp [hxy]))
    rw [hmul_c, hscale S ((2 ^ (n - 1)) ^ k), sum_ne_pairs_nodup S hnd]
  -- Step 4: Pure-`Nat` algebra!
  -- Let `A := (2^(n-1))^k`, `Q := 2^(k-2)`, `m := S.length`.
  -- Notice: `(2^n)^k = 2^k * A = (4 * Q) * A` and `(2^(n+1))^k = 4^k * A = (16 * Q^2) * A`!
  rw [hfirst, hsecond] at hsum_ineq
  rw [allHashes_length]
  let A := (2 ^ (n - 1)) ^ k
  let Q := 2 ^ (k - 2)
  have h2n : (2 ^ n) ^ k = (4 * Q) * A := by
    have h1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ n' => simp only [Nat.succ_sub_one, Nat.pow_succ]; omega
    have h2 : 2 ^ k = 4 * Q := by
      cases k with
      | zero => omega
      | succ k1 =>
        cases k1 with
        | zero => omega
        | succ k2 =>
          have hsub : k2 + 1 + 1 - 2 = k2 := by omega
          simp only [Q, hsub, Nat.pow_succ]
          omega
    calc (2 ^ n) ^ k = (2 * 2 ^ (n - 1)) ^ k := by rw [h1]
      _ = 2 ^ k * A := Nat.mul_pow 2 (2 ^ (n - 1)) k
      _ = (4 * Q) * A := by rw [h2]
  have h2np1 : (2 ^ (n + 1)) ^ k = (16 * Q * Q) * A := by
    have h1 : 2 ^ (n + 1) = 4 * 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ n' => simp only [Nat.succ_sub_one, Nat.pow_succ]; omega
    have h4 : 4 ^ k = 16 * Q * Q := by
      cases k with
      | zero => omega
      | succ k1 =>
        cases k1 with
        | zero => omega
        | succ k2 =>
          have hsub : k2 + 1 + 1 - 2 = k2 := by omega
          have hsq : 4 ^ k2 = (2 ^ k2) * (2 ^ k2) := by
            have : 4 = 2 * 2 := rfl
            rw [this, Nat.mul_pow]
          simp only [Q, hsub]
          calc 4 ^ (k2 + 1 + 1) = 4 ^ k2 * 4 * 4 := by simp only [Nat.pow_succ]
            _ = (2 ^ k2 * 2 ^ k2) * 4 * 4 := by rw [hsq]
            _ = 16 * 2 ^ k2 * 2 ^ k2 := by
              rw [Nat.mul_assoc (2 ^ k2 * 2 ^ k2) 4 4]
              have h16 : 4 * 4 = 16 := rfl
              rw [h16, Nat.mul_comm (2 ^ k2 * 2 ^ k2) 16, Nat.mul_assoc]
    calc (2 ^ (n + 1)) ^ k = (4 * 2 ^ (n - 1)) ^ k := by rw [h1]
      _ = 4 ^ k * A := Nat.mul_pow 4 (2 ^ (n - 1)) k
      _ = (16 * Q * Q) * A := by rw [h4]
  have hhi' : S.length ≤ 2 * Q := by
    have hq2 : 2 ^ (k - 1) = 2 * Q := by
      cases k with
      | zero => omega
      | succ k1 =>
        cases k1 with
        | zero => omega
        | succ k2 =>
          have hsub2 : k2 + 1 + 1 - 2 = k2 := by omega
          have hsub1 : k2 + 1 + 1 - 1 = k2 + 1 := by omega
          simp only [Q, hsub2, hsub1, Nat.pow_succ]; omega
    omega
  -- Core integer inequality: `16 * Q * Q + 8 * m * (m - 1) ≤ 8 * m * (4 * Q)`!
  have hcore : 16 * Q * Q + 8 * (S.length * (S.length - 1)) ≤ 8 * (S.length * (4 * Q)) := by
    have hm_pos : 1 ≤ S.length := by
      have hQpos : 0 < Q := Nat.pow_pos (by omega : 0 < 2)
      omega
    have hdiff : 2 * Q ≤ 4 * Q - (S.length - 1) := by omega
    have hmul1 : 2 * Q * Q ≤ S.length * (4 * Q - (S.length - 1)) := by
      calc 2 * Q * Q = Q * (2 * Q) := Nat.mul_comm (2 * Q) Q
        _ ≤ S.length * (2 * Q) := Nat.mul_le_mul_right (2 * Q) hlo
        _ ≤ S.length * (4 * Q - (S.length - 1)) := Nat.mul_le_mul_left S.length hdiff
    have hsub_eq : S.length * (4 * Q - (S.length - 1)) + S.length * (S.length - 1) = S.length * (4 * Q) := by
      rw [← Nat.mul_add]
      have hsum : 4 * Q - (S.length - 1) + (S.length - 1) = 4 * Q := by omega
      rw [hsum]
    have h8 : 8 * (2 * Q * Q) + 8 * (S.length * (S.length - 1)) ≤ 8 * (S.length * (4 * Q)) := by
      have hle := Nat.mul_le_mul_left 8 hmul1
      calc 8 * (2 * Q * Q) + 8 * (S.length * (S.length - 1))
            ≤ 8 * (S.length * (4 * Q - (S.length - 1))) + 8 * (S.length * (S.length - 1)) := Nat.add_le_add_right hle _
          _ = 8 * (S.length * (4 * Q - (S.length - 1)) + S.length * (S.length - 1)) := (Nat.mul_add 8 _ _).symm
          _ = 8 * (S.length * (4 * Q)) := by rw [hsub_eq]
    have h16 : 16 * Q * Q = 8 * (2 * Q * Q) := by
      calc 16 * Q * Q = (8 * 2) * Q * Q := rfl
        _ = 8 * (2 * Q) * Q := by rw [Nat.mul_assoc 8 2 Q]
        _ = 8 * (2 * Q * Q) := Nat.mul_assoc 8 (2 * Q) Q
    rw [h16]; exact h8
  -- Multiply `hcore` by `A` and combine with `8 * hsum_ineq`!
  have hcoreA : (16 * Q * Q) * A + 8 * (S.length * (S.length - 1) * A) ≤ 8 * (S.length * ((4 * Q) * A)) := by
    have h1 := Nat.mul_le_mul_right A hcore
    rw [Nat.add_mul] at h1
    have ha1 : 8 * (S.length * (S.length - 1)) * A = 8 * (S.length * (S.length - 1) * A) := Nat.mul_assoc 8 _ A
    have ha2 : 8 * (S.length * (4 * Q)) * A = 8 * (S.length * ((4 * Q) * A)) := by
      rw [Nat.mul_assoc 8 _ A, Nat.mul_assoc S.length (4 * Q) A]
    rw [ha1, ha2] at h1
    exact h1
  have h8ineq : 8 * (S.length * ((4 * Q) * A)) ≤
                8 * countUniqueHashes k n S + 8 * (S.length * (S.length - 1) * A) := by
    rw [h2n] at hsum_ineq
    have h1 := Nat.mul_le_mul_left 8 hsum_ineq
    rw [Nat.mul_add] at h1
    exact h1
  rw [h2np1]
  omega

/-- Constructive logarithmic bracket: every `m` with `2 ≤ m ≤ 2 ^ n` lies in `[2^(k-2), 2^(k-1)]`
    for some `k` with `2 ≤ k ≤ n + 1`! -/
theorem exists_log_bracket (n m : Nat) (hlo : 2 ≤ m) (hhi : m ≤ 2 ^ n) :
    ∃ k : Nat, 2 ≤ k ∧ k ≤ n + 1 ∧ 2 ^ (k - 2) ≤ m ∧ m ≤ 2 ^ (k - 1) := by
  induction n with
  | zero => simp only [Nat.pow_zero] at hhi; omega
  | succ n ih =>
    by_cases hle : m ≤ 2 ^ n
    · rcases ih hle with ⟨k, hk2, hkn, h1, h2⟩
      exact ⟨k, hk2, by omega, h1, h2⟩
    · refine ⟨n + 2, by omega, by omega, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel]; omega
      · have heq : n + 2 - 1 = n + 1 := by omega
        rw [heq]; exact hhi

/-- Every nodup list of length-`n` bitstrings has length `≤ 2 ^ n`! -/
theorem nodup_bits_length_le (n : Nat) (S : List (List Bool)) (hnd : S.Nodup)
    (hlen : ∀ x ∈ S, x.length = n) : S.length ≤ 2 ^ n := by
  have hsub : ∀ x ∈ S, x ∈ allBits n := fun x hx => (mem_allBits_iff n x).mpr (hlen x hx)
  -- Constructive pigeonhole via removing elements from `allBits n`!
  have hgen : ∀ {α : Type} [DecidableEq α] (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
    intro α _ A
    induction A with
    | nil => intro B _ _; exact Nat.zero_le _
    | cons a as iha =>
      intro B hndA hsubA
      simp only [List.nodup_cons] at hndA
      rcases hndA with ⟨hnotmem, hnd_as⟩
      have haB : a ∈ B := hsubA a List.mem_cons_self
      let B' := B.erase a
      have hsub' : ∀ x ∈ as, x ∈ B' := by
        intro x hx
        have hne : x ≠ a := fun h => hnotmem (h ▸ hx)
        have hxB : x ∈ B := hsubA x (List.mem_cons_of_mem a hx)
        exact (List.mem_erase_of_ne hne).mpr hxB
      have hle := iha (B.erase a) hnd_as hsub'
      have herase : (B.erase a).length + 1 = B.length := by
        have h1 := List.length_erase_of_mem haB
        have hpos : 1 ≤ B.length := by
          cases B with
          | nil => cases haB
          | cons _ _ => simp only [List.length_cons]; omega
        omega
      simp only [List.length_cons]
      omega
  calc S.length ≤ (allBits n).length := hgen S (allBits n) hnd hsub
    _ = 2 ^ n := allBits_length n

/-- **Master Isolation Existence Theorem (`valiant_vazirani_exists_k_isolation`):**
    For EVERY `n ≥ 1` and EVERY nonempty nodup `S ⊆ {0, 1}^n`, there exists `k ≤ n + 1`
    such that **`8 * countUniqueHashes k n S ≥ (allHashes k n).length`**! -/
theorem valiant_vazirani_exists_k_isolation (n : Nat) (hn : 1 ≤ n)
    (S : List (List Bool)) (hnd : S.Nodup) (hlen : ∀ x ∈ S, x.length = n) (hne : 1 ≤ S.length) :
    ∃ k : Nat, k ≤ n + 1 ∧ (allHashes k n).length ≤ 8 * countUniqueHashes k n S := by
  by_cases h1 : S.length = 1
  · refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [countUniqueHashes, allHashes, allTuples, hitCount, hashHit]
    have hfilt : ∀ (L : List (List Bool)), L.filter (fun x => [].all (fun r => rowHit r x)) = L := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.all_nil, List.filter_cons, ↓reduceIte]
        congr 1
    simp only [List.filter_cons, List.filter_nil, hfilt S, h1]
    decide
  · have hge2 : 2 ≤ S.length := by omega
    have hle2n : S.length ≤ 2 ^ n := nodup_bits_length_le n S hnd hlen
    rcases exists_log_bracket n S.length hge2 hle2n with ⟨k, hk2, hkn, hlo, hhi⟩
    exact ⟨k, hkn, valiant_vazirani_isolation_bound n k hn hk2 S hnd hlen hlo hhi⟩

/-! ## Section 4: Theorem 2 — Linear-Size Tseitin XOR-Chain Compilation to `3-SAT` Preserving Uniqueness! -/

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause

def evalLit (α : Nat → Bool) (l : Lit) : Bool :=
  if l.2 then α l.1 else !(α l.1)

def evalClause (α : Nat → Bool) : Clause → Bool
  | [] => false
  | l :: rest => evalLit α l || evalClause α rest

def evalCNF (α : Nat → Bool) : CNF → Bool
  | [] => true
  | c :: rest => evalClause α c && evalCNF α rest

def Is3CNF (F : CNF) : Prop := ∀ c ∈ F, c.length ≤ 3
def VarsBound (n : Nat) (F : CNF) : Prop := ∀ c ∈ F, ∀ l ∈ c, l.1 < n

theorem evalCNF_append (α : Nat → Bool) (F1 F2 : CNF) :
    evalCNF α (F1 ++ F2) = (evalCNF α F1 && evalCNF α F2) := by
  induction F1 with
  | nil => simp only [List.nil_append, evalCNF, Bool.true_and]
  | cons c cs ih => simp only [List.cons_append, evalCNF, ih, Bool.and_assoc]

/-- 2-clause equality gadget enforcing `α w = α u` (each clause width `2 ≤ 3`). -/
def eqClauses (u w : Nat) : CNF :=
  [ [(u, false), (w, true)],
    [(u, true),  (w, false)] ]

/-- 4-clause 3-SAT XOR gadget enforcing `α w = Bool.xor (α u) (α v)` (each clause width `3 ≤ 3`). -/
def xorClauses (u v w : Nat) : CNF :=
  [ [(u, false), (v, false), (w, false)],
    [(u, false), (v, true),  (w, true)],
    [(u, true),  (v, false), (w, true)],
    [(u, true),  (v, true),  (w, false)] ]

theorem evalCNF_eqClauses_iff (α : Nat → Bool) (u w : Nat) :
    evalCNF α (eqClauses u w) = true ↔ α w = α u := by
  simp only [eqClauses, evalCNF, evalClause, evalLit]
  cases α u <;> cases α w <;> decide

theorem evalCNF_xorClauses_iff (α : Nat → Bool) (u v w : Nat) :
    evalCNF α (xorClauses u v w) = true ↔ α w = Bool.xor (α u) (α v) := by
  simp only [xorClauses, evalCNF, evalClause, evalLit]
  cases α u <;> cases α v <;> cases α w <;> decide

/-- Compile step-by-step XOR accumulation of `a` (from input index `idx` onward), starting from
    wire `wPrev`, allocating fresh wires `wPrev + 1, ..., wPrev + a.length`! -/
def compileRowSteps (idx wPrev : Nat) : List Bool → CNF
  | [] => []
  | a0 :: as =>
    let stepCs := if a0 then xorClauses wPrev idx (wPrev + 1) else eqClauses wPrev (wPrev + 1)
    stepCs ++ compileRowSteps (idx + 1) (wPrev + 1) as

/-- Compile a single affine hash row `r = b :: a` (length `n + 1`) using auxiliary wires
    `auxStart .. auxStart + n` (`n + 1` wires total, `≤ 4 * n + 2` 3-clauses):
    - `auxStart = false` (unit clause `[(auxStart, false)]`),
    - `auxStart + j + 1 = prefix_xor` over `0..j`,
    - `auxStart + n = b` (unit clause `[(auxStart + n, b)]`). -/
def compileRow (auxStart : Nat) (r : List Bool) : CNF :=
  match r with
  | [] => [[]]
  | b :: a =>
    [[(auxStart, false)]] ++ compileRowSteps 0 auxStart a ++ [[(auxStart + a.length, b)]]

/-- Compile all `k` rows of hash `H`, assigning row `j` the disjoint auxiliary block
    `[auxStart + j * (n + 1), auxStart + (j + 1) * (n + 1))`! -/
def compileHash (n auxStart : Nat) : List (List Bool) → CNF
  | [] => []
  | r :: rs => compileRow auxStart r ++ compileHash n (auxStart + (n + 1)) rs

/-- The complete Valiant–Vazirani compiled `3-CNF`: `F ++ compileHash n n H` on `n + H.length * (n + 1)` vars! -/
def vv3Sat (n : Nat) (F : CNF) (H : List (List Bool)) : CNF :=
  F ++ compileHash n n H

def vvTotalVars (n : Nat) (H : List (List Bool)) : Nat :=
  n + H.length * (n + 1)

theorem compileRowSteps_length_le (idx wPrev : Nat) (a : List Bool) :
    (compileRowSteps idx wPrev a).length ≤ 4 * a.length := by
  induction a generalizing idx wPrev with
  | nil => exact Nat.le_refl 0
  | cons a0 as ih =>
    simp only [compileRowSteps, List.length_append, List.length_cons]
    have hih := ih (idx + 1) (wPrev + 1)
    cases a0 with
    | true => simp only [↓reduceIte, xorClauses, List.length_cons, List.length_nil]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte, eqClauses, List.length_cons, List.length_nil]; omega

theorem compileRowSteps_is3CNF (idx wPrev : Nat) (a : List Bool) :
    Is3CNF (compileRowSteps idx wPrev a) := by
  induction a generalizing idx wPrev with
  | nil => intro c hc; cases hc
  | cons a0 as ih =>
    intro c hc
    simp only [compileRowSteps, List.mem_append] at hc
    rcases hc with hstep | hrest
    · cases a0 with
      | true =>
        simp only [↓reduceIte, xorClauses, List.mem_cons, List.not_mem_nil, or_false] at hstep
        rcases hstep with rfl | rfl | rfl | rfl <;> simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, eqClauses, List.mem_cons, List.not_mem_nil, or_false] at hstep
        rcases hstep with rfl | rfl <;> simp
    · exact ih (idx + 1) (wPrev + 1) c hrest

theorem compileRow_is3CNF (auxStart : Nat) (r : List Bool) :
    Is3CNF (compileRow auxStart r) := by
  cases r with
  | nil =>
    intro c hc; simp only [compileRow, List.mem_singleton] at hc; subst hc; simp
  | cons b a =>
    intro c hc
    simp only [compileRow, List.mem_append, List.mem_singleton] at hc
    rcases hc with (rfl | hmid) | rfl
    · simp
    · exact compileRowSteps_is3CNF 0 auxStart a c hmid
    · simp

theorem compileRow_length_le (auxStart n : Nat) (r : List Bool) (hr : r.length = n + 1) :
    (compileRow auxStart r).length ≤ 4 * n + 2 := by
  cases r with
  | nil => simp at hr
  | cons b a =>
    simp only [List.length_cons] at hr
    simp only [compileRow, List.length_append, List.length_singleton]
    have hst := compileRowSteps_length_le 0 auxStart a
    omega

theorem vv3Sat_is3CNF (n : Nat) (F : CNF) (H : List (List Bool)) (h3 : Is3CNF F) :
    Is3CNF (vv3Sat n F H) := by
  have hH : ∀ (s : Nat) (rows : List (List Bool)), Is3CNF (compileHash n s rows) := by
    intro s rows
    induction rows generalizing s with
    | nil => intro c hc; cases hc
    | cons r rs ih =>
      intro c hc
      simp only [compileHash, List.mem_append] at hc
      rcases hc with hr | hrs
      · exact compileRow_is3CNF s r c hr
      · exact ih (s + (n + 1)) c hrs
  intro c hc
  simp only [vv3Sat, List.mem_append] at hc
  rcases hc with hF | hCH
  · exact h3 c hF
  · exact hH n H c hCH

theorem vv3Sat_clause_bound (n : Nat) (F : CNF) (H : List (List Bool))
    (hrows : ∀ r ∈ H, r.length = n + 1) :
    (vv3Sat n F H).length ≤ F.length + H.length * (4 * n + 2) := by
  have hH : ∀ (s : Nat) (rows : List (List Bool)),
      (∀ r ∈ rows, r.length = n + 1) → (compileHash n s rows).length ≤ rows.length * (4 * n + 2) := by
    intro s rows
    induction rows generalizing s with
    | nil => intro _; simp only [compileHash, List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
    | cons r rs ih =>
      intro hrl
      simp only [compileHash, List.length_append, List.length_cons]
      have hmul : (rs.length + 1) * (4 * n + 2) = rs.length * (4 * n + 2) + (4 * n + 2) := Nat.succ_mul _ _
      have h1 := compileRow_length_le s n r (hrl r List.mem_cons_self)
      have h2 := ih (s + (n + 1)) (fun r0 hr0 => hrl r0 (List.mem_cons_of_mem r hr0))
      omega
  simp only [vv3Sat, List.length_append]
  have := hH n H hrows
  omega

/-- Extract the length-`n` input bitstring from an assignment `α : Nat → Bool`. -/
def extractBits (α : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => extractBits α n ++ [α n]

def extractFrom (α : Nat → Bool) (start : Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => α start :: extractFrom α (start + 1) k

theorem extractFrom_length (α : Nat → Bool) (start k : Nat) :
    (extractFrom α start k).length = k := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih => simp only [extractFrom, List.length_cons, ih]

/-- Forward XOR prefix accumulator starting from `acc` along `a` reading `α (idx + j)`. -/
def accDot (α : Nat → Bool) (idx : Nat) (acc : Bool) : List Bool → Bool
  | [] => acc
  | a0 :: as => accDot α (idx + 1) (if a0 then Bool.xor acc (α idx) else acc) as

theorem accDot_eq_xor_dotGF2 (α : Nat → Bool) (idx : Nat) (acc : Bool) (a : List Bool) :
    accDot α idx acc a = Bool.xor acc (dotGF2 a (extractFrom α idx a.length)) := by
  induction a generalizing idx acc with
  | nil => simp only [accDot, extractFrom, dotGF2, Bool.xor_false]
  | cons a0 as ih =>
    simp only [accDot, List.length_cons, extractFrom, dotGF2]
    rw [ih (idx + 1)]
    cases a0 <;> cases acc <;> cases α idx <;> cases dotGF2 as (extractFrom α (idx + 1) as.length) <;> rfl

/-- Uniqueness of auxiliary wires in `compileRowSteps`: ANY assignment `α` satisfying
    `compileRowSteps idx wPrev a` forces EVERY wire `wPrev + j` (`j ≤ a.length`) to equal
    `accDot α idx (α wPrev) (a.take j)` (and in particular forces `α (wPrev + a.length) = accDot α idx (α wPrev) a`)! -/
theorem compileRowSteps_forces_wires (α : Nat → Bool) (idx wPrev : Nat) (a : List Bool)
    (hsat : evalCNF α (compileRowSteps idx wPrev a) = true) :
    (∀ j, j ≤ a.length → α (wPrev + j) = accDot α idx (α wPrev) (a.take j)) ∧
    α (wPrev + a.length) = accDot α idx (α wPrev) a := by
  induction a generalizing idx wPrev with
  | nil =>
    refine ⟨fun j hj => ?_, by simp only [List.length_nil, Nat.add_zero, accDot]⟩
    simp only [List.length_nil] at hj
    have hj0 : j = 0 := by omega
    subst hj0; simp only [Nat.add_zero, List.take_nil, accDot]
  | cons a0 as ih =>
    simp only [compileRowSteps, evalCNF_append, Bool.and_eq_true] at hsat
    rcases hsat with ⟨hstep, hrest⟩
    have hw1 : α (wPrev + 1) = (if a0 then Bool.xor (α wPrev) (α idx) else α wPrev) := by
      cases a0 with
      | true => simp only [↓reduceIte] at hstep ⊢; exact (evalCNF_xorClauses_iff α wPrev idx (wPrev + 1)).mp hstep
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢; exact (evalCNF_eqClauses_iff α wPrev (wPrev + 1)).mp hstep
    rcases ih (idx + 1) (wPrev + 1) hrest with ⟨hrec, hrec_end⟩
    constructor
    · intro j hj
      cases j with
      | zero => simp only [Nat.add_zero, List.take_zero, accDot]
      | succ j' =>
        simp only [List.length_cons] at hj
        have h1 := hrec j' (by omega)
        have heq : wPrev + (j' + 1) = wPrev + 1 + j' := by omega
        rw [heq, h1, hw1]
        rfl
    · simp only [List.length_cons]
      have heq : wPrev + (as.length + 1) = wPrev + 1 + as.length := by omega
      rw [heq, hrec_end, hw1]
      rfl

/-- Exact semantics & wire-uniqueness of a single compiled row `compileRow auxStart (b :: a)`! -/
theorem compileRow_sound_and_unique (α : Nat → Bool) (auxStart : Nat) (b : Bool) (a : List Bool)
    (hsat : evalCNF α (compileRow auxStart (b :: a)) = true) :
    rowHit (b :: a) (extractFrom α 0 a.length) = true ∧
    ∀ j, j ≤ a.length → α (auxStart + j) = accDot α 0 false (a.take j) := by
  simp only [compileRow, evalCNF_append, Bool.and_eq_true] at hsat
  rcases hsat with ⟨⟨hinit, hsteps⟩, hfinal⟩
  have h0 : α auxStart = false := by
    simp only [evalCNF, evalClause, evalLit, Bool.or_false, Bool.and_true] at hinit
    cases h : α auxStart <;> rw [h] at hinit <;> simp_all
  have hend : α (auxStart + a.length) = b := by
    simp only [evalCNF, evalClause, evalLit, Bool.or_false, Bool.and_true] at hfinal
    cases b <;> cases h : α (auxStart + a.length) <;> rw [h] at hfinal <;> simp_all
  rcases compileRowSteps_forces_wires α 0 auxStart a hsteps with ⟨hwires, hlast⟩
  rw [h0] at hwires hlast
  refine ⟨?_, hwires⟩
  simp only [rowHit]
  have hdot := accDot_eq_xor_dotGF2 α 0 false a
  simp only [Bool.false_xor] at hdot
  rw [← hdot, ← hlast, hend]
  exact beq_self_eq_true b

/-- Constructive extension of an input assignment `x : List Bool` (length `n`) to ALL `n + H.length * (n + 1)`
    variables of `vv3Sat n F H`! -/
def assignFromBits (x : List Bool) : Nat → Bool :=
  fun i => x.getD i false

theorem extractFrom_congr (α β : Nat → Bool) (s k : Nat)
    (h : ∀ i, s ≤ i → i < s + k → α i = β i) :
    extractFrom α s k = extractFrom β s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [extractFrom]
    rw [h s (Nat.le_refl s) (by omega)]
    congr 1
    exact ih (s + 1) (fun i h1 h2 => h i (by omega) (by omega))

theorem extractFrom_assignFromBits_clean (x : List Bool) :
    extractFrom (assignFromBits x) 0 x.length = x := by
  have hgen : ∀ (s : Nat) (zs : List Bool),
      extractFrom (fun i => zs.getD (i - s) false) s zs.length = zs := by
    intro s zs
    induction zs generalizing s with
    | nil => rfl
    | cons z rs ih =>
      simp only [List.length_cons, extractFrom, Nat.sub_self, List.getD_cons_zero]
      congr 1
      have hcongr : extractFrom (fun i => (z :: rs).getD (i - s) false) (s + 1) rs.length =
                    extractFrom (fun i => rs.getD (i - (s + 1)) false) (s + 1) rs.length := by
        apply extractFrom_congr
        intro i h1 _
        have hsub : i - s = (i - (s + 1)) + 1 := by omega
        rw [hsub]; rfl
      rw [hcongr, ih (s + 1)]
  simpa [assignFromBits] using hgen 0 x

/-- Full canonical extension of `x : List Bool` (length `n`) to ALL auxiliary wires of `H`:
    for `i < n`: `x.getD i false`;
    for `i ≥ n`: row `q := (i - n) / (n + 1)`, offset `rem := (i - n) % (n + 1)`,
    wire value = `accDot (assignFromBits x) 0 false (a_q.take rem)`! -/
def extendHashAssign (n : Nat) (H : List (List Bool)) (x : List Bool) : Nat → Bool :=
  fun i =>
    if i < n then x.getD i false
    else
      let q := (i - n) / (n + 1)
      let rem := (i - n) % (n + 1)
      match H[q]? with
      | some (_ :: a) => accDot (assignFromBits x) 0 false (a.take rem)
      | _ => false

theorem extendHashAssign_agree_lt (n : Nat) (H : List (List Bool)) (x : List Bool) (i : Nat) (hi : i < n) :
    extendHashAssign n H x i = assignFromBits x i := by
  simp only [extendHashAssign, hi, ↓reduceIte, assignFromBits]

theorem accDot_congr (α β : Nat → Bool) (idx : Nat) (acc : Bool) (a : List Bool)
    (h : ∀ i, idx ≤ i → i < idx + a.length → α i = β i) :
    accDot α idx acc a = accDot β idx acc a := by
  induction a generalizing idx acc with
  | nil => rfl
  | cons a0 as ih =>
    simp only [accDot, List.length_cons] at h ⊢
    rw [h idx (Nat.le_refl idx) (by omega)]
    exact ih (idx + 1) _ (fun i h1 h2 => h i (by omega) (by omega))

theorem evalCNF_agree_varsBound (n : Nat) (F : CNF) (hb : VarsBound n F)
    (α β : Nat → Bool) (h : ∀ i, i < n → α i = β i) :
    evalCNF α F = evalCNF β F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalCNF]
    have hc : evalClause α c = evalClause β c := by
      have hcb := hb c List.mem_cons_self
      clear ih hb cs
      induction c with
      | nil => rfl
      | cons l ls ihl =>
        simp only [evalClause, evalLit]
        rw [h l.1 (hcb l List.mem_cons_self), ihl (fun l0 hl0 => hcb l0 (List.mem_cons_of_mem l hl0))]
    rw [hc, ih (fun c0 hc0 => hb c0 (List.mem_cons_of_mem c hc0))]

/-- Satisfying `compileRowSteps` from any assignment whose wires match `accDot`! -/
theorem compileRowSteps_complete (α : Nat → Bool) (idx wPrev : Nat) (a : List Bool)
    (hw : ∀ j, j ≤ a.length → α (wPrev + j) = accDot α idx (α wPrev) (a.take j)) :
    evalCNF α (compileRowSteps idx wPrev a) = true := by
  induction a generalizing idx wPrev with
  | nil => rfl
  | cons a0 as ih =>
    simp only [compileRowSteps, evalCNF_append, Bool.and_eq_true]
    have hw1 : α (wPrev + 1) = (if a0 then Bool.xor (α wPrev) (α idx) else α wPrev) := by
      have h := hw 1 (by simp only [List.length_cons]; omega)
      simpa [List.take, accDot] using h
    constructor
    · cases a0 with
      | true =>
        simp only [↓reduceIte] at hw1 ⊢
        exact (evalCNF_xorClauses_iff α wPrev idx (wPrev + 1)).mpr hw1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hw1 ⊢
        exact (evalCNF_eqClauses_iff α wPrev (wPrev + 1)).mpr hw1
    · apply ih (idx + 1) (wPrev + 1)
      intro j hj
      have h := hw (j + 1) (by simp only [List.length_cons]; omega)
      have heq : wPrev + (j + 1) = wPrev + 1 + j := by omega
      rw [← heq, h]
      simp only [List.take, accDot, ← hw1]

/-- **Completeness of `extendHashAssign` (`vv3Sat_extend_sat`):**
    If `x` (length `n`) satisfies `F` AND `hashHit H x = true`, then `extendHashAssign n H x`
    satisfies `vv3Sat n F H`! -/
theorem vv3Sat_extend_sat (n : Nat) (F : CNF) (hb : VarsBound n F)
    (H : List (List Bool)) (hrows : ∀ r ∈ H, r.length = n + 1)
    (x : List Bool) (hx : x.length = n)
    (hF : evalCNF (assignFromBits x) F = true) (hH : hashHit H x = true) :
    evalCNF (extendHashAssign n H x) (vv3Sat n F H) = true := by
  simp only [vv3Sat, evalCNF_append, Bool.and_eq_true]
  constructor
  · rw [evalCNF_agree_varsBound n F hb (extendHashAssign n H x) (assignFromBits x)
      (fun i hi => extendHashAssign_agree_lt n H x i hi)]
    exact hF
  · -- Prove `compileHash` satisfied row-by-row for suffix `H.drop q` starting at `n + q * (n + 1)`!
    have hsuf : ∀ (q : Nat) (rows : List (List Bool)),
        (∀ idx r, rows[idx]? = some r → H[q + idx]? = some r) →
        (∀ r ∈ rows, r.length = n + 1) →
        hashHit rows x = true →
        evalCNF (extendHashAssign n H x) (compileHash n (n + q * (n + 1)) rows) = true := by
      intro q rows
      induction rows generalizing q with
      | nil => intro _ _ _; rfl
      | cons r rs ih =>
        intro hidx hrl hhit
        simp only [compileHash, evalCNF_append, Bool.and_eq_true]
        simp only [hashHit, List.all_cons, Bool.and_eq_true] at hhit
        rcases hhit with ⟨hr_hit, hrs_hit⟩
        have hr_len : r.length = n + 1 := hrl r List.mem_cons_self
        have hHq : H[q]? = some r := by
          have := hidx 0 r rfl
          simpa using this
        constructor
        · cases r with
          | nil => simp at hr_len
          | cons b a =>
            simp only [List.length_cons] at hr_len
            have ha_len : a.length = n := by omega
            simp only [compileRow, evalCNF_append, Bool.and_eq_true]
            have hwire : ∀ j, j ≤ n →
                extendHashAssign n H x (n + q * (n + 1) + j) = accDot (assignFromBits x) 0 false (a.take j) := by
              intro j hj
              simp only [extendHashAssign]
              have hnotlt : ¬ (n + q * (n + 1) + j < n) := by omega
              simp only [hnotlt, ↓reduceIte]
              have hsub : n + q * (n + 1) + j - n = q * (n + 1) + j := by omega
              rw [hsub]
              have hdiv : (q * (n + 1) + j) / (n + 1) = q := by
                rw [Nat.mul_comm q (n + 1), Nat.mul_add_div (by omega : 0 < n + 1),
                    Nat.div_eq_of_lt (by omega : j < n + 1), Nat.add_zero]
              have hmod : (q * (n + 1) + j) % (n + 1) = j := by
                rw [Nat.mul_comm q (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : j < n + 1)]
              rw [hdiv, hmod, hHq]
            have hw0 : extendHashAssign n H x (n + q * (n + 1)) = false := by
              have h := hwire 0 (Nat.zero_le n)
              simpa [List.take_zero, accDot] using h
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · simp only [evalCNF, evalClause, evalLit, Bool.or_false, Bool.and_true, hw0]; rfl
            · apply compileRowSteps_complete
              intro j hj
              rw [ha_len] at hj
              rw [hwire j hj, hw0]
              apply accDot_congr
              intro i _ hhi
              have hlt : i < n := by
                have htl : (a.take j).length ≤ j := List.length_take_le j a
                omega
              exact (extendHashAssign_agree_lt n H x i hlt).symm
            · simp only [evalCNF, evalClause, evalLit, Bool.or_false, Bool.and_true, ha_len]
              rw [hwire n (Nat.le_refl n)]
              have htake : a.take n = a := by rw [← ha_len]; exact List.take_length
              rw [htake, accDot_eq_xor_dotGF2, Bool.false_xor, ha_len, ← hx, extractFrom_assignFromBits_clean]
              simp only [rowHit] at hr_hit
              have heq : dotGF2 a x = b := beq_iff_eq.mp hr_hit
              rw [heq]; cases b <;> rfl
        · have heq_s : n + q * (n + 1) + (n + 1) = n + (q + 1) * (n + 1) := by
            rw [Nat.succ_mul]; omega
          rw [heq_s]
          apply ih (q + 1)
          · intro idx r0 hr0
            have h1 := hidx (idx + 1) r0 hr0
            have heq2 : q + (idx + 1) = q + 1 + idx := by omega
            rw [← heq2]; exact h1
          · exact fun r0 hr0 => hrl r0 (List.mem_cons_of_mem r hr0)
          · exact hrs_hit
    have h0 := hsuf 0 H (fun idx r hr => by simpa using hr) hrows hH
    simpa using h0

/-- **Soundness & Exact Aux-Uniqueness of `vv3Sat` (`vv3Sat_sound_and_unique_aux`):**
    If ANY assignment `α` satisfies `vv3Sat n F H`, then letting `x := extractFrom α 0 n`:
    1. `x.length = n`, `evalCNF (assignFromBits x) F = true`, and `hashHit H x = true`;
    2. For EVERY variable `i < vvTotalVars n H`, `α i = extendHashAssign n H x i`!
    (So EVERY satisfying assignment of `vv3Sat n F H` is **100% UNIQUELY DETERMINED** by its restriction `x` to `[0, n)`!) -/
theorem vv3Sat_sound_and_unique_aux (n : Nat) (F : CNF) (hb : VarsBound n F)
    (H : List (List Bool)) (hrows : ∀ r ∈ H, r.length = n + 1)
    (α : Nat → Bool) (hsat : evalCNF α (vv3Sat n F H) = true) :
    let x := extractFrom α 0 n
    evalCNF (assignFromBits x) F = true ∧
    hashHit H x = true ∧
    ∀ i, i < vvTotalVars n H → α i = extendHashAssign n H x i := by
  have hagree_x : ∀ i, i < n → assignFromBits (extractFrom α 0 n) i = α i := by
    intro i hi
    have hgen : ∀ (s k j : Nat), j < k → (extractFrom α s k).getD j false = α (s + j) := by
      intro s k
      induction k generalizing s with
      | zero => intro j hj; omega
      | succ k ih =>
        intro j hj
        cases j with
        | zero => simp only [extractFrom, List.getD_cons_zero, Nat.add_zero]
        | succ j' =>
          simp only [extractFrom, List.getD_cons_succ]
          have h1 := ih (s + 1) j' (by omega)
          have heq : s + (j' + 1) = s + 1 + j' := by omega
          rw [heq]; exact h1
    simpa [assignFromBits] using hgen 0 n i hi
  simp only [vv3Sat, evalCNF_append, Bool.and_eq_true] at hsat
  rcases hsat with ⟨hF, hCH⟩
  have hFx : evalCNF (assignFromBits (extractFrom α 0 n)) F = true := by
    rw [evalCNF_agree_varsBound n F hb _ α hagree_x]; exact hF
  -- Walk `compileHash` row by row to extract BOTH `hashHit H x = true` AND exact wire agreement!
  have hwalk : ∀ (q : Nat) (rows : List (List Bool)),
      (∀ idx r, rows[idx]? = some r → H[q + idx]? = some r) →
      (∀ r ∈ rows, r.length = n + 1) →
      evalCNF α (compileHash n (n + q * (n + 1)) rows) = true →
      hashHit rows (extractFrom α 0 n) = true ∧
      ∀ i, n + q * (n + 1) ≤ i → i < n + (q + rows.length) * (n + 1) →
        α i = extendHashAssign n H (extractFrom α 0 n) i := by
    intro q rows
    induction rows generalizing q with
    | nil =>
      intro _ _ _
      exact ⟨rfl, fun i h1 h2 => by simp only [List.length_nil, Nat.add_zero] at h2; omega⟩
    | cons r rs ih =>
      intro hidx hrl heval
      simp only [compileHash, evalCNF_append, Bool.and_eq_true] at heval
      rcases heval with ⟨hr_eval, hrs_eval⟩
      have hr_len : r.length = n + 1 := hrl r List.mem_cons_self
      have hHq : H[q]? = some r := by have := hidx 0 r rfl; simpa using this
      have heq_s : n + q * (n + 1) + (n + 1) = n + (q + 1) * (n + 1) := by rw [Nat.succ_mul]; omega
      rw [heq_s] at hrs_eval
      rcases ih (q + 1)
        (fun idx r0 hr0 => by
          have h1 : H[q + (idx + 1)]? = some r0 := hidx (idx + 1) r0 hr0
          have heq : q + (idx + 1) = q + 1 + idx := by omega
          rw [heq] at h1
          exact h1)
        (fun r0 hr0 => hrl r0 (List.mem_cons_of_mem r hr0)) hrs_eval with ⟨hrs_hit, hrs_wires⟩
      cases r with
      | nil => simp at hr_len
      | cons b a =>
        simp only [List.length_cons] at hr_len
        have ha_len : a.length = n := by omega
        rcases compileRow_sound_and_unique α (n + q * (n + 1)) b a hr_eval with ⟨hr_hit, hwires⟩
        rw [ha_len] at hr_hit hwires
        constructor
        · simp only [hashHit, List.all_cons, hr_hit, Bool.true_and]; exact hrs_hit
        · intro i h1 h2
          by_cases hlt : i < n + (q + 1) * (n + 1)
          · let j := i - (n + q * (n + 1))
            have hj_le : j ≤ n := by
              have : (q + 1) * (n + 1) = q * (n + 1) + (n + 1) := by rw [Nat.succ_mul]
              omega
            have hi_eq : i = n + q * (n + 1) + j := by omega
            rw [hi_eq, hwires j hj_le]
            simp only [extendHashAssign]
            have hnotlt : ¬ (n + q * (n + 1) + j < n) := by omega
            simp only [hnotlt, ↓reduceIte]
            have hsub : n + q * (n + 1) + j - n = q * (n + 1) + j := by omega
            rw [hsub]
            have hdiv : (q * (n + 1) + j) / (n + 1) = q := by
              rw [Nat.mul_comm q (n + 1), Nat.mul_add_div (by omega : 0 < n + 1),
                  Nat.div_eq_of_lt (by omega : j < n + 1), Nat.add_zero]
            have hmod : (q * (n + 1) + j) % (n + 1) = j := by
              rw [Nat.mul_comm q (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : j < n + 1)]
            rw [hdiv, hmod, hHq]
            apply accDot_congr
            intro idx _ hhi
            have hlt_n : idx < n := by
              have htl : (a.take j).length ≤ j := List.length_take_le j a
              omega
            exact (hagree_x idx hlt_n).symm
          · have h2' : i < n + (q + 1 + rs.length) * (n + 1) := by
              simp only [List.length_cons] at h2
              have heq2 : q + (rs.length + 1) = q + 1 + rs.length := by omega
              rw [← heq2]; exact h2
            exact hrs_wires i (by omega) h2'
  have hw0 := hwalk 0 H (fun idx r hr => by simpa using hr) hrows (by simpa using hCH)
  refine ⟨hFx, hw0.1, fun i hi => ?_⟩
  by_cases hlt : i < n
  · rw [extendHashAssign_agree_lt n H _ i hlt, hagree_x i hlt]
  · exact hw0.2 i (by omega) (by simpa [vvTotalVars] using hi)

/-! ## Section 5: Theorem 3 — End-to-End Valiant–Vazirani Unique-3-SAT Reduction (`NP ≤_rp USAT`) -/

/-- A formula `G` on `V` variables is **UNIQUELY SATISFIABLE** iff there exists a satisfying assignment
    `α`, and EVERY satisfying assignment `β` agrees with `α` on all variables `< V`! -/
def UniquelySatisfiable (V : Nat) (G : CNF) : Prop :=
  ∃ α : Nat → Bool, evalCNF α G = true ∧
    ∀ β : Nat → Bool, evalCNF β G = true → ∀ i, i < V → β i = α i

/-- The exact nodup list of satisfying length-`n` assignments of `F`! -/
def satSolutions (n : Nat) (F : CNF) : List (List Bool) :=
  (allBits n).filter (fun x => evalCNF (assignFromBits x) F)

theorem satSolutions_nodup (n : Nat) (F : CNF) : (satSolutions n F).Nodup :=
  nodup_filter _ (allBits n) (allBits_nodup n)

theorem mem_satSolutions_iff (n : Nat) (F : CNF) (x : List Bool) :
    x ∈ satSolutions n F ↔ x.length = n ∧ evalCNF (assignFromBits x) F = true := by
  simp only [satSolutions, List.mem_filter, mem_allBits_iff]

/-- **Exact Equivalence Between Hash Isolation & Unique Satisfiability of `vv3Sat n F H`:** -/
theorem hitCount_eq_one_implies_unique_sat (n : Nat) (F : CNF) (hb : VarsBound n F)
    (H : List (List Bool)) (hrows : ∀ r ∈ H, r.length = n + 1)
    (huniq : hitCount (satSolutions n F) H = 1) :
    UniquelySatisfiable (vvTotalVars n H) (vv3Sat n F H) := by
  -- Extract the unique element `x0` of `(satSolutions n F).filter (fun x => hashHit H x)`!
  cases hfilt : (satSolutions n F).filter (fun x => hashHit H x) with
  | nil => simp only [hitCount, hfilt, List.length_nil] at huniq; omega
  | cons x0 rest =>
    simp only [hitCount, hfilt, List.length_cons] at huniq
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp only [List.length_cons] at huniq; omega
    subst hrest
    have hx0_mem : x0 ∈ (satSolutions n F).filter (fun x => hashHit H x) := by rw [hfilt]; exact List.mem_cons_self
    simp only [List.mem_filter, mem_satSolutions_iff] at hx0_mem
    rcases hx0_mem with ⟨⟨hx0_len, hx0_F⟩, hx0_H⟩
    refine ⟨extendHashAssign n H x0, vv3Sat_extend_sat n F hb H hrows x0 hx0_len hx0_F hx0_H, ?_⟩
    intro β hβ_sat i hi
    rcases vv3Sat_sound_and_unique_aux n F hb H hrows β hβ_sat with ⟨hβF, hβH, hβ_ext⟩
    have hmem_β : extractFrom β 0 n ∈ (satSolutions n F).filter (fun x => hashHit H x) := by
      simp only [List.mem_filter, mem_satSolutions_iff]
      exact ⟨⟨extractFrom_length β 0 n, hβF⟩, hβH⟩
    rw [hfilt, List.mem_singleton] at hmem_β
    rw [hβ_ext i hi, hmem_β]

/-- **Soundness on UNSAT Formulas (`vv3Sat_unsat_of_unsat`):**
    If `F` is UNSAT, then `vv3Sat n F H` is UNSAT for **EVERY** hash `H`! -/
theorem vv3Sat_unsat_of_unsat (n : Nat) (F : CNF) (hb : VarsBound n F)
    (hunsat : ∀ α, evalCNF α F = false)
    (H : List (List Bool)) (hrows : ∀ r ∈ H, r.length = n + 1) :
    ∀ α, evalCNF α (vv3Sat n F H) = false := by
  intro α
  cases h : evalCNF α (vv3Sat n F H) with
  | false => rfl
  | true =>
    rcases vv3Sat_sound_and_unique_aux n F hb H hrows α h with ⟨hF, _, _⟩
    rw [hunsat (assignFromBits (extractFrom α 0 n))] at hF
    cases hF

/-- **Theorem 3 (`valiant_vazirani_3sat_isolation` — End-to-End Valiant–Vazirani `NP ≤_rp USAT` for `3-SAT`):**
    For EVERY `n ≥ 1` and EVERY satisfiable `3-CNF` `F` on `n` variables (`Is3CNF F`, `VarsBound n F`,
    `∃ α, evalCNF α F = true`):
    there constructively exists `k ≤ n + 1` such that:
      1. `8 * countUniqueHashes k n (satSolutions n F) ≥ (allHashes k n).length` (at least `1/8` of all
         hashes `H ∈ allHashes k n` isolate `F`!), AND
      2. For EVERY isolating hash `H ∈ (allHashes k n).filter (fun H => hitCount (satSolutions n F) H == 1)`:
         - `vv3Sat n F H` is a **`3-CNF`** of linear size **`≤ F.length + k * (4 * n + 2)`**, AND
         - `vv3Sat n F H` is **UNIQUELY SATISFIABLE** (`UniquelySatisfiable (vvTotalVars n H) (vv3Sat n F H)`)! -/
theorem valiant_vazirani_3sat_isolation (n : Nat) (hn : 1 ≤ n) (F : CNF)
    (h3 : Is3CNF F) (hb : VarsBound n F) (hsat : ∃ α, evalCNF α F = true) :
    ∃ k : Nat, k ≤ n + 1 ∧
      (allHashes k n).length ≤ 8 * countUniqueHashes k n (satSolutions n F) ∧
      ∀ H ∈ allHashes k n, hitCount (satSolutions n F) H = 1 →
        Is3CNF (vv3Sat n F H) ∧
        (vv3Sat n F H).length ≤ F.length + k * (4 * n + 2) ∧
        UniquelySatisfiable (vvTotalVars n H) (vv3Sat n F H) := by
  -- Show `satSolutions n F` is nonempty!
  have hne : 1 ≤ (satSolutions n F).length := by
    rcases hsat with ⟨α, hα⟩
    have hagree : ∀ i, i < n → assignFromBits (extractFrom α 0 n) i = α i := by
      intro i hi
      have hgen : ∀ (s k j : Nat), j < k → (extractFrom α s k).getD j false = α (s + j) := by
        intro s k
        induction k generalizing s with
        | zero => intro j hj; omega
        | succ k ih =>
          intro j hj
          cases j with
          | zero => simp only [extractFrom, List.getD_cons_zero, Nat.add_zero]
          | succ j' =>
            simp only [extractFrom, List.getD_cons_succ]
            have h1 := ih (s + 1) j' (by omega)
            have heq : s + (j' + 1) = s + 1 + j' := by omega
            rw [heq]; exact h1
      simpa [assignFromBits] using hgen 0 n i hi
    have hmem : extractFrom α 0 n ∈ satSolutions n F := by
      rw [mem_satSolutions_iff]
      refine ⟨extractFrom_length α 0 n, ?_⟩
      rw [evalCNF_agree_varsBound n F hb _ α hagree]; exact hα
    cases hs : satSolutions n F with
    | nil => rw [hs] at hmem; cases hmem
    | cons _ _ => simp only [List.length_cons]; omega
  rcases valiant_vazirani_exists_k_isolation n hn (satSolutions n F) (satSolutions_nodup n F)
      (fun x hx => ((mem_satSolutions_iff n F x).mp hx).1) hne with ⟨k, hk_le, hbound⟩
  -- Helper: every `H ∈ allHashes k n` has length `k` and every row has length `n + 1`!
  have hmem_tuples : ∀ (m : Nat) (H : List (List Bool)),
      H ∈ allTuples m (allBits (n + 1)) → H.length = m ∧ ∀ r ∈ H, r.length = n + 1 := by
    intro m
    induction m with
    | zero =>
      intro H hH
      simp only [allTuples, List.mem_singleton] at hH
      subst hH; exact ⟨rfl, fun r hr => by cases hr⟩
    | succ m ih =>
      intro H hH
      simp only [allTuples, List.mem_flatten, List.mem_map] at hH
      rcases hH with ⟨L, ⟨r, hr, rfl⟩, hHL⟩
      rw [List.mem_map] at hHL
      rcases hHL with ⟨rs, hrs, rfl⟩
      rcases ih rs hrs with ⟨hlen_rs, hrows_rs⟩
      refine ⟨by simp only [List.length_cons, hlen_rs], fun r0 hr0 => ?_⟩
      simp only [List.mem_cons] at hr0
      rcases hr0 with rfl | hmr
      · exact (mem_allBits_iff (n + 1) r0).mp hr
      · exact hrows_rs r0 hmr
  refine ⟨k, hk_le, hbound, fun H hH huniq => ?_⟩
  rcases hmem_tuples k H hH with ⟨hH_len, hrows⟩
  refine ⟨vv3Sat_is3CNF n F H h3, ?_, hitCount_eq_one_implies_unique_sat n F hb H hrows huniq⟩
  have hcb := vv3Sat_clause_bound n F H hrows
  rw [hH_len] at hcb
  exact hcb

/-! ## Section 6: Theorem 4 — Kernel-Verified Concrete Witness (`sample_valiant_vazirani_verified`) -/

/-- Concrete `3-CNF` on `n = 2` variables encoding `x_0 ⊕ x_1 = true` (2 solutions: `[false, true]` and `[true, false]`). -/
def sampleXor2CNF : CNF :=
  [ [(0, true),  (1, true)],
    [(0, false), (1, false)] ]

/-- Concrete 1-row isolating hash `x_0 = true` (`b = true, a = [true, false]`), leaving `[true, false]` unique! -/
def sampleIsoHash : List (List Bool) :=
  [ [true, true, false] ]

/-- **Theorem 4 (`sample_valiant_vazirani_verified`):**
    Kernel-verified end-to-end concrete witness of Valiant–Vazirani Unique-3-SAT isolation:
    1. `satSolutions 2 sampleXor2CNF` has `2` solutions (`[false, true]`, `[true, false]`),
    2. For `k = 2` (`64` total hashes in `allHashes 2 2`), **EXACTLY `24 / 64` (`3/8 = 37.5% ≥ 1/8`!)**
       isolate `sampleXor2CNF` to a unique solution (`64 ≤ 8 * 24`),
    3. Concrete compiled `3-CNF` `vv3Sat 2 sampleXor2CNF sampleIsoHash` (`5` variables = `2 + 1*3`,
       `10` `3-clauses`) has **EXACTLY ONE** satisfying assignment across all `2^5 = 32` assignments! -/
theorem sample_valiant_vazirani_verified :
    (satSolutions 2 sampleXor2CNF).length = 2 ∧
    (allHashes 2 2).length = 64 ∧
    countUniqueHashes 2 2 (satSolutions 2 sampleXor2CNF) = 24 ∧
    (allHashes 2 2).length ≤ 8 * countUniqueHashes 2 2 (satSolutions 2 sampleXor2CNF) ∧
    ((allBits (vvTotalVars 2 sampleIsoHash)).filter
      (fun bits => evalCNF (assignFromBits bits) (vv3Sat 2 sampleXor2CNF sampleIsoHash))).length = 1 := by
  decide

end ValiantVaziraniUnique3Sat
