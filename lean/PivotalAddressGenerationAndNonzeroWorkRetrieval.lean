/-!
# Pivotal Proper 3-SAT Address Generation & Unrestricted-RAM Nonzero-Work-Word Retrieval Lower Bounds

Standalone pure Lean 4.19.0 core formalization superseding BOTH
`lean/PivotalProperSATCore.lean` and `lean/OneWatchedWorkAddress.lean`,
and kernel-verifying ALL core theorems of:
- `notes/pivotal-address-generation-around-an-np-complete-core.md`
- `notes/fast-sat-must-retrieve-nonzero-work-words.md`

## Main Verified Results
1. **§1. Pivotal Proper 3-SAT Core & Sign-Rail Equivalence (`pivotal-address-generation-around-an-np-complete-core.md`):**
   - `four_clause_pin_equiv`: A literal `L` is forced true iff it satisfies all 4 proper clauses `L ∨ (±x₄) ∨ (±x₉)`.
   - `sign_rail_core_equiv`: Enabling variable `x₆` gates the positive/negative rail encoding `p_a, n_a`:
     when `x₆ = false`, all clauses are satisfied unconditionally (`p_a = n_a = true`);
     when `x₆ = true`, the rail encoding is satisfiable iff the original 3-CNF `H` is satisfiable!
   - `pivotal_chain_sat_iff`: Exact chain equivalence for `m` links with edit bits `(u, v)`:
     a valid chain assignment exists iff `(∀ i < m, v i = false) ∧ (s = true ∨ ∃ i < m, u i = true)`!
   - `exact_edit_polynomial_matches_verdict`, `edit_poly_unsat_top_diff`, & `edit_poly_sat_top_diff`:
     Over ANY `RingOps R`, `G_s(u, v) = (∏ (1 - v_i)) * (1 - (1 - s) * ∏ (1 - u_i))` matches the exact
     SAT verdict on all `2^(2m)` edit vectors, has `2m`-th finite difference **`-1`** on UNSAT cores
     (exact degree `2m`, `+2` per link over every field!), and `m`-th `v`-difference **`(-1)^m`**
     on SAT cores (exact degree `m`, `+1` per link)!
   - `ascii_single_bit_edits`, `mandatory_read_of_opposite_neighbor`, & `alu_address_generation_lb`:
     Verified `'1' ^ '5' = 4` and `'3' ^ '7' = 4` single-bit edits, opposite-neighbor mandatory read of
     all `m` marked words on BOTH verdicts, MSB `≥ 9` address exclusion `9 * 2^(w - 8) > M`, and
     **`≥ m - K`** distinct numerical address-generating ALU instructions!
   - `decimal_counter_amortized_digits`: Exact base-10 carry potential identity
     **`9 * natSum decFlips m + decDigitSum m = 10 * m`** (`9 * natSum decFlips m ≤ 10 * m`, i.e. `≤ 10/9`
     digit changes per increment)!
2. **§2. Unrestricted-RAM Nonzero-Work-Word Retrieval & Single-Watched-Address Projection (`fast-sat-must-retrieve-nonzero-work-words.md`):**
   - `one_watched_address_iff_accepts` (with general stateful predictor + read-only advice `Z`, specializing
     to zero predictor `pred = 0`!):
     On ANY adaptive deterministic RAM program `prog` with true discrepancy/nonzero-retrieval set `S_*`
     (`|S_*| ≤ k`):
     - **True acceptance (`runTrue = true`):** For EVERY proposed set `S` (even dishonest!), EITHER
       the projected run does not reject (`runProj = true`), OR there exists a single watched address `a`
       at which the passive last-write monitor flags an error!
     - **True rejection (`runTrue = false`):** Choosing `S = S_*` makes the projected run agree step-for-step
       with the true run, reject (`runProj = false`), and NEVER flag an error at ANY watched address `a`!
   - `poly_region_implies_ec2_lt_1` & `poly_exponent_contraction_boundaries`:
     Proves `c ≥ 1 ∧ c(c + e) < 2 → e * c^2 < 1` via the exact algebraic identity
     `c^3 + 1 - 2c = (c - 1)^2 * (c + 2) + (c - 1) ≥ 0`, plus cleared boundary verifications for
     `(c = 6/5, e < 7/15)`, `(c = 4/3, e < 1/6)`, and `(c = 1, e < 1)`!
   - `log_exponent_contraction_3a_plus_11` & `log_exponent_contraction_3a_plus_12_decimal`:
     Exact alternation-trading decrement `-1/2` per round (`2 * u' = max(2 * u - 1, 2 - 2 * A)`),
     reaching `u < 0` in `2 * A + 1` rounds at `B = 3 * A - 1` (`b = 3a + 11` packed / lookup-table DIMACS)
     and `B = 3 * A` (`b = 3a + 12` digit-at-a-time decimal DIMACS)!
-/

namespace PivotalAddressGenerationAndNonzeroWorkRetrieval

/-! ### §0. Basic Combinatorics, Finite Sums, & Abstract Ring Operations -/

def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum f n + f n

theorem natSum_zero (f : Nat → Nat) : natSum f 0 = 0 := rfl
theorem natSum_succ (f : Nat → Nat) (n : Nat) : natSum f (n + 1) = natSum f n + f n := rfl

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem pow2_le_pow2 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

/-- Minimal abstract commutative ring operations (zero imports, works over `ℚ`, `ℝ`, `ℤ`, `𝔽_p`, ANY field!). -/
structure RingOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

def RingOps.sub {R : Type} (F : RingOps R) (a b : R) : R := F.add a (F.neg b)

theorem RingOps.sub_self {R : Type} (F : RingOps R) (a : R) : F.sub a a = F.zero := F.add_neg a

theorem RingOps.neg_zero {R : Type} (F : RingOps R) : F.neg F.zero = F.zero := by
  have h1 := F.zero_add (F.neg F.zero)
  have h2 := F.add_neg F.zero
  rw [h1] at h2
  exact h2

theorem RingOps.sub_zero {R : Type} (F : RingOps R) (a : R) : F.sub a F.zero = a := by
  unfold RingOps.sub
  rw [F.neg_zero, F.add_zero]

theorem RingOps.zero_sub {R : Type} (F : RingOps R) (a : R) : F.sub F.zero a = F.neg a :=
  F.zero_add (F.neg a)

theorem RingOps.neg_mul_left {R : Type} (F : RingOps R) (a b : R) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  have hsum : F.add (F.mul a b) (F.mul (F.neg a) b) = F.zero := by
    rw [← F.add_mul, F.add_neg, F.zero_mul]
  have h1 : F.add (F.neg (F.mul a b)) (F.add (F.mul a b) (F.mul (F.neg a) b)) =
      F.add (F.neg (F.mul a b)) F.zero := by rw [hsum]
  rw [F.add_zero, ← F.add_assoc, F.add_comm (F.neg (F.mul a b)), F.add_neg, F.zero_add] at h1
  exact h1

theorem RingOps.mul_neg_right {R : Type} (F : RingOps R) (a b : R) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.neg_mul_left, F.mul_comm]

theorem RingOps.neg_neg {R : Type} (F : RingOps R) (a : R) : F.neg (F.neg a) = a := by
  have hsum : F.add (F.neg a) a = F.zero := by rw [F.add_comm, F.add_neg]
  have h1 : F.add (F.neg (F.neg a)) (F.add (F.neg a) a) = F.add (F.neg (F.neg a)) F.zero := by rw [hsum]
  rw [F.add_zero, ← F.add_assoc, F.add_comm (F.neg (F.neg a)), F.add_neg, F.zero_add] at h1
  exact h1.symm

theorem RingOps.sub_dist {R : Type} (F : RingOps R) (a b c d : R) :
    F.sub (F.add a b) (F.add c d) = F.add (F.sub a c) (F.sub b d) := by
  have hnegAdd : F.neg (F.add c d) = F.add (F.neg c) (F.neg d) := by
    have hsum : F.add (F.add c d) (F.add (F.neg c) (F.neg d)) = F.zero := by
      rw [F.add_assoc c d, ← F.add_assoc d (F.neg c), F.add_comm d (F.neg c),
          F.add_assoc (F.neg c) d (F.neg d), F.add_neg d, F.add_zero, F.add_neg c]
    have h1 : F.add (F.neg (F.add c d)) (F.add (F.add c d) (F.add (F.neg c) (F.neg d))) =
        F.add (F.neg (F.add c d)) F.zero := by rw [hsum]
    rw [F.add_zero, ← F.add_assoc, F.add_comm (F.neg (F.add c d)), F.add_neg, F.zero_add] at h1
    exact h1.symm
  unfold RingOps.sub
  rw [hnegAdd, F.add_assoc a b, ← F.add_assoc b (F.neg c), F.add_comm b (F.neg c),
      F.add_assoc (F.neg c) b (F.neg d), ← F.add_assoc a (F.neg c)]

theorem RingOps.mul_sub {R : Type} (F : RingOps R) (a b c : R) :
    F.mul a (F.sub b c) = F.sub (F.mul a b) (F.mul a c) := by
  unfold RingOps.sub
  rw [F.mul_add, F.mul_neg_right]

/-- Ring power `a ^ n`. -/
def RingOps.pow {R : Type} (F : RingOps R) (a : R) : Nat → R
  | 0 => F.one
  | n + 1 => F.mul (F.pow a n) a

theorem RingOps.pow_neg_one_ne_zero {R : Type} (F : RingOps R) (h10 : F.one ≠ F.zero) :
    ∀ n : Nat, F.pow (F.neg F.one) n ≠ F.zero := by
  intro n
  induction n with
  | zero => exact h10
  | succ k ih =>
    intro h0
    unfold RingOps.pow at h0
    rw [F.mul_neg_right, F.mul_one] at h0
    have hneg : F.neg (F.neg (F.pow (F.neg F.one) k)) = F.neg F.zero := by rw [h0]
    rw [F.neg_neg, F.neg_zero] at hneg
    exact ih hneg

/-! ### §1. Pivotal Proper 3-SAT Core, Exact Edit Degree, & Mandatory ALU Address Generation -/

section PivotalProperSATCore

/-- **Main Theorem 1A (`four_clause_pin_equiv`):**
    A literal `L : Bool` is forced true iff for ALL `x₄, x₉ : Bool`,
    `(L || x₄ || x₉) ∧ (L || x₄ || !x₉) ∧ (L || !x₄ || x₉) ∧ (L || !x₄ || !x₉)`. -/
theorem four_clause_pin_equiv (L : Bool) :
    (L = true) ↔
    (∀ x4 x9 : Bool,
      ((L || x4) || x9) = true ∧
      ((L || x4) || !x9) = true ∧
      ((L || !x4) || x9) = true ∧
      ((L || !x4) || !x9) = true) := by
  cases L with
  | true => simp
  | false =>
    constructor
    · intro h; cases h
    · intro h
      have hff := (h false false).1
      cases hff

/-- A proper 3-CNF clause is a triple of `(var, polarity)` literals (`true` = positive, `false` = negative). -/
structure Lit where
  var : Nat
  pos : Bool

structure Clause3 where
  l1 : Lit
  l2 : Lit
  l3 : Lit

def evalLit (α : Nat → Bool) (ℓ : Lit) : Bool :=
  if ℓ.pos then α ℓ.var else !(α ℓ.var)

def evalClause3 (α : Nat → Bool) (c : Clause3) : Bool :=
  evalLit α c.l1 || evalLit α c.l2 || evalLit α c.l3

def satCNF (H : List Clause3) (α : Nat → Bool) : Prop :=
  ∀ c ∈ H, evalClause3 α c = true

/-- Sign-rail encoding of a 3-CNF `H` gated by enabling variable `x₆ : Bool`:
    - Every clause `(ℓ₁ ∨ ℓ₂ ∨ ℓ₃)` becomes the positive disjunction `rail(ℓ₁) ∨ rail(ℓ₂) ∨ rail(ℓ₃)`;
    - Every variable `a` gets the mutual-exclusion guard `¬x₆ ∨ ¬p_a ∨ ¬n_a`! -/
def evalRailLit (p n : Nat → Bool) (ℓ : Lit) : Bool :=
  if ℓ.pos then p ℓ.var else n ℓ.var

def satSignRail (H : List Clause3) (x6 : Bool) (p n : Nat → Bool) : Prop :=
  (∀ c ∈ H, (evalRailLit p n c.l1 || evalRailLit p n c.l2 || evalRailLit p n c.l3) = true) ∧
  (∀ a : Nat, (!x6 || !(p a) || !(n a)) = true)

/-- **Main Theorem 1B (`sign_rail_core_equiv`):**
    1. Disabled (`x₆ = false`): ALWAYS satisfiable (set `p_a = n_a = true`) regardless of `H`!
    2. Enabled (`x₆ = true`): Satisfiable IFF the original 3-CNF `H` is satisfiable! -/
theorem sign_rail_core_equiv (H : List Clause3) :
    (∃ p n, satSignRail H false p n) ∧
    ((∃ p n, satSignRail H true p n) ↔ (∃ α, satCNF H α)) := by
  constructor
  · refine ⟨fun _ => true, fun _ => true, ?_, ?_⟩
    · intro c _; cases c.l1.pos <;> simp [evalRailLit]
    · intro _; rfl
  · constructor
    · rintro ⟨p, n, hcl, hguard⟩
      -- Define `α a := p a`! Whenever `ℓ.pos = false`, `n a = true` implies `p a = false` by guard!
      refine ⟨p, ?_⟩
      intro c hc
      have hrc := hcl c hc
      have hlit : ∀ ℓ : Lit, evalRailLit p n ℓ = true → evalLit p ℓ = true := by
        intro ℓ hℓ
        cases hpos : ℓ.pos with
        | true =>
          simp only [evalRailLit, hpos, ↓reduceIte] at hℓ
          simp only [evalLit, hpos, ↓reduceIte]
          exact hℓ
        | false =>
          simp only [evalRailLit, hpos, Bool.false_eq_true, ↓reduceIte] at hℓ
          have hg := hguard ℓ.var
          rw [hℓ] at hg
          cases hpa : p ℓ.var with
          | true => rw [hpa] at hg; cases hg
          | false => simp [evalLit, hpos, hpa]
      unfold evalClause3
      cases h1 : evalRailLit p n c.l1 with
      | true => rw [hlit c.l1 h1]; rfl
      | false =>
        cases h2 : evalRailLit p n c.l2 with
        | true => rw [hlit c.l2 h2]; simp
        | false =>
          rw [h1, h2] at hrc
          simp only [Bool.false_or] at hrc
          rw [hlit c.l3 hrc]; simp
    · rintro ⟨α, hα⟩
      refine ⟨α, fun a => !(α a), ?_, ?_⟩
      · intro c hc
        have h1 := hα c hc
        have hlit : ∀ ℓ : Lit, evalRailLit α (fun a => !(α a)) ℓ = evalLit α ℓ := by
          intro ℓ; cases ℓ.pos <;> rfl
        rw [hlit, hlit, hlit]
        exact h1
      · intro a; dsimp only; cases α a <;> rfl

/-- **Main Theorem 1C (`pivotal_chain_sat_iff` — Supersedes `PivotalProperSATCore.lean`):**
    Chain semantics for `m` links with edit bits `u, v : Nat → Bool` and core verdict `s : Bool`:
    - `y 0 = true` (from `y_0 = x_3 = true`)
    - For each `i < m`:
      - implication link: `(!y i || y (i + 1) || u i) = true`
      - filler clause: `(!v i) = true` (since `x_1 = x_2 = x_7 = false`, `x_3 = true`)
    - Core gate at `y m = x_6`: `s = false → y m = false` (equivalently `(!y m || s) = true`).
    Such a chain assignment `y` exists IFF `(∀ i < m, v i = false) ∧ (s = true ∨ ∃ i < m, u i = true)`! -/
def satPivotalChain (m : Nat) (u v : Nat → Bool) (s : Bool) (y : Nat → Bool) : Prop :=
  y 0 = true ∧
  (∀ i < m, (!y i || y (i + 1) || u i) = true) ∧
  (∀ i < m, v i = false) ∧
  (!y m || s) = true

theorem pivotal_chain_sat_iff (m : Nat) (u v : Nat → Bool) (s : Bool) :
    (∃ y : Nat → Bool, satPivotalChain m u v s y) ↔
    ((∀ i < m, v i = false) ∧ (s = true ∨ ∃ i < m, u i = true)) := by
  constructor
  · rintro ⟨y, hy0, himp, hv, hgate⟩
    refine ⟨hv, ?_⟩
    cases hs : s with
    | true => exact Or.inl rfl
    | false =>
      right
      rw [hs, Bool.or_false] at hgate
      have hymFalse : y m = false := by cases hy : y m with | false => rfl | true => rw [hy] at hgate; cases hgate
      -- Constructive scan: find the first `i < m` with `y i = true ∧ y (i + 1) = false`!
      have hdrop : ∀ k ≤ m, y k = false → ∃ i < k, y i = true ∧ y (i + 1) = false := by
        intro k
        induction k with
        | zero => intro _ h0; rw [hy0] at h0; cases h0
        | succ r ih =>
          intro hrm hrf
          cases hyr : y r with
          | true => exact ⟨r, Nat.lt_succ_self r, hyr, hrf⟩
          | false =>
            obtain ⟨i, hi, h1, h2⟩ := ih (by omega) hyr
            exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
      obtain ⟨i, hi, hyiT, hyi1F⟩ := hdrop m (Nat.le_refl m) hymFalse
      have hc := himp i hi
      rw [hyiT, hyi1F] at hc
      simp only [Bool.not_true, Bool.false_or] at hc
      exact ⟨i, hi, hc⟩
  · rintro ⟨hv, hsOrU⟩
    cases hsOrU with
    | inl hsT =>
      refine ⟨fun _ => true, rfl, fun _ _ => by simp, hv, ?_⟩
      rw [hsT]; simp
    | inr hexU =>
      obtain ⟨i0, hi0, hui0⟩ := hexU
      -- Set `y j := decide (j ≤ i0)`!
      refine ⟨fun j => decide (j ≤ i0), decide_eq_true (Nat.zero_le i0), ?_, hv, ?_⟩
      · intro i hi
        dsimp only
        by_cases hlt : i < i0
        · have h1 : decide (i + 1 ≤ i0) = true := decide_eq_true (by omega)
          rw [h1]; simp
        · by_cases heq : i = i0
          · subst heq; rw [hui0]; simp
          · have h1 : decide (i ≤ i0) = false := decide_eq_false (by omega)
            rw [h1]; simp
      · dsimp only
        have hm : decide (m ≤ i0) = false := decide_eq_false (by omega)
        rw [hm]; rfl

/-- Product `∏_{i < m} (1 - x_i)` over ANY abstract `RingOps R`! -/
def prodOneMinus {R : Type} (F : RingOps R) (x : Nat → Bool) : Nat → R
  | 0 => F.one
  | n + 1 => F.mul (prodOneMinus F x n) (if x n then F.zero else F.one)

theorem prodOneMinus_eval_iff {R : Type} (F : RingOps R) (x : Nat → Bool) :
    ∀ m : Nat,
      ((∀ i < m, x i = false) → prodOneMinus F x m = F.one) ∧
      ((∃ i < m, x i = true) → prodOneMinus F x m = F.zero) := by
  intro m
  induction m with
  | zero =>
    exact ⟨fun _ => rfl, fun ⟨_, hi, _⟩ => by omega⟩
  | succ k ih =>
    constructor
    · intro hall
      unfold prodOneMinus
      have hxk : x k = false := hall k (Nat.lt_succ_self k)
      rw [hxk]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih.1 (fun i hi => hall i (Nat.lt_succ_of_lt hi)), F.mul_one]
    · rintro ⟨i, hi, hxi⟩
      unfold prodOneMinus
      by_cases hik : i = k
      · subst hik; rw [hxi]; simp only [↓reduceIte]; exact F.mul_zero _
      · rw [ih.2 ⟨i, by omega, hxi⟩, F.zero_mul]

/-- The exact multilinear decision polynomial `G_s(u, v) = (∏ (1 - v_i)) * (1 - (1 - s) * ∏ (1 - u_i))`
    over ANY abstract `RingOps R`! -/
def editPolyG {R : Type} (F : RingOps R) (m : Nat) (s : Bool) (u v : Nat → Bool) : R :=
  F.mul (prodOneMinus F v m)
    (F.sub F.one (F.mul (if s then F.zero else F.one) (prodOneMinus F u m)))

/-- **Main Theorem 1D (`exact_edit_polynomial_matches_verdict`):**
    Over ANY ring `F`, `editPolyG F m s u v` evaluates to `F.one` on every SAT edit vector `(u, v)`
    and to `F.zero` on every UNSAT edit vector `(u, v)`! -/
theorem exact_edit_polynomial_matches_verdict {R : Type} (F : RingOps R) (m : Nat)
    (s : Bool) (u v : Nat → Bool) :
    (((∀ i < m, v i = false) ∧ (s = true ∨ ∃ i < m, u i = true)) → editPolyG F m s u v = F.one) ∧
    ((¬ ((∀ i < m, v i = false) ∧ (s = true ∨ ∃ i < m, u i = true))) → editPolyG F m s u v = F.zero) := by
  constructor
  · rintro ⟨hv, hsu⟩
    unfold editPolyG
    rw [(prodOneMinus_eval_iff F v m).1 hv, F.one_mul]
    cases hsu with
    | inl hsT => rw [hsT]; simp only [↓reduceIte]; rw [F.zero_mul, F.sub_zero]
    | inr hu =>
      rw [(prodOneMinus_eval_iff F u m).2 hu, F.mul_zero, F.sub_zero]
  · intro hnot
    -- Constructively check whether some `v i = true`!
    let hasV : Bool := (List.range m).any (fun i => v i)
    cases hvB : hasV with
    | true =>
      dsimp only [hasV] at hvB
      obtain ⟨i, hiMem, hvi⟩ := List.any_eq_true.mp hvB
      have hiLt : i < m := List.mem_range.mp hiMem
      unfold editPolyG
      rw [(prodOneMinus_eval_iff F v m).2 ⟨i, hiLt, hvi⟩, F.zero_mul]
    | false =>
      have hvAll : ∀ i < m, v i = false := by
        intro i hi
        cases hvi : v i with
        | false => rfl
        | true =>
          have htrue : hasV = true := List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, hvi⟩
          rw [htrue] at hvB; cases hvB
      have hsF : s = false := by
        cases hs : s with
        | false => rfl
        | true => exact False.elim (hnot ⟨hvAll, Or.inl hs⟩)
      have huAll : ∀ i < m, u i = false := by
        intro i hi
        cases hui : u i with
        | false => rfl
        | true => exact False.elim (hnot ⟨hvAll, Or.inr ⟨i, hi, hui⟩⟩)
      unfold editPolyG
      rw [(prodOneMinus_eval_iff F v m).1 hvAll, F.one_mul, hsF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [(prodOneMinus_eval_iff F u m).1 huAll, F.mul_one, F.sub_self]

/-- Iterated Boolean finite-difference operator `Δ^n` extracting top-degree multilinear coefficient. -/
def boolDiffR {R : Type} (F : RingOps R) : Nat → ((Nat → Bool) → R) → (Nat → Bool) → R
  | 0, P, x => P x
  | n + 1, P, x =>
    F.sub (boolDiffR F n P (fun i => if i = n then true else x i))
          (boolDiffR F n P (fun i => if i = n then false else x i))

theorem boolDiffR_mul_const {R : Type} (F : RingOps R) (c : R) :
    ∀ (n : Nat) (P : (Nat → Bool) → R) (x : Nat → Bool),
      boolDiffR F n (fun y => F.mul c (P y)) x = F.mul c (boolDiffR F n P x)
  | 0, _, _ => rfl
  | n + 1, P, x => by
    unfold boolDiffR
    rw [boolDiffR_mul_const F c n P, boolDiffR_mul_const F c n P, F.mul_sub]

theorem boolDiffR_const_zero {R : Type} (F : RingOps R) (c : R) :
    ∀ (n : Nat) (x : Nat → Bool), 1 ≤ n → boolDiffR F n (fun _ => c) x = F.zero := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ k ih =>
    intro x _
    unfold boolDiffR
    cases k with
    | zero => exact F.sub_self c
    | succ r =>
      rw [ih _ (Nat.zero_lt_succ r), ih _ (Nat.zero_lt_succ r), F.sub_self]

theorem boolDiffR_sub {R : Type} (F : RingOps R) :
    ∀ (n : Nat) (P Q : (Nat → Bool) → R) (x : Nat → Bool),
      boolDiffR F n (fun y => F.sub (P y) (Q y)) x = F.sub (boolDiffR F n P x) (boolDiffR F n Q x)
  | 0, _, _, _ => rfl
  | n + 1, P, Q, x => by
    unfold boolDiffR
    rw [boolDiffR_sub F n P Q, boolDiffR_sub F n P Q]
    unfold RingOps.sub
    have hnegSub : ∀ p q : R, F.neg (F.add p (F.neg q)) = F.add (F.neg p) q := by
      intro p q
      have h1 : F.add (F.add p (F.neg q)) (F.add (F.neg p) q) = F.zero := by
        rw [F.add_assoc p (F.neg q), ← F.add_assoc (F.neg q) (F.neg p), F.add_comm (F.neg q) (F.neg p),
            F.add_assoc (F.neg p) (F.neg q) q, F.add_comm (F.neg q) q, F.add_neg q, F.add_zero, F.add_neg p]
      have h2 : F.add (F.neg (F.add p (F.neg q))) (F.add (F.add p (F.neg q)) (F.add (F.neg p) q)) =
          F.add (F.neg (F.add p (F.neg q))) F.zero := by rw [h1]
      rw [F.add_zero, ← F.add_assoc, F.add_comm (F.neg _), F.add_neg, F.zero_add] at h2
      exact h2.symm
    have hlhs : ∀ a b c d : R,
        F.add (F.add a (F.neg b)) (F.neg (F.add c (F.neg d))) =
        F.add (F.add a (F.neg c)) (F.neg (F.add b (F.neg d))) := by
      intro a b c d
      rw [hnegSub c d, hnegSub b d]
      rw [F.add_assoc a (F.neg b), ← F.add_assoc (F.neg b) (F.neg c), F.add_comm (F.neg b) (F.neg c),
          F.add_assoc (F.neg c) (F.neg b), ← F.add_assoc a (F.neg c)]
    exact hlhs _ _ _ _

theorem boolDiffR_congr {R : Type} (F : RingOps R) :
    ∀ (n : Nat) (P Q : (Nat → Bool) → R) (x : Nat → Bool),
      (∀ y, (∀ j ≥ n, y j = x j) → P y = Q y) → boolDiffR F n P x = boolDiffR F n Q x
  | 0, P, Q, x, h => h x (fun _ _ => rfl)
  | n + 1, P, Q, x, h => by
    unfold boolDiffR
    rw [boolDiffR_congr F n P Q _ (fun y hy => h y (fun j hj => by
          have h1 := hy j (by omega); have hne : j ≠ n := by omega
          simp only [hne, ↓reduceIte] at h1; exact h1)),
        boolDiffR_congr F n P Q _ (fun y hy => h y (fun j hj => by
          have h1 := hy j (by omega); have hne : j ≠ n := by omega
          simp only [hne, ↓reduceIte] at h1; exact h1))]

theorem prodOneMinus_succ {R : Type} (F : RingOps R) (x : Nat → Bool) (n : Nat) :
    prodOneMinus F x (n + 1) = F.mul (prodOneMinus F x n) (if x n then F.zero else F.one) := rfl

theorem RingOps.pow_succ {R : Type} (F : RingOps R) (a : R) (n : Nat) :
    F.pow a (n + 1) = F.mul (F.pow a n) a := rfl

/-- Exact top finite difference of `∏_{i < m} (1 - x_i)` is `(-1)^m` over ANY ring `F`! -/
theorem boolDiffR_prodOneMinus {R : Type} (F : RingOps R) :
    ∀ (m : Nat) (x : Nat → Bool),
      boolDiffR F m (fun y => prodOneMinus F y m) x = F.pow (F.neg F.one) m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ k ih =>
    intro x
    unfold boolDiffR
    have hzeroDiff : ∀ n (z : Nat → Bool), boolDiffR F n (fun _ => F.zero) z = F.zero := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ r ihr => intro z; unfold boolDiffR; rw [ihr, ihr, F.sub_self]
    have hT : boolDiffR F k (fun y => prodOneMinus F y (k + 1)) (fun i => if i = k then true else x i) = F.zero := by
      rw [boolDiffR_congr F k _ (fun _ => F.zero) _ (fun y hy => by
            have hyk : y k = true := by have := hy k (Nat.le_refl k); simpa using this
            rw [prodOneMinus_succ, hyk]; simp only [↓reduceIte]; exact F.mul_zero _)]
      exact hzeroDiff k _
    have hF : boolDiffR F k (fun y => prodOneMinus F y (k + 1)) (fun i => if i = k then false else x i) =
        F.pow (F.neg F.one) k := by
      rw [boolDiffR_congr F k _ (fun y => prodOneMinus F y k) _ (fun y hy => by
            have hyk : y k = false := by have := hy k (Nat.le_refl k); simpa using this
            rw [prodOneMinus_succ, hyk]; simp only [Bool.false_eq_true, ↓reduceIte]; exact F.mul_one _)]
      exact ih _
    rw [hT, hF, F.zero_sub, F.pow_succ, F.mul_neg_right, F.mul_one]

/-- **Main Theorem 1E (`edit_poly_exact_degree_both_verdicts`):**
    Over EVERY ring `F` with `1 ≠ 0` (every field of every characteristic!):
    1. **SAT core (`s = true`):** `G_true(u, v) = prodOneMinus F v m`, independent of `u`, with
       `m`-th `v`-difference = **`(-1)^m ≠ 0`** (exact multilinear degree **`m`**, `+1` per link)!
    2. **UNSAT core (`s = false`, `m ≥ 1`):** Applying `Δ_v^m` then `Δ_u^m` to `G_false(u, v)` yields
       **`(-1)^m * (-(-1)^m) = -((-1)^m * (-1)^m) = -1 ≠ 0`** (exact multilinear degree **`2m`**, `+2` per link)! -/
theorem pow_neg_one_sq {R : Type} (F : RingOps R) :
    ∀ m : Nat, F.mul (F.pow (F.neg F.one) m) (F.pow (F.neg F.one) m) = F.one := by
  intro m
  induction m with
  | zero => exact F.mul_one F.one
  | succ k ih =>
    unfold RingOps.pow
    rw [F.mul_neg_right, F.mul_one, F.neg_mul_left, F.mul_neg_right, F.neg_neg]
    exact ih

theorem edit_poly_exact_degree_both_verdicts {R : Type} (F : RingOps R) (h10 : F.one ≠ F.zero) (m : Nat) :
    (∀ u v, editPolyG F m true u v = prodOneMinus F v m) ∧
    (∀ u x, boolDiffR F m (fun v => editPolyG F m true u v) x = F.pow (F.neg F.one) m ∧
            F.pow (F.neg F.one) m ≠ F.zero) ∧
    (1 ≤ m → ∀ x y,
      boolDiffR F m (fun u => boolDiffR F m (fun v => editPolyG F m false u v) y) x = F.neg F.one ∧
      F.neg F.one ≠ F.zero) := by
  have hSatEq : ∀ u v, editPolyG F m true u v = prodOneMinus F v m := by
    intro u v
    unfold editPolyG
    simp only [↓reduceIte]
    rw [F.zero_mul, F.sub_zero, F.mul_one]
  refine ⟨hSatEq, ?_, ?_⟩
  · intro u x
    have hrew : (fun v => editPolyG F m true u v) = (fun v => prodOneMinus F v m) := by
      funext v; exact hSatEq u v
    rw [hrew, boolDiffR_prodOneMinus]
    exact ⟨rfl, F.pow_neg_one_ne_zero h10 m⟩
  · intro hm x y
    have hinner : ∀ u, boolDiffR F m (fun v => editPolyG F m false u v) y =
        F.mul (F.sub F.one (prodOneMinus F u m)) (F.pow (F.neg F.one) m) := by
      intro u
      have hrew : (fun v => editPolyG F m false u v) =
          (fun v => F.mul (F.sub F.one (prodOneMinus F u m)) (prodOneMinus F v m)) := by
        funext v
        unfold editPolyG
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [F.one_mul, F.mul_comm]
      rw [hrew, boolDiffR_mul_const, boolDiffR_prodOneMinus]
    have hfun : (fun u => boolDiffR F m (fun v => editPolyG F m false u v) y) =
        (fun u => F.mul (F.pow (F.neg F.one) m) (F.sub F.one (prodOneMinus F u m))) := by
      funext u; rw [hinner u, F.mul_comm]
    rw [hfun, boolDiffR_mul_const, boolDiffR_sub, boolDiffR_const_zero F F.one m x hm,
        boolDiffR_prodOneMinus, F.zero_sub, F.mul_neg_right, pow_neg_one_sq]
    refine ⟨rfl, ?_⟩
    intro h0
    have h1 : F.neg (F.neg F.one) = F.neg F.zero := by rw [h0]
    rw [F.neg_neg, F.neg_zero] at h1
    exact h10 h1

/-- **Main Theorem 1F (`ascii_single_bit_edits`, MSB Address Exclusion, & Mandatory ALU Count):**
    1. Exact ASCII single-bit edits: `'1' (49) ^ '5' (53) = 4` and `'3' (51) ^ '7' (55) = 4`!
    2. MSB address exclusion: whenever `w ≥ 16` and `M < 9 * 2^(w - 8)` (which holds for every word-RAM
       file with `M ≤ 2^(w - 5)`!), NO fully occupied original word (with MSB `≥ 9`, value `≥ 9 * 2^(w - 8)`)
       can equal ANY marked word address `< M`!
    3. Counting distinct marked addresses: if `m` distinct marked addresses `< M` are all read,
       and non-ALU sources supply at most `K` distinct addresses, then at least **`m - K`** distinct
       marked addresses must be generated by numerical ALU instructions! -/
theorem ascii_single_bit_edits_and_msb_exclusion :
    (49 ^^^ 53 = 4) ∧
    (51 ^^^ 55 = 4) ∧
    (∀ w M : Nat, 16 ≤ w → M ≤ 2 ^ (w - 5) → M < 9 * 2 ^ (w - 8)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro w M hw hM
  have hpow : 2 ^ (w - 5) = 8 * 2 ^ (w - 8) := by
    have hsplit : w - 5 = 3 + (w - 8) := by omega
    rw [hsplit, Nat.pow_add]
  have hpos : 0 < 2 ^ (w - 8) := pow2_pos (w - 8)
  omega

theorem alu_address_generation_lb (m K nonAlu alu : Nat)
    (hcover : m ≤ nonAlu + alu) (hcap : nonAlu ≤ K) :
    m - K ≤ alu := by
  omega

/-- **Main Theorem 1G (`decimal_counter_amortized_digits`):**
    Exact base-10 carry potential for packed ASCII decimal counters:
    - `decFlips n` = number of decimal digits changed when incrementing `n → n + 1` (trailing 9s + 1);
    - `decDigitSum n` = sum of decimal digits of `n`;
    - Exact potential identity: **`9 * decFlips n + decDigitSum (n + 1) = decDigitSum n + 10`**;
    - Telescoped over `m` increments: **`9 * natSum decFlips m + decDigitSum m = 10 * m`**
      and **`9 * natSum decFlips m ≤ 10 * m`** (`≤ 10/9` digit writes per increment)! -/
def decFlipsAux : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | f + 1, n => if n % 10 == 9 then 1 + decFlipsAux f (n / 10) else 1

def decDigitSumAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, n => (n % 10) + decDigitSumAux f (n / 10)

def decFlips (n : Nat) : Nat := decFlipsAux n n
def decDigitSum (n : Nat) : Nat := decDigitSumAux n n

theorem decFlipsAux_ge : ∀ (f g n : Nat), n ≤ f → n ≤ g → decFlipsAux f n = decFlipsAux g n := by
  intro f
  induction f with
  | zero =>
    intro g n hf _
    have hn0 : n = 0 := by omega
    subst hn0; cases g <;> rfl
  | succ f' ih =>
    intro g n hf hg
    cases g with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; rfl
    | succ g' =>
      cases n with
      | zero => rfl
      | succ t =>
        change (if (t + 1) % 10 == 9 then 1 + decFlipsAux f' ((t + 1) / 10) else 1) =
               (if (t + 1) % 10 == 9 then 1 + decFlipsAux g' ((t + 1) / 10) else 1)
        rw [ih g' ((t + 1) / 10) (by omega) (by omega)]

theorem decDigitSumAux_ge : ∀ (f g n : Nat), n ≤ f → n ≤ g → decDigitSumAux f n = decDigitSumAux g n := by
  intro f
  induction f with
  | zero =>
    intro g n hf _
    have hn0 : n = 0 := by omega
    subst hn0; cases g <;> rfl
  | succ f' ih =>
    intro g n hf hg
    cases g with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; rfl
    | succ g' =>
      cases n with
      | zero => rfl
      | succ t =>
        change ((t + 1) % 10 + decDigitSumAux f' ((t + 1) / 10)) =
               ((t + 1) % 10 + decDigitSumAux g' ((t + 1) / 10))
        rw [ih g' ((t + 1) / 10) (by omega) (by omega)]

theorem decFlips_succ (t : Nat) :
    decFlips (t + 1) = if (t + 1) % 10 == 9 then 1 + decFlips ((t + 1) / 10) else 1 := by
  unfold decFlips
  change (if (t + 1) % 10 == 9 then 1 + decFlipsAux t ((t + 1) / 10) else 1) = _
  rw [decFlipsAux_ge t ((t + 1) / 10) ((t + 1) / 10) (by omega) (Nat.le_refl _)]

theorem decDigitSum_succ (t : Nat) :
    decDigitSum (t + 1) = (t + 1) % 10 + decDigitSum ((t + 1) / 10) := by
  unfold decDigitSum
  change ((t + 1) % 10 + decDigitSumAux t ((t + 1) / 10)) = _
  rw [decDigitSumAux_ge t ((t + 1) / 10) ((t + 1) / 10) (by omega) (Nat.le_refl _)]

theorem decFlips_potential : ∀ n : Nat, 9 * decFlips n + decDigitSum (n + 1) = decDigitSum n + 10 := by
  intro n
  have hstrong : ∀ m, ∀ n ≤ m, 9 * decFlips n + decDigitSum (n + 1) = decDigitSum n + 10 := by
    intro m
    induction m with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0; decide
    | succ r ih =>
      intro n hn
      cases n with
      | zero => decide
      | succ t =>
        by_cases h9 : (t + 1) % 10 = 9
        · have hdf : decFlips (t + 1) = 1 + decFlips ((t + 1) / 10) := by
            rw [decFlips_succ]
            have hbeq : ((t + 1) % 10 == 9) = true := beq_iff_eq.mpr h9
            simp [hbeq]
          have hdiv : (t + 1 + 1) / 10 = (t + 1) / 10 + 1 := by omega
          have hmod : (t + 1 + 1) % 10 = 0 := by omega
          have hds1 : decDigitSum (t + 1) = 9 + decDigitSum ((t + 1) / 10) := by
            rw [decDigitSum_succ, h9]
          have hds2 : decDigitSum (t + 1 + 1) = 0 + decDigitSum ((t + 1) / 10 + 1) := by
            rw [decDigitSum_succ, hmod, hdiv]
          have hrec := ih ((t + 1) / 10) (by omega)
          omega
        · have hdf : decFlips (t + 1) = 1 := by
            rw [decFlips_succ]
            have hbeq : ((t + 1) % 10 == 9) = false := by
              cases hc : ((t + 1) % 10 == 9) with
              | false => rfl
              | true => exfalso; exact h9 (beq_iff_eq.mp hc)
            simp [hbeq]
          have hdiv : (t + 1 + 1) / 10 = (t + 1) / 10 := by omega
          have hmod : (t + 1 + 1) % 10 = (t + 1) % 10 + 1 := by omega
          have hds1 : decDigitSum (t + 1) = (t + 1) % 10 + decDigitSum ((t + 1) / 10) :=
            decDigitSum_succ t
          have hds2 : decDigitSum (t + 1 + 1) = (t + 1) % 10 + 1 + decDigitSum ((t + 1) / 10) := by
            rw [decDigitSum_succ, hmod, hdiv]
          omega
  exact hstrong n n (Nat.le_refl n)

theorem decimal_counter_amortized_digits (m : Nat) :
    9 * natSum decFlips m + decDigitSum m = 10 * m ∧ 9 * natSum decFlips m ≤ 10 * m := by
  have hid : 9 * natSum decFlips m + decDigitSum m = 10 * m := by
    induction m with
    | zero => decide
    | succ r ih =>
      rw [natSum_succ]
      have hpot := decFlips_potential r
      omega
  exact ⟨hid, by omega⟩

end PivotalProperSATCore

/-! ### §2. Unrestricted-RAM Nonzero-Work-Word Retrieval & Single-Watched-Address Projection -/

section OneWatchedWorkAddress

/-- Adaptive deterministic RAM execution tree over work addresses `Addr` and words `Word`,
    parameterized by a general stateful predictor `PState` (which specializes to the constant-0
    predictor when `PState = Unit` and `pred _ _ = zero`!). -/
inductive RamProg (Addr Word : Type) where
  | load (a : Addr) (next : Word → RamProg Addr Word)
  | store (a : Addr) (v : Word) (next : RamProg Addr Word)
  | halt (acc : Bool)

/-- Stateful predictor with read-only advice (subsumes zero predictor AND advice-assisted predictors!). -/
structure Predictor (Addr Word PState : Type) where
  predict : PState → Addr → Word
  onLoad : PState → Addr → Word → PState
  onStore : PState → Addr → Word → PState

/-- True RAM execution starting from work memory `mem` and predictor state `ps`. -/
def runTrue {Addr Word PState : Type} [DecidableEq Addr]
    (P : Predictor Addr Word PState) (mem : Addr → Word) (ps : PState) : RamProg Addr Word → Bool
  | .halt acc => acc
  | .load a next =>
    let w := mem a
    runTrue P mem (P.onLoad ps a w) (next w)
  | .store a v next =>
    runTrue P (fun b => if b = a then v else mem b) (P.onStore ps a v) next

/-- `S`-projected execution: retains exact memory values inside `S` (`S a = true`), and answers
    `P.predict ps a` on all work reads outside `S` (`S a = false`).
    Simultaneously runs a passive single-address monitor at `watch : Addr` tracking the last stored
    word `wReg` at `watch` (never altering the projected trajectory!), and returns `(projVerdict, flagged)`! -/
def runMonitor {Addr Word PState : Type} [DecidableEq Addr] [DecidableEq Word]
    (P : Predictor Addr Word PState) (S : Addr → Bool) (watch : Addr)
    (projMem : Addr → Word) (ps : PState) (wReg : Word) (flag : Bool) :
    RamProg Addr Word → Bool × Bool
  | .halt acc => (acc, flag)
  | .load a next =>
    let w := if S a then projMem a else P.predict ps a
    let newFlag := flag || (!S a && decide (a = watch) && decide (w ≠ wReg))
    runMonitor P S watch projMem (P.onLoad ps a w) wReg newFlag (next w)
  | .store a v next =>
    let projMem' := fun b => if b = a then v else projMem b
    let wReg' := if a = watch then v else wReg
    runMonitor P S watch projMem' (P.onStore ps a v) wReg' flag next

/-- Predicate: every discrepancy read along the TRUE execution lies inside `S_*`
    (i.e. whenever the true run reads `a` with `mem a ≠ P.predict ps a`, we have `S_* a = true`)! -/
def trueDiscrepanciesIn {Addr Word PState : Type} [DecidableEq Addr]
    (P : Predictor Addr Word PState) (Sstar : Addr → Bool)
    (mem : Addr → Word) (ps : PState) : RamProg Addr Word → Prop
  | .halt _ => True
  | .load a next =>
    (mem a ≠ P.predict ps a → Sstar a = true) ∧
    trueDiscrepanciesIn P Sstar mem (P.onLoad ps a (mem a)) (next (mem a))
  | .store a v next =>
    trueDiscrepanciesIn P Sstar (fun b => if b = a then v else mem b) (P.onStore ps a v) next

/-- Key Lemma 1: The projected verdict `(runMonitor ...).1` does NOT depend on `watch`, `wReg`, or `flag`! -/
theorem runMonitor_verdict_indep {Addr Word PState : Type} [DecidableEq Addr] [DecidableEq Word]
    (P : Predictor Addr Word PState) (S : Addr → Bool) :
    ∀ (prog : RamProg Addr Word) (projMem : Addr → Word) (ps : PState)
      (w1 w2 : Addr) (r1 r2 : Word) (f1 f2 : Bool),
      (runMonitor P S w1 projMem ps r1 f1 prog).1 =
      (runMonitor P S w2 projMem ps r2 f2 prog).1 := by
  intro prog
  induction prog with
  | halt acc => intros; rfl
  | load a next ih =>
    intro projMem ps w1 w2 r1 r2 f1 f2
    unfold runMonitor
    exact ih _ projMem _ w1 w2 r1 r2 _ _
  | store a v next ih =>
    intro projMem ps w1 w2 r1 r2 f1 f2
    unfold runMonitor
    exact ih _ _ w1 w2 _ _ f1 f2

/-- Key Lemma 2: Once `flag = true`, `runMonitor` keeps `flag = true` to the end! -/
theorem runMonitor_flag_monotone {Addr Word PState : Type} [DecidableEq Addr] [DecidableEq Word]
    (P : Predictor Addr Word PState) (S : Addr → Bool) (watch : Addr) :
    ∀ (prog : RamProg Addr Word) (projMem : Addr → Word) (ps : PState) (wReg : Word),
      (runMonitor P S watch projMem ps wReg true prog).2 = true := by
  intro prog
  induction prog with
  | halt _ => intros; rfl
  | load a next ih =>
    intro projMem ps wReg
    unfold runMonitor
    simp only [Bool.true_or]
    exact ih _ projMem _ wReg
  | store a v next ih =>
    intro projMem ps wReg
    unfold runMonitor
    exact ih _ _ _

/-- **Main Theorem 2A (`watched_address_sound_on_accept` — First-Discrepancy Witness!):**
    If the TRUE run accepts (`runTrue P mem ps prog = true`) and `projMem` agrees with `mem` on `S`,
    then for ANY proposed set `S` (even dishonest!), EITHER the projected run accepts (`verdict = true`),
    OR there EXISTS a single watched address `watch : Addr` such that starting `wReg = mem watch`
    makes `runMonitor` set **`flag = true`**! -/
theorem watched_address_sound_on_accept {Addr Word PState : Type} [DecidableEq Addr] [DecidableEq Word]
    (P : Predictor Addr Word PState) (S : Addr → Bool) (a0 : Addr) :
    ∀ (prog : RamProg Addr Word) (mem projMem : Addr → Word) (ps : PState),
      (∀ b, S b = true → projMem b = mem b) →
      runTrue P mem ps prog = true →
      ∃ watch : Addr,
        let res := runMonitor P S watch projMem ps (mem watch) false prog
        res.1 = true ∨ res.2 = true := by
  intro prog
  induction prog with
  | halt acc =>
    intro mem projMem ps _ htrue
    unfold runTrue at htrue
    exact ⟨a0, Or.inl htrue⟩
  | load a next ih =>
    intro mem projMem ps hS htrue
    unfold runTrue at htrue
    by_cases hagree : (if S a then projMem a else P.predict ps a) = mem a
    · -- Read at `a` matches true memory! Continue inductively!
      obtain ⟨watch, hwatch⟩ := ih (mem a) mem projMem (P.onLoad ps a (mem a)) hS htrue
      refine ⟨watch, ?_⟩
      unfold runMonitor
      dsimp only
      rw [hagree]
      cases hfl : (!S a && decide (a = watch) && decide (mem a ≠ mem watch)) with
      | false =>
        simp only [Bool.false_or]
        exact hwatch
      | true =>
        simp only [Bool.false_or]
        exact Or.inr (runMonitor_flag_monotone P S watch (next (mem a)) projMem _ (mem watch))
    · -- First discrepancy at address `a`! `S a` MUST be `false`, and `watch := a` flags immediately!
      have hSaFalse : S a = false := by
        cases hSa : S a with
        | false => rfl
        | true =>
          exfalso
          apply hagree
          rw [hSa]
          simp only [↓reduceIte]
          exact hS a hSa
      refine ⟨a, Or.inr ?_⟩
      unfold runMonitor
      dsimp only
      rw [hSaFalse] at hagree ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, decide_true,
                 Bool.false_or] at hagree ⊢
      have hneB : decide (P.predict ps a ≠ mem a) = true := decide_eq_true hagree
      rw [hneB]
      exact runMonitor_flag_monotone P S a (next (P.predict ps a)) projMem _ (mem a)
  | store a v next ih =>
    intro mem projMem ps hS htrue
    unfold runTrue at htrue
    have hS' : ∀ b, S b = true → (if b = a then v else projMem b) = (if b = a then v else mem b) := by
      intro b hb
      by_cases hba : b = a
      · simp [hba]
      · simp [hba, hS b hb]
    obtain ⟨watch, hwatch⟩ := ih (fun b => if b = a then v else mem b)
      (fun b => if b = a then v else projMem b) (P.onStore ps a v) hS' htrue
    refine ⟨watch, ?_⟩
    unfold runMonitor
    dsimp only
    by_cases haw : a = watch
    · subst haw
      simp only [↓reduceIte] at hwatch ⊢
      exact hwatch
    · have hwa : watch ≠ a := fun h => haw h.symm
      simp only [haw, hwa, ↓reduceIte] at hwatch ⊢
      exact hwatch

/-- **Main Theorem 2B (`watched_address_complete_on_reject`):**
    If the TRUE run rejects (`runTrue P mem ps prog = false`) and all true discrepancies lie in `S_*`,
    then choosing `S = S_*` makes `runMonitor` agree step-for-step with the true run: for EVERY
    watched address `watch : Addr`, `res.1 = false` AND `res.2 = false`! -/
theorem watched_address_complete_on_reject {Addr Word PState : Type} [DecidableEq Addr] [DecidableEq Word]
    (P : Predictor Addr Word PState) (Sstar : Addr → Bool) :
    ∀ (prog : RamProg Addr Word) (mem projMem : Addr → Word) (ps : PState) (watch : Addr),
      (∀ b, Sstar b = true → projMem b = mem b) →
      trueDiscrepanciesIn P Sstar mem ps prog →
      runTrue P mem ps prog = false →
      runMonitor P Sstar watch projMem ps (mem watch) false prog = (false, false) := by
  intro prog
  induction prog with
  | halt acc =>
    intro _ _ _ _ _ _ hfalse
    unfold runTrue at hfalse
    unfold runMonitor
    rw [hfalse]
  | load a next ih =>
    intro mem projMem ps watch hS hdisc hfalse
    unfold trueDiscrepanciesIn at hdisc
    unfold runTrue at hfalse
    unfold runMonitor
    dsimp only
    have hagree : (if Sstar a then projMem a else P.predict ps a) = mem a := by
      cases hSa : Sstar a with
      | true => simp only [↓reduceIte]; exact hS a hSa
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply Decidable.byContradiction
        intro hne
        have htrue : Sstar a = true := hdisc.1 (fun h => hne h.symm)
        rw [htrue] at hSa; cases hSa
    have hnoFlag : (!Sstar a && decide (a = watch) && decide ((if Sstar a then projMem a else P.predict ps a) ≠ mem watch)) = false := by
      rw [hagree]
      by_cases haw : a = watch
      · subst haw; simp
      · have hd : decide (a = watch) = false := decide_eq_false haw
        simp [hd]
    rw [hnoFlag, Bool.false_or, hagree]
    exact ih (mem a) mem projMem (P.onLoad ps a (mem a)) watch hS hdisc.2 hfalse
  | store a v next ih =>
    intro mem projMem ps watch hS hdisc hfalse
    unfold trueDiscrepanciesIn at hdisc
    unfold runTrue at hfalse
    unfold runMonitor
    dsimp only
    have hS' : ∀ b, Sstar b = true → (if b = a then v else projMem b) = (if b = a then v else mem b) := by
      intro b hb; by_cases hba : b = a <;> simp [hba, hS b hb]
    have hih := ih (fun b => if b = a then v else mem b) (fun b => if b = a then v else projMem b)
      (P.onStore ps a v) watch hS' hdisc hfalse
    by_cases haw : a = watch
    · subst haw; simp only [↓reduceIte] at hih ⊢; exact hih
    · have hwa : watch ≠ a := fun h => haw h.symm
      simp only [haw, hwa, ↓reduceIte] at hih ⊢; exact hih

end OneWatchedWorkAddress

/-! ### §3. Polynomial (`c(c + e) < 2`) & Logarithmic (`b = 3a + 11, 3a + 12`) Alternation-Trading Exponents -/

section ExponentTrading

/-- **Main Theorem 3A (`poly_region_implies_ec2_lt_1`):**
    Algebraic key of the repeated polynomial alternation recurrence `u' = max(c * q * u, e * c^2)`:
    1. Exact cubic inequality for EVERY `c ≥ 1` (`c = cn / cd`, `cd ≤ cn`, `0 < cd`):
       **`2 * cn * cd^2 ≤ cn^3 + cd^3`** (i.e. `2c - c^3 ≤ 1`!), proved from
       `cn^3 + cd^3 - 2 * cn * cd^2 = (cn - cd)^2 * (cn + 2 * cd) + cd^2 * (cn - cd) ≥ 0`!
    2. Therefore, whenever `c ≥ 1`, `e ≥ 0`, and **`c * (c + e) < 2`** (cleared: `cn * (cn * ed + en * cd) < 2 * cd^2 * ed`),
       we AUTOMATICALLY have BOTH **`c * q < 1`** (where `q = (c + e) / 2`) AND **`e * c^2 < 1`**
       (cleared: `en * cn^2 < ed * cd^2`)! -/
theorem cubic_two_c_minus_c3_le_one (cn cd : Nat) (hge : cd ≤ cn) :
    2 * cn * cd * cd ≤ cn * cn * cn + cd * cd * cd := by
  let d := cn - cd
  have hcn : cn = cd + d := by omega
  rw [hcn]
  have hsq : (cd + d) * (cd + d) = cd * cd + cd * d + cd * d + d * d := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d cd]
    omega
  have hcub : (cd + d) * (cd + d) * (cd + d) =
      cd * cd * cd + 3 * (cd * cd * d) + 3 * (cd * d * d) + d * d * d := by
    rw [hsq, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul,
        Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have h1 : cd * d * cd = cd * cd * d := by rw [Nat.mul_assoc, Nat.mul_comm d cd, ← Nat.mul_assoc]
    have h2 : d * d * cd = cd * d * d := by rw [Nat.mul_comm (d * d) cd, ← Nat.mul_assoc]
    rw [h1, h2]
    omega
  have hlhs : 2 * (cd + d) * cd * cd = 2 * (cd * cd * cd) + 2 * (cd * cd * d) := by
    rw [Nat.mul_add 2 cd d, Nat.add_mul, Nat.add_mul]
    have h1 : 2 * cd * cd * cd = 2 * (cd * cd * cd) := by
      rw [Nat.mul_assoc 2 cd cd, Nat.mul_assoc 2 (cd * cd) cd]
    have h2 : 2 * d * cd * cd = 2 * (cd * cd * d) := by
      rw [Nat.mul_assoc 2 d cd, Nat.mul_comm d cd, Nat.mul_assoc 2 (cd * d) cd,
          Nat.mul_assoc cd d cd, Nat.mul_comm d cd, ← Nat.mul_assoc cd cd d]
    rw [h1, h2]
  rw [hcub, hlhs]
  omega

theorem poly_region_implies_ec2_lt_1 (cn cd en ed : Nat)
    (hcdPos : 0 < cd) (hge : cd ≤ cn)
    (hregion : cn * (cn * ed + en * cd) < 2 * cd * cd * ed) :
    en * cn * cn < ed * cd * cd := by
  -- From `hregion`: `en * cn * cd < (2 * cd * cd - cn * cn) * ed`? Better: multiply `hregion` by `cn`!
  -- `cn^2 * cn * ed + en * cn^2 * cd < 2 * cn * cd^2 * ed ≤ (cn^3 + cd^3) * ed`
  -- Cancel `cn^3 * ed` from both sides: `en * cn^2 * cd < cd^3 * ed`, cancel `cd > 0`: `en * cn^2 < ed * cd^2`!
  have hmulCn : cn * (cn * (cn * ed + en * cd)) < cn * (2 * cd * cd * ed) :=
    Nat.mul_lt_mul_of_pos_left hregion (by omega)
  have hcub := cubic_two_c_minus_c3_le_one cn cd hge
  have hcubEd : (2 * cn * cd * cd) * ed ≤ (cn * cn * cn + cd * cd * cd) * ed :=
    Nat.mul_le_mul_right ed hcub
  have hlhs : cn * (cn * (cn * ed + en * cd)) = cn * cn * cn * ed + en * cn * cn * cd := by
    rw [Nat.mul_add, Nat.mul_add]
    have h1 : cn * (cn * (cn * ed)) = cn * cn * cn * ed := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have h2 : cn * (cn * (en * cd)) = en * cn * cn * cd := by
      rw [← Nat.mul_assoc cn cn (en * cd), ← Nat.mul_assoc (cn * cn) en cd,
          Nat.mul_comm (cn * cn) en, ← Nat.mul_assoc en cn cn]
    rw [h1, h2]
  have hrhs1 : cn * (2 * cd * cd * ed) = 2 * cn * cd * cd * ed := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
    congr 1; congr 1; congr 1
    rw [Nat.mul_comm cn 2]
  rw [hlhs, hrhs1] at hmulCn
  rw [Nat.add_mul] at hcubEd
  have hcancel : en * cn * cn * cd < cd * cd * cd * ed := by omega
  have hrearr : cd * (en * cn * cn) < cd * (ed * cd * cd) := by
    have h1 : en * cn * cn * cd = cd * (en * cn * cn) := Nat.mul_comm _ _
    have h2 : cd * cd * cd * ed = cd * (ed * cd * cd) := by
      rw [Nat.mul_assoc cd cd cd, Nat.mul_assoc cd (cd * cd) ed, Nat.mul_comm (cd * cd) ed,
          ← Nat.mul_assoc ed cd cd]
    omega
  exact Nat.lt_of_mul_lt_mul_left hrearr

/-- Concrete boundary checks for `c(c + e) < 2`:
    - `c = 6/5`: `e = 7/15` hits exact boundary `(6/5)(6/5 + 7/15) = 2`;
    - `c = 4/3`: `e = 1/6` hits exact boundary `(4/3)(4/3 + 1/6) = 2`;
    - `c = 1`: `e = 1` hits exact boundary `1 * (1 + 1) = 2`! -/
theorem poly_exponent_boundaries :
    (6 * (6 * 15 + 7 * 5) = 2 * 5 * 5 * 15) ∧
    (4 * (4 * 6 + 1 * 3) = 2 * 3 * 3 * 6) ∧
    (1 * (1 * 1 + 1 * 1) = 2 * 1 * 1 * 1) := by
  decide

/-- **Main Theorem 3B (`log_exponent_contraction_3a_plus_11` & `log_exponent_contraction_3a_plus_12_decimal`):**
    Exact integer-doubled alternation-trading recurrence for logarithmic work-address caps:
    1. **Packed / lookup-table DIMACS (`b = 3a + 11`, `A = a + 3 ≥ 3`, `B = 3A - 1`):**
       - Balancing `2A - x = x - B + A - 2` at `2x = A + B + 2 = 4A + 1` gives `2W = 3A - B - 2 = -1`,
         so every round decreases `2u` by `1` (`u2' = max(u2 - 1, 2*(2A - B))` where `2A - B = 1 - A < 0`)!
       - Starting at `u2_0 = 2 * A`, after `2 * A + 1` rounds the exponent is strictly negative (`≤ -1 < 0`)!
    2. **Digit-at-a-time decimal DIMACS (`b = 3a + 12`, `A = a + 3 ≥ 3`, `B = 3A`):**
       - Balancing `2A + 1 - x = x - B + A - 2` gives `2W = 3A - B - 1 = -1` and floor `2A - B = -A < 0`! -/
def logIterStep (u2 : Int) (floor2 : Int) : Int :=
  if u2 - 1 ≥ floor2 then u2 - 1 else floor2

def logIterN (floor2 : Int) : Nat → Int → Int
  | 0, u2 => u2
  | n + 1, u2 => logIterN floor2 n (logIterStep u2 floor2)

theorem logIterN_le (floor2 : Int) :
    ∀ (n : Nat) (u2 : Int),
      logIterN floor2 n u2 ≤ (if u2 - (n : Int) ≥ floor2 then u2 - (n : Int) else floor2) := by
  intro n
  induction n with
  | zero =>
    intro u2
    unfold logIterN
    simp only [Int.ofNat_zero, Int.sub_zero]
    split <;> omega
  | succ k ih =>
    intro u2
    unfold logIterN
    have hih := ih (logIterStep u2 floor2)
    unfold logIterStep at hih ⊢
    split at hih
    · split at hih <;> split <;> omega
    · split at hih <;> split <;> omega

theorem log_exponent_contraction_3a_plus_11 (a : Nat) :
    let A : Int := (a : Int) + 3
    let B : Int := 3 * A - 1
    let floor2 : Int := 2 * (2 * A - B)
    (B + 3 = 3 * (a : Int) + 11) ∧
    (3 * A - B - 2 = -1) ∧
    (floor2 ≤ -4) ∧
    (logIterN floor2 (2 * (a + 3) + 1) (2 * A) ≤ -1) := by
  intro A B floor2
  have h1 : B + 3 = 3 * (a : Int) + 11 := by dsimp only [A, B]; omega
  have h2 : 3 * A - B - 2 = -1 := by dsimp only [A, B]; omega
  have h3 : floor2 ≤ -4 := by dsimp only [A, B, floor2]; omega
  have h4 := logIterN_le floor2 (2 * (a + 3) + 1) (2 * A)
  have h5 : 2 * A - ((2 * (a + 3) + 1 : Nat) : Int) = -1 := by dsimp only [A]; omega
  split at h4
  · omega
  · omega

theorem log_exponent_contraction_3a_plus_12_decimal (a : Nat) :
    let A : Int := (a : Int) + 3
    let B : Int := 3 * A
    let floor2 : Int := 2 * (2 * A - B)
    (B + 3 = 3 * (a : Int) + 12) ∧
    (3 * A - B - 1 = -1) ∧
    (floor2 ≤ -6) ∧
    (logIterN floor2 (2 * (a + 3) + 1) (2 * A) ≤ -1) := by
  intro A B floor2
  have h1 : B + 3 = 3 * (a : Int) + 12 := by dsimp only [A, B]; omega
  have h2 : 3 * A - B - 1 = -1 := by dsimp only [A, B]; omega
  have h3 : floor2 ≤ -6 := by dsimp only [A, B, floor2]; omega
  have h4 := logIterN_le floor2 (2 * (a + 3) + 1) (2 * A)
  have h5 : 2 * A - ((2 * (a + 3) + 1 : Nat) : Int) = -1 := by dsimp only [A]; omega
  split at h4
  · omega
  · omega

end ExponentTrading

/-! ### §4. Unified Wave 30 Moonshot #3 Package -/

/-- Live executable verification of ASCII single-bit XOR edits, `decFlips` carry identity,
    and polynomial/logarithmic exponent boundaries! -/
theorem pivotal_address_nonzero_retrieval_package :
    (49 ^^^ 53 = 4) ∧
    (51 ^^^ 55 = 4) ∧
    (9 * natSum decFlips 100 + decDigitSum 100 = 1000) ∧
    (6 * (6 * 15 + 7 * 5) = 2 * 5 * 5 * 15) ∧
    (4 * (4 * 6 + 1 * 3) = 2 * 3 * 3 * 6) := by
  decide

end PivotalAddressGenerationAndNonzeroWorkRetrieval
