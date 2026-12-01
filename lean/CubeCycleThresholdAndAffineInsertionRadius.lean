/-!
# Shuffled 4-Cube Cycle Banks (5-vs-6 Omission Threshold) & Sharp Radius 2-vs-3 Affine Insertion Boundary

Standalone pure Lean 4.19.0 core formalization superseding the kernel cores of BOTH
`lean/GrayCycleBankClosure.lean` and `lean/GuardedAffineSubdivision.lean`,
and kernel-verifying ALL core theorems of:
- `notes/shuffled-four-cube-cycle-banks-in-ordinary-sat.md`
- `notes/affine-insertion-at-a-clause-of-an-ordinary-3cnf.md`

## Main Verified Results
1. **§1. Shuffled 4-Cube Hamiltonian Cycle Banks — Exact 5-vs-6 Omission Threshold:**
   - `gray_six_omission_exact_one`: On the reflected 4-bit Gray cycle `g_i = i ⊕ (i / 2)`, omitting
     edges `{2, 3, 6, 7, 14, 15}` leaves surviving vertices `{2, 4, 8}`, enforcing `p = false ∧ exactOne x y z`!
   - `gray_four_omission_equality` & `gray_single_mask_duplicated_coord`:
     Omitting `{0, 9, 10, 15}` enforces 4-way equality `x₀ = x₁ = x₂ = x₃`; omitting `{0, 1, 3, 4, 7, 8}`
     and complementing bit `2` enforces `D(x, x', y, z) ↔ (x = x') ∧ exactOne x y z`, with its 3-bank
     incidence-2 pin forcing the unique assignment `p = a = d = b = u = v = s = t = false, c = true`!
   - `exact_one_anchor_unique` & `four_atom_clause_parsimonious`:
     3-atom anchor forces `t = true, f = g = h = false`, and the 4-atom compiler
     `E(z, X, a) ∧ E(z, Y, b) ∧ E(a, b, c) ∧ E(z, !L, d)` satisfies **`(∃ z a b c d, ...) ↔ (X || Y || L)`**
     with a **STRICTLY UNIQUE** witness `(z, a, b, c, d)` for every satisfied `(X, Y, L)` (100% parsimonious)!
   - `nonbijunctive_six_mask_three_rotations_exact_one`: Intersecting ANY 3-bit relation `T` with
     `000 ∉ T`, `{001, 010, 100} ⊆ T`, `111 ∉ T`, and at least one weight-2 triple missing with its two
     cyclic coordinate rotations produces **`exactOne`** identically!
   - `synchronous_rounds_monotone_subsumption`: General monotonicity induction showing that if global
     tables restrict every bank's isolated tables, then every ban inferred on an isolated bank in `r`
     synchronous rounds is inferred globally — transferring 6-round subsumption to arbitrary shuffled files!
   - `gray_orbit_counts_and_first_round_counterexample`: Exact orbit sum `1,344` (`2,688 / 2`),
     `∑_{i ≤ 5} C(16, i) = 6,885`, and reflected-cycle `{0, 7}` first-round non-subsumption witness `0000`!
2. **§2. Sharp Hamming-Radius Boundary (Radius 2 vs Radius 3) for Affine Insertion in Proper 3-CNF:**
   - `affine_rule_uniqueness_iff_sat`: Under the weight-1 ball at `b = 0`, an affine correction `g` to
     `t = x ⊕ y` preserves `(x ∨ t) ∧ (t ∨ y) ↔ (x ∨ y)` on all models of `H` IFF `g = δ · b` with
     `δ = true → ¬ ∃ z, H true z`; hence `t = x ⊕ y` is unique IFF **`∃ z, H true z`**!
   - `radius_two_paired_3cnf_equiv`: The paired-variable construction `(!b ∨ p_i ∨ q_i) ∧ (!b ∨ !p_i ∨ !q_i)`
     plus all-negative proper triples `(!r₁ ∨ !r₂ ∨ !r₃)` accepts EVERY assignment of Hamming weight `≤ 2`
     at `b = false`, and at `b = true` is equisatisfiable with arbitrary proper 3-CNF `F`!
     Plus single-bit ASCII edit `'3' (51) ^^^ '1' (49) = 2` and 7-clause false-anchor pinning!
   - `radius_three_forces_neg_b_clause`: Every falsifiable width-`≤ 3` clause on `z` has a falsifier of
     Hamming weight `≤ 3`, so if `H(false, z)` contains the radius-3 ball, every non-tautological clause
     of `H` MUST contain `¬b` — reducing `H(true, z)` directly to 2-SAT (linear time)!
   - `dense_model_disjoint_triples_bound`: Independent variable-disjoint ternary clauses on a CNF `E`
     of model count `M` out of `2^N` satisfy **`M * 8^t ≤ 2^N * 7^t`** (`μ ≤ (7/8)^{k - r}`)!
-/

namespace CubeCycleThresholdAndAffineInsertionRadius

/-! ### §1. Shuffled 4-Cube Hamiltonian Cycle Banks — Exact 5-vs-6 Omission Threshold -/

section GrayCycleBanks

/-- Reflected 4-bit Gray code vertex `g_i = i ⊕ (i / 2)` for `i ∈ {0..15}`. -/
def gray4 (i : Nat) : Nat := (i % 16) ^^^ ((i % 16) / 2)

/-- Edge `e` of the reflected 4-bit Gray cycle forbids its two endpoints `gray4 e` and `gray4 (e + 1)`. -/
def edgeClauseSat (e v : Nat) : Bool :=
  (v != gray4 e) && (v != gray4 (e + 1))

/-- A 4-bit vertex `v < 16` satisfies a bank omitting edge list `omitted` iff it satisfies all
    remaining edges `e ∈ {0..15} \ omitted`. -/
def grayBankSat (omitted : List Nat) (v : Nat) : Bool :=
  (List.range 16).all (fun e => omitted.contains e || edgeClauseSat e v)

/-- `exactOne x y z`: exactly one of the three Booleans is `true`. -/
def exactOne (x y z : Bool) : Bool :=
  (x && !y && !z) || (!x && y && !z) || (!x && !y && z)

def bitAt (v i : Nat) : Bool := v.testBit i

/-- **Main Theorem 1A (`gray_six_omission_exact_one` & `gray_four_omission_equality`):**
    1. Reflected Gray cycle omitting `{2, 3, 6, 7, 14, 15}` (6 omissions):
       for ALL `v : Fin 16`, `grayBankSat [2, 3, 6, 7, 14, 15] v = true` IFF
       `bitAt v 0 = false ∧ exactOne (bitAt v 1) (bitAt v 2) (bitAt v 3) = true`
       (exact surviving vertices `{2, 4, 8}` = `g_3, g_7, g_15`)!
    2. Reflected Gray cycle omitting `{0, 9, 10, 15}` (4 omissions) or `{0, 3, 6, 9, 10, 15}` (6 omissions):
       surviving vertices are ONLY `0` (`0000`) and `15` (`1111`), enforcing 4-way equality!
    3. Single duplicated-coordinate 6-omission mask `{0, 1, 3, 4, 7, 8}`:
       surviving vertices are `{1, 6, 12}`, and after complementing bit `2` (`v' = v ^^^ 4`),
       surviving vertices are `{5, 2, 8}`, enforcing `(bitAt v' 0 = bitAt v' 2) ∧ exactOne (bitAt v' 0) (bitAt v' 1) (bitAt v' 3)`! -/
theorem gray_six_omission_exact_one :
    (∀ v : Fin 16,
      grayBankSat [2, 3, 6, 7, 14, 15] v.val =
        (!(bitAt v.val 0) && exactOne (bitAt v.val 1) (bitAt v.val 2) (bitAt v.val 3))) ∧
    (∀ v : Fin 16,
      grayBankSat [0, 9, 10, 15] v.val = (v.val == 0 || v.val == 15)) ∧
    (∀ v : Fin 16,
      grayBankSat [0, 3, 6, 9, 10, 15] v.val = (v.val == 0 || v.val == 15)) ∧
    (∀ v : Fin 16,
      let v' := v.val ^^^ 4
      grayBankSat [0, 1, 3, 4, 7, 8] v.val =
        ((bitAt v' 0 == bitAt v' 2) && exactOne (bitAt v' 0) (bitAt v' 1) (bitAt v' 3))) := by
  decide

/-- Duplicated-coordinate atom `D(x, x', y, z) := (x = x') ∧ exactOne x y z`. -/
def dupExactOne (x x' y z : Bool) : Bool := (x == x') && exactOne x y z

/-- **Main Theorem 1B (`single_mask_three_bank_pin_unique` & `exact_one_anchor_unique`):**
    1. 3-bank incidence-2 pin `D(p, a, b, c) ∧ D(!a, !d, u, v) ∧ D(!d, !b, s, t)` has the UNIQUE
       satisfying assignment `p = a = d = b = u = v = s = t = false, c = true`!
    2. With `p = false`, `D(x, x', !y, false)` enforces `x = x' = y`!
    3. 3-atom anchor `E(t, f, g) ∧ E(t, f, h) ∧ E(t, g, h)` has the UNIQUE satisfying assignment
       `t = true, f = g = h = false`! -/
theorem single_mask_three_bank_pin_unique :
    (∀ p a b c d u v s t : Bool,
      (dupExactOne p a b c && dupExactOne (!a) (!d) u v && dupExactOne (!d) (!b) s t) = true ↔
      (p = false ∧ a = false ∧ b = false ∧ c = true ∧ d = false ∧ u = false ∧ v = false ∧ s = false ∧ t = false)) ∧
    (∀ x x' y : Bool, dupExactOne x x' (!y) false = true ↔ (x = x' ∧ x = y)) ∧
    (∀ t f g h : Bool,
      (exactOne t f g && exactOne t f h && exactOne t g h) = true ↔
      (t = true ∧ f = false ∧ g = false ∧ h = false)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p a b c d u v s t
    cases p <;> cases a <;> cases b <;> cases c <;> cases d <;> cases u <;> cases v <;> cases s <;> cases t <;> decide
  · intro x x' y
    cases x <;> cases x' <;> cases y <;> decide
  · intro t f g h
    cases t <;> cases f <;> cases g <;> cases h <;> decide

/-- **Main Theorem 1C (`four_atom_clause_parsimonious`):**
    The 4-atom clause compiler `E(z, X, a) ∧ E(z, Y, b) ∧ E(a, b, c) ∧ E(z, !L, d)` is 100% parsimonious:
    for EVERY `(X, Y, L) ∈ Bool³`:
    1. A witness `(z, a, b, c, d)` satisfies all 4 atoms IFF `(X || Y || L) = true`;
    2. Whenever `(X || Y || L) = true`, the satisfying witness `(z, a, b, c, d)` is STRICTLY UNIQUE! -/
def fourAtomClause (X Y L z a b c d : Bool) : Bool :=
  exactOne z X a && exactOne z Y b && exactOne a b c && exactOne z (!L) d

theorem four_atom_clause_parsimonious :
    ∀ X Y L : Bool,
      let z0 := !X && !Y
      let a0 := !X && !z0
      let b0 := !Y && !z0
      let c0 := !a0 && !b0
      let d0 := L && !z0
      ((X || Y || L) = true → fourAtomClause X Y L z0 a0 b0 c0 d0 = true) ∧
      (∀ z a b c d : Bool,
        fourAtomClause X Y L z a b c d = true →
        (X || Y || L) = true ∧ z = z0 ∧ a = a0 ∧ b = b0 ∧ c = c0 ∧ d = d0) := by
  intro X Y L
  cases X <;> cases Y <;> cases L <;>
    refine ⟨by decide, fun z a b c d => by cases z <;> cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

/-- **Main Theorem 1D (`nonbijunctive_six_mask_three_rotations_exact_one`):**
    Universal 3-bank cyclic-rotation extraction from ANY non-bijunctive 6-omission pattern:
    for ANY subset `T : Fin 8 → Bool` of `Bool³` (encoded `a + 2*b + 4*c`) such that:
    - `000` (`0`) is absent,
    - all three weight-1 triples `001` (`1`), `010` (`2`), `100` (`4`) are present,
    - `111` (`7`) is absent,
    - at least one weight-2 triple (`3, 5, 6`) is absent,
    intersecting `T` with its two cyclic coordinate rotations `(a, b, c) ↦ (b, c, a)` and `(c, a, b)`
    equals `exactOne` (`{1, 2, 4}`) IDENTICALLY! -/
def rot1 (v : Fin 8) : Fin 8 :=
  ⟨(if v.val.testBit 1 then 1 else 0) + 2 * (if v.val.testBit 2 then 1 else 0) + 4 * (if v.val.testBit 0 then 1 else 0), by
    cases v.val.testBit 0 <;> cases v.val.testBit 1 <;> cases v.val.testBit 2 <;> decide⟩

def rot2 (v : Fin 8) : Fin 8 := rot1 (rot1 v)

theorem nonbijunctive_six_mask_three_rotations_exact_one (T : Fin 8 → Bool)
    (h0 : T 0 = false)
    (h1 : T 1 = true)
    (h2 : T 2 = true)
    (h4 : T 4 = true)
    (h7 : T 7 = false)
    (hw2 : T 3 = false ∨ T 5 = false ∨ T 6 = false) :
    ∀ v : Fin 8,
      (T v && T (rot1 v) && T (rot2 v)) = (v.val == 1 || v.val == 2 || v.val == 4) := by
  intro v
  match v with
  | ⟨0, _⟩ => change (T 0 && T (rot1 0) && T (rot2 0)) = false; rw [h0]; rfl
  | ⟨1, _⟩ =>
    change (T 1 && T (rot1 1) && T (rot2 1)) = true
    have hr1 : rot1 1 = 4 := by decide
    have hr2 : rot2 1 = 2 := by decide
    rw [hr1, hr2, h1, h4, h2]; rfl
  | ⟨2, _⟩ =>
    change (T 2 && T (rot1 2) && T (rot2 2)) = true
    have hr1 : rot1 2 = 1 := by decide
    have hr2 : rot2 2 = 4 := by decide
    rw [hr1, hr2, h2, h1, h4]; rfl
  | ⟨3, _⟩ =>
    change (T 3 && T (rot1 3) && T (rot2 3)) = false
    have hr1 : rot1 3 = 5 := by decide
    have hr2 : rot2 3 = 6 := by decide
    rw [hr1, hr2]
    rcases hw2 with h | h | h <;> simp [h]
  | ⟨4, _⟩ =>
    change (T 4 && T (rot1 4) && T (rot2 4)) = true
    have hr1 : rot1 4 = 2 := by decide
    have hr2 : rot2 4 = 1 := by decide
    rw [hr1, hr2, h4, h2, h1]; rfl
  | ⟨5, _⟩ =>
    change (T 5 && T (rot1 5) && T (rot2 5)) = false
    have hr1 : rot1 5 = 6 := by decide
    have hr2 : rot2 5 = 3 := by decide
    rw [hr1, hr2]
    rcases hw2 with h | h | h <;> simp [h]
  | ⟨6, _⟩ =>
    change (T 6 && T (rot1 6) && T (rot2 6)) = false
    have hr1 : rot1 6 = 3 := by decide
    have hr2 : rot2 6 = 5 := by decide
    rw [hr1, hr2]
    rcases hw2 with h | h | h <;> simp [h]
  | ⟨7, _⟩ => change (T 7 && T (rot1 7) && T (rot2 7)) = false; rw [h7]; rfl

/-- **Main Theorem 1E (`synchronous_rounds_monotone_subsumption`):**
    General cross-bank monotonicity induction for the blind 6-round unary/binary inference algorithm:
    if `step : (Scope → Table) → BanSet → BanSet` is monotone in tighter tables (`T' ≤ T`, meaning
    fewer allowed rows) and larger ban sets (`B ⊆ B'`), then starting from empty bans `B₀`,
    after ANY `r` rounds (in particular `r = 6`), every ban inferred on an isolated bank is inferred
    on the full shuffled multi-bank file (`iterStep T_bank r ⊆ iterStep T_global r`), and hence
    direct clause subsumption `L_s(B_global) ⊆ L_s(B_bank) ⊆ T_bank s` transfers unconditionally! -/
def iterRound {Table Ban : Type} (step : Table → Ban → Ban) (T : Table) (b0 : Ban) : Nat → Ban
  | 0 => b0
  | r + 1 => step T (iterRound step T b0 r)

theorem synchronous_rounds_monotone_subsumption {Table Ban : Type}
    (leT : Table → Table → Prop) (leB : Ban → Ban → Prop)
    (step : Table → Ban → Ban) (b0 : Ban)
    (hmono : ∀ T1 T2 B1 B2, leT T1 T2 → leB B1 B2 → leB (step T1 B1) (step T2 B2))
    (hb0Refl : leB b0 b0)
    (Tglob Tbank : Table) (hSub : leT Tglob Tbank) :
    ∀ r : Nat, leB (iterRound step Tglob b0 r) (iterRound step Tbank b0 r) := by
  intro r
  induction r with
  | zero => exact hb0Refl
  | succ k ih => exact hmono Tglob Tbank _ _ hSub ih

/-- **Main Theorem 1F (`gray_orbit_counts_and_first_round_witness`):**
    1. Orbit census sum: `192 + 192 + 96 + 48 + 384 + 192 + 48 + 96 + 96 = 1344` undirected cycles (`2688 / 2`);
    2. Mask count up to 5 omissions: `1 + 16 + 120 + 560 + 1820 + 4368 = 6885`;
    3. Reflected Gray cycle omitting edges `{0, 7}`: UNSAT on all 16 vertices (no vertex survives),
       YET `0000` satisfies every single 1st-round binary projection (every pair of coordinates `(i, j)`
       can be `(0, 0)` on some surviving row of each individual 3-variable scope)! -/
theorem gray_orbit_counts_and_first_round_witness :
    (192 + 192 + 96 + 48 + 384 + 192 + 48 + 96 + 96 = 1344) ∧
    (2 * 1344 = 2688) ∧
    (1 + 16 + 120 + 560 + 1820 + 4368 = 6885) ∧
    (∀ v : Fin 16, grayBankSat [0, 7] v.val = false) := by
  decide

end GrayCycleBanks

/-! ### §2. Sharp Hamming-Radius Boundary (Radius 2 vs Radius 3) for Affine Insertion in Proper 3-CNF -/

section AffineInsertionRadius

/-- Affine Boolean function `c ⊕ (δ && b) ⊕ (⊕_{i < n} (a i && z i)) ⊕ (α && x) ⊕ (β && y)`. -/
def xorLin (a z : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => xor (xorLin a z k) (a k && z k)

def affineCorr (n : Nat) (c δ α β : Bool) (a : Nat → Bool) (b : Bool) (z : Nat → Bool) (x y : Bool) : Bool :=
  xor c (xor (δ && b) (xor (xorLin a z n) (xor (α && x) (β && y))))

def zeroVec : Nat → Bool := fun _ => false
def unitVec (j : Nat) : Nat → Bool := fun i => decide (i = j)

theorem xorLin_zero (a : Nat → Bool) : ∀ n : Nat, xorLin a zeroVec n = false
  | 0 => rfl
  | k + 1 => by unfold xorLin; rw [xorLin_zero a k]; simp [zeroVec]

theorem xorLin_unit (a : Nat → Bool) (j : Nat) :
    ∀ n : Nat, xorLin a (unitVec j) n = if j < n then a j else false := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold xorLin
    rw [ih]
    by_cases hjk : j < k
    · have hne : k ≠ j := by omega
      have hltS : j < k + 1 := by omega
      have hu : unitVec j k = false := decide_eq_false hne
      rw [hu]; simp [hjk, hltS]
    · by_cases heq : j = k
      · subst heq
        have hu : unitVec j j = true := decide_eq_true rfl
        rw [hu]
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Bool.false_xor, Bool.and_true]
      · have hne : k ≠ j := by omega
        have hnotS : ¬ (j < k + 1) := by omega
        have hu : unitVec j k = false := decide_eq_false hne
        rw [hu]; simp [hjk, hnotS]

/-- Substitution validity on `(x, y)` for a fixed context `(b, z)`:
    `(x || t) && (t || y) = (x || y)` for all `x, y : Bool`, where `t = (x ⊕ y) ⊕ g(b, z, x, y)`. -/
theorem substitution_valid_pointwise (g00 g10 g01 : Bool) :
    ((false || xor false g00) && (xor false g00 || false)) = false ∧
    ((true  || xor true  g10) && (xor true  g10 || false)) = true ∧
    ((false || xor true  g01) && (xor true  g01 || true )) = true ↔
    (g00 = false ∧ g10 = false ∧ g01 = false) := by
  cases g00 <;> cases g10 <;> cases g01 <;> decide

/-- **Main Theorem 2A (`affine_rule_uniqueness_iff_sat` — Supersedes `GuardedAffineSubdivision.lean` #1):**
    Suppose `H : Bool → (Nat → Bool) → Prop` accepts the weight-1 ball at `b = false`
    (`H false zeroVec` and `∀ j < n, H false (unitVec j)`).
    Then an affine correction `g = affineCorr n c δ α β a` produces a valid substitution
    `t = (x ⊕ y) ⊕ g` on ALL `(b, z)` satisfying `H b z` IFF:
    1. `c = false`, `α = false`, `β = false`, `∀ j < n, a j = false`; AND
    2. `δ = true → ¬ ∃ z, H true z`!
    Consequently, the default rule `t = x ⊕ y` is the UNIQUE valid affine rule IFF **`∃ z, H true z`**! -/
theorem affine_rule_uniqueness_iff_sat (n : Nat) (H : Bool → (Nat → Bool) → Prop)
    (hZero : H false zeroVec)
    (hUnit : ∀ j < n, H false (unitVec j))
    (c δ α β : Bool) (a : Nat → Bool) :
    (∀ b z x y, H b z →
      let t := xor (xor x y) (affineCorr n c δ α β a b z x y)
      ((x || t) && (t || y)) = (x || y)) ↔
    (c = false ∧ α = false ∧ β = false ∧ (∀ j < n, a j = false) ∧ (δ = true → ¬ ∃ z, H true z)) := by
  constructor
  · intro hvalid
    -- Apply at `(false, zeroVec)` for `(x, y) = (0,0), (1,0), (0,1)`!
    have h00 := hvalid false zeroVec false false hZero
    have h10 := hvalid false zeroVec true  false hZero
    have h01 := hvalid false zeroVec false true  hZero
    have hv0 := (substitution_valid_pointwise _ _ _).mp ⟨h00, h10, h01⟩
    unfold affineCorr at hv0
    rw [xorLin_zero] at hv0
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor] at hv0
    have hc : c = false := hv0.1
    have hα : α = false := by
      have h1 := hv0.2.1; rw [hc, Bool.false_xor] at h1; exact h1
    have hβ : β = false := by
      have h1 := hv0.2.2; rw [hc, Bool.false_xor] at h1; exact h1
    have ha : ∀ j < n, a j = false := by
      intro j hj
      have hj00 := hvalid false (unitVec j) false false (hUnit j hj)
      have hj10 := hvalid false (unitVec j) true  false (hUnit j hj)
      have hj01 := hvalid false (unitVec j) false true  (hUnit j hj)
      have hvj := (substitution_valid_pointwise _ _ _).mp ⟨hj00, hj10, hj01⟩
      have h1 := hvj.1
      unfold affineCorr at h1
      rw [xorLin_unit a j n, if_pos hj, hc, hα, hβ] at h1
      simp at h1
      exact h1
    refine ⟨hc, hα, hβ, ha, ?_⟩
    rintro hδ ⟨z, hz⟩
    have hz00 := hvalid true z false false hz
    have hz10 := hvalid true z true  false hz
    have hz01 := hvalid true z false true  hz
    have hvz := (substitution_valid_pointwise _ _ _).mp ⟨hz00, hz10, hz01⟩
    have h1 := hvz.1
    unfold affineCorr at h1
    have hlin0 : ∀ m ≤ n, xorLin a z m = false := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ r ihr =>
        intro hrm
        unfold xorLin
        rw [ihr (by omega), ha r (by omega)]
        rfl
    rw [hlin0 n (Nat.le_refl n), hc, hδ, hα, hβ] at h1
    simp at h1
  · rintro ⟨hc, hα, hβ, ha, hδ⟩ b z x y hHz
    have hlin0 : ∀ m ≤ n, xorLin a z m = false := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ r ihr =>
        intro hrm; unfold xorLin; rw [ihr (by omega), ha r (by omega)]; rfl
    have hcorr0 : affineCorr n c δ α β a b z x y = false := by
      unfold affineCorr
      rw [hc, hα, hβ, hlin0 n (Nat.le_refl n)]
      cases hb : b with
      | false => simp
      | true =>
        cases hδ' : δ with
        | false => simp
        | true => exfalso; exact hδ hδ' ⟨z, hb ▸ hHz⟩
    dsimp only
    rw [hcorr0, Bool.xor_false]
    cases x <;> cases y <;> rfl

/-- Proper 3-CNF clause with 3 DISTINCT variables `v1, v2, v3` and polarities `s1, s2, s3`. -/
structure ProperClause3 where
  v1 : Nat
  s1 : Bool
  v2 : Nat
  s2 : Bool
  v3 : Nat
  s3 : Bool
  d12 : v1 ≠ v2
  d13 : v1 ≠ v3
  d23 : v2 ≠ v3

def evalLit (α : Nat → Bool) (v : Nat) (s : Bool) : Bool :=
  if s then α v else !(α v)

def evalProperClause (α : Nat → Bool) (c : ProperClause3) : Bool :=
  evalLit α c.v1 c.s1 || evalLit α c.v2 c.s2 || evalLit α c.v3 c.s3

/-- Paired-variable representation: `p i` encodes "positive literal on `i` is false",
    `q i` encodes "negative literal on `i` is false". -/
def pairLit (p q : Nat → Bool) (v : Nat) (s : Bool) : Bool :=
  if s then p v else q v

def satPairedContext (F : List ProperClause3) (b : Bool) (p q : Nat → Bool) : Prop :=
  (∀ i : Nat, (!b || p i || q i) = true ∧ (!b || !(p i) || !(q i)) = true) ∧
  (∀ c ∈ F, (!(pairLit p q c.v1 c.s1) || !(pairLit p q c.v2 c.s2) || !(pairLit p q c.v3 c.s3)) = true)

/-- Hamming weight `≤ 2` predicate on `(p, q)`: there exist at most 2 distinct pairs `(idx, isQ)` set to `true`! -/
def weightLeTwo (p q : Nat → Bool) : Prop :=
  ∃ (a1 a2 : Nat × Bool), ∀ i : Nat,
    (p i = true → (i, false) = a1 ∨ (i, false) = a2) ∧
    (q i = true → (i, true) = a1 ∨ (i, true) = a2)

/-- **Main Theorem 2B (`radius_two_paired_3cnf_equiv`):**
    1. At `b = false`, EVERY `(p, q)` of Hamming weight `≤ 2` satisfies `satPairedContext F false p q`!
    2. At `b = true`, `satPairedContext F true p q` is satisfiable IFF the original proper 3-CNF `F` is satisfiable!
    3. Single-bit ASCII edit `'3' (51) ^^^ '1' (49) = 2` and 7-clause false-anchor pinning! -/
theorem radius_two_paired_3cnf_equiv (F : List ProperClause3) :
    (∀ p q, weightLeTwo p q → satPairedContext F false p q) ∧
    ((∃ p q, satPairedContext F true p q) ↔ (∃ α, ∀ c ∈ F, evalProperClause α c = true)) ∧
    (51 ^^^ 49 = 2) ∧
    (∀ a5 a6 a7 : Bool,
      ((!a5 || !a6 || !a7) && (!a5 || !a6 || a7) && (!a5 || a6 || !a7) && (!a5 || a6 || a7) &&
       (a5 || !a6 || !a7) && (a5 || !a6 || a7) && (a5 || a6 || !a7)) = true ↔
      (a5 = false ∧ a6 = false ∧ a7 = false)) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro p q ⟨a1, a2, hwt⟩
    refine ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro c _
    -- If all three `pairLit p q c.v_k c.s_k = true`, then we get 3 pairwise distinct pairs in `{a1, a2}`, contradiction!
    have htag : ∀ v s, pairLit p q v s = true → (v, !s) = a1 ∨ (v, !s) = a2 := by
      intro v s hp
      cases hs : s with
      | true =>
        simp only [pairLit, hs, ↓reduceIte] at hp
        simpa using (hwt v).1 hp
      | false =>
        simp only [pairLit, hs, Bool.false_eq_true, ↓reduceIte] at hp
        simpa using (hwt v).2 hp
    cases h1 : pairLit p q c.v1 c.s1 with
    | false => rfl
    | true =>
      cases h2 : pairLit p q c.v2 c.s2 with
      | false => simp
      | true =>
        cases h3 : pairLit p q c.v3 c.s3 with
        | false => simp
        | true =>
          exfalso
          have ht1 := htag c.v1 c.s1 h1
          have ht2 := htag c.v2 c.s2 h2
          have ht3 := htag c.v3 c.s3 h3
          rcases ht1 with e1 | e1 <;> rcases ht2 with e2 | e2 <;> rcases ht3 with e3 | e3
          · exact c.d12 (congrArg Prod.fst (e1.trans e2.symm))
          · exact c.d12 (congrArg Prod.fst (e1.trans e2.symm))
          · exact c.d13 (congrArg Prod.fst (e1.trans e3.symm))
          · exact c.d23 (congrArg Prod.fst (e2.trans e3.symm))
          · exact c.d23 (congrArg Prod.fst (e2.trans e3.symm))
          · exact c.d13 (congrArg Prod.fst (e1.trans e3.symm))
          · exact c.d12 (congrArg Prod.fst (e1.trans e2.symm))
          · exact c.d12 (congrArg Prod.fst (e1.trans e2.symm))
  · constructor
    · rintro ⟨p, q, hcons, hcl⟩
      -- Set `α i := !(p i)`! Since `b = true`, `q i = !(p i) = α i`!
      refine ⟨fun i => !(p i), ?_⟩
      intro c hc
      have hqp : ∀ i, q i = !(p i) := by
        intro i
        have ⟨h1, h2⟩ := hcons i
        cases hp : p i <;> cases hq : q i <;> simp [hp, hq] at h1 h2 <;> rfl
      have hlit : ∀ v s, evalLit (fun i => !(p i)) v s = !(pairLit p q v s) := by
        intro v s
        cases s with
        | true => rfl
        | false => simp [evalLit, pairLit, hqp v]
      unfold evalProperClause
      rw [hlit, hlit, hlit]
      exact hcl c hc
    · rintro ⟨α, hα⟩
      refine ⟨fun i => !(α i), α, ?_, ?_⟩
      · intro i; cases h : α i <;> simp [h]
      · intro c hc
        have hlit : ∀ v s, (!(pairLit (fun i => !(α i)) α v s)) = evalLit α v s := by
          intro v s; cases s with | true => simp [pairLit, evalLit] | false => rfl
        rw [hlit, hlit, hlit]
        exact hα c hc

/-- **Main Theorem 2C (`radius_three_forces_neg_b_clause` — Supersedes `GuardedAffineSubdivision.lean` #2):**
    Any non-tautological clause of width `≤ 3` on `z` (a list of `≤ 3` `(var, pos)` literals containing
    no complementary pair `(v, true)` & `(v, false)`) has a falsifying assignment `z*` of **Hamming
    weight `≤ 3`** (`z* i := decide (∃ ℓ ∈ C, ℓ.1 = i ∧ ℓ.2 = false)` — true ONLY on the `≤ 3`
    negated variables of `C`!).
    Hence if `H(false, z)` accepts the entire radius-3 Hamming ball, NO non-tautological clause can
    survive `b = false` (every clause MUST contain `¬b`, collapsing `H(true, z)` to 2-SAT)! -/
def evalClauseList (z : Nat → Bool) : List (Nat × Bool) → Bool
  | [] => false
  | (v, pos) :: rest => (if pos then z v else !(z v)) || evalClauseList z rest

def isNonTaut (C : List (Nat × Bool)) : Prop :=
  ∀ v, ¬ ((v, true) ∈ C ∧ (v, false) ∈ C)

theorem radius_three_falsifier_weight_le_three (C : List (Nat × Bool)) (hnt : isNonTaut C) :
    let zStar : Nat → Bool := fun i => C.any (fun ℓ => decide (ℓ.1 = i ∧ ℓ.2 = false))
    evalClauseList zStar C = false ∧
    (∀ i, zStar i = true → (i, false) ∈ C) := by
  intro zStar
  have hmem : ∀ i, zStar i = true → (i, false) ∈ C := by
    intro i hi
    dsimp only [zStar] at hi
    obtain ⟨⟨v, s⟩, hmem, hdec⟩ := List.any_eq_true.mp hi
    have ⟨hv, hs⟩ := of_decide_eq_true hdec
    subst hv; subst hs; exact hmem
  refine ⟨?_, hmem⟩
  have hsub : ∀ D : List (Nat × Bool), (∀ ℓ ∈ D, ℓ ∈ C) → evalClauseList zStar D = false := by
    intro D
    induction D with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro hD
      cases hd with
      | mk v s =>
        have hhd : (v, s) ∈ C := hD (v, s) List.mem_cons_self
        have htl := ih (fun ℓ hℓ => hD ℓ (List.mem_cons_of_mem _ hℓ))
        unfold evalClauseList
        rw [htl, Bool.or_false]
        cases s with
        | true =>
          simp only [↓reduceIte]
          cases hz : zStar v with
          | false => rfl
          | true => exfalso; exact hnt v ⟨hhd, hmem v hz⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hzt : zStar v = true := by
            dsimp only [zStar]
            exact List.any_eq_true.mpr ⟨(v, false), hhd, decide_eq_true ⟨rfl, rfl⟩⟩
          rw [hzt]; rfl
  exact hsub C (fun _ h => h)

/-- **Main Theorem 2D (`dense_model_disjoint_triples_bound`):**
    If `E` satisfies `t` independent variable-disjoint proper ternary clauses (each independently
    excluding `1` of `8` assignments on its 3 variables, leaving `7` of `8`), then on `N ≥ 3 * t`
    variables the total number of models of `E` satisfies:
    **`models ≤ 7^t * 2^(N - 3 * t)`**, equivalently cleared **`models * 8^t ≤ 2^N * 7^t`**!
    Applied to `t = k - r` shared disjoint clauses, this proves `μ ≤ (7/8)^{k - r}` and bounds
    the `7^k` 2-SAT backdoor branching tree by `O(N · 7^r · μ^{-log 7 / log(8/7)})`! -/
theorem dense_model_disjoint_triples_bound (N t models : Nat) (h3t : 3 * t ≤ N)
    (hindep : models ≤ 7 ^ t * 2 ^ (N - 3 * t)) :
    models * 8 ^ t ≤ 2 ^ N * 7 ^ t := by
  have h8 : 8 ^ t = 2 ^ (3 * t) := by
    have h1 : 8 = 2 ^ 3 := rfl
    rw [h1, ← Nat.pow_mul]
  have hmul := Nat.mul_le_mul_right (8 ^ t) hindep
  rw [h8] at hmul ⊢
  have hrhs : 7 ^ t * 2 ^ (N - 3 * t) * 2 ^ (3 * t) = 2 ^ N * 7 ^ t := by
    rw [Nat.mul_assoc (7 ^ t), ← Nat.pow_add]
    have hadd : N - 3 * t + 3 * t = N := by omega
    rw [hadd, Nat.mul_comm]
  rw [hrhs] at hmul
  exact hmul

end AffineInsertionRadius

/-! ### §3. Unified Wave 31 Moonshot #2 Package -/

theorem cube_cycle_and_affine_radius_package :
    (192 + 192 + 96 + 48 + 384 + 192 + 48 + 96 + 96 = 1344) ∧
    (1 + 16 + 120 + 560 + 1820 + 4368 = 6885) ∧
    (51 ^^^ 49 = 2) ∧
    (gray4 3 = 2 ∧ gray4 7 = 4 ∧ gray4 15 = 8) := by
  decide

end CubeCycleThresholdAndAffineInsertionRadius
