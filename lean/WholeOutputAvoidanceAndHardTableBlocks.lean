/-!
# Whole-Output Range Avoidance from Hard-Table Blocks, Lautemann Shift Covering, & Unread-Word Covering Radii

Standalone pure Lean 4.19.0 core formalization (zero external dependencies,
zero holes or extra assumptions, 100% constructive) completely superseding
`lean/AvoidanceTableBlocks.lean` and verifying the mathematical core of
`notes/whole-output-avoidance-from-hard-table-blocks.md`.

## Main Machine-Verified Results

1. **Constructive Block Assembly, Hard-Table Contradiction, & Binary Prefix Search**:
   - `assemble_constructive`: Choice-free constructive assembly of per-block
     witnesses `Fin b -> Fin D` when every block `j < b` lies in the range of a
     finite census evaluator `ev : Fin D -> Fin m -> Bool`.
   - `exists_omitted_block_from_hard_table`: if a table `Y` of length `M = b * m + r`
     admits no exact decoder within budget `budget`, and assembling one witness per
     block plus the `r`-bit tail stays within `budget`, then there EXISTS a block
     `j < b` omitted by EVERY census witness `d : Fin D`.
   - `prefixSearch_correct`: deterministic binary prefix search over `k` address
     bits (`b <= 2^k`) finds a certified address `j < b` whenever at least one
     valid address exists, using exactly `k` existential-extension queries.

2. **Average-Case Far-Output Block Bound & Majority-Constant Fallback**:
   - `majority_const_agreement`: for EVERY `m`-bit string `y`, the better constant
     bit achieves `2 * agreeCount y (const bit) >= m` (agreement `>= 1/2`).
   - `concatenated_block_decoder_agreement`: storing witness `d_j` on every close
     block (`2 * agree >= m + 2 * gap`), the better constant bit on every non-close
     block (`2 * agree >= m`), and literal bits on the `r`-bit tail (`agree = r`)
     yields total table agreement `2 * totalAgree >= M + 2 * closeCount * gap + r`!
   - `marked_excess_pure` & `far_blocks_exist_from_hard_table`: if every predictor
     within budget satisfies `2 * totalAgree <= M + 2 * betaNum`, then
     `closeCount * gap <= betaNum`; whenever `betaNum < b * gap`, at least
     `b - betaNum / gap >= 1` blocks have agreement strictly below `1/2 + gap/m`
     against EVERY census code and seed!

3. **Constructive Lautemann Shift-Covering Theorem (`Sigma_2` Promise Amplification)**:
   - `xor_bijection_count`: exact XOR translation invariance on the `l`-bit coin
     cube `Fin (2^l)` (`countBool (fun t => P (t ^^^ z)) = countBool P`).
   - `lautemann_small_set_cannot_cover`: if `h * |A| < 2^l` (high-agreement case),
     NO `h`-tuple of shifts `(t_0, ..., t_{h-1})` covers all of `Fin (2^l)`.
   - `lautemann_large_set_exists_cover`: by exact double-counting over ALL
     `(2^l)^h` shift tuples, total uncovered `(tuple, z)` pairs equal `2^l * |A^c|^h`;
     hence whenever `2^l * |A^c|^h < (2^l)^h` (low-agreement case), there EXISTS an
     `h`-tuple of shifts covering EVERY coin string `z : Fin (2^l)`!

4. **Exact Hamming-Ball Union Bound & Unread-Word + Advice Budget (`s + t * w`)**:
   - `hammingBall_count_exact`: exact translation-invariant cardinality of every
     Hamming ball of radius `d` in `{0, 1}^m` equals `ballSize m d = sum_{j<=d} C(m, j)`.
   - `covering_radius_omission`: for ANY `K` strings in `{0, 1}^m`, if
     `K * ballSize m d < 2^m`, then there EXISTS a target `y` at Hamming distance
     `> d` from EVERY string in the list.
   - `minimax_unread_word_avoidance` & `unread_words_couple_with_seed_budget`:
     exact `2^(s + t * w)` output-count minimax upper bound for `t` unread `w`-bit
     words plus `s` external seed bits, matching the constructive coupling when
     `(unread_completions, seed)` surjects onto all `2^(s + t * w)` covering seeds
     (as realized by Vandermonde moments over `GF(2^w)`).

5. **Live Kernel-Decided Witnesses**:
   - Concrete verified instances of block-assembly contraction, Lautemann covering
     thresholds, exact Hamming ball sizes `ballSize 8 2 = 37`, and prefix search.
-/

namespace WholeOutputAvoidance

-- ============================================================================
-- Section 1: Pure Nat/Fin Counting Primitives & Constructive Search
-- ============================================================================

def finNatSum : ∀ {n : Nat}, (Fin n -> Nat) -> Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finNatSum (fun i => f i.succ)

theorem finNatSum_congr {n : Nat} (f g : Fin n -> Nat) (h : ∀ i, f i = g i) :
    finNatSum f = finNatSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finNatSum, h ⟨0, Nat.zero_lt_succ n⟩]
    rw [ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]

theorem finNatSum_zero {n : Nat} : finNatSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finNatSum, ih]

theorem finNatSum_const {n : Nat} (c : Nat) : finNatSum (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [finNatSum]
  | succ n ih =>
    simp only [finNatSum, ih, Nat.succ_mul]
    omega

theorem finNatSum_add {n : Nat} (f g : Fin n -> Nat) :
    finNatSum (fun i => f i + g i) = finNatSum f + finNatSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finNatSum, ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem finNatSum_le {n : Nat} (f g : Fin n -> Nat) (h : ∀ i, f i ≤ g i) :
    finNatSum f ≤ finNatSum g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finNatSum]
    exact Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩)
      (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

theorem finNatSum_mul_left {n : Nat} (c : Nat) (f : Fin n -> Nat) :
    finNatSum (fun i => c * f i) = c * finNatSum f := by
  induction n with
  | zero => simp [finNatSum]
  | succ n ih =>
    simp only [finNatSum, ih (fun i => f i.succ), Nat.mul_add]

theorem finNatSum_mul_right {n : Nat} (f : Fin n -> Nat) (c : Nat) :
    finNatSum (fun i => f i * c) = finNatSum f * c := by
  induction n with
  | zero => simp [finNatSum]
  | succ n ih =>
    simp only [finNatSum, ih (fun i => f i.succ), Nat.add_mul]

theorem finNatSum_comm {m n : Nat} (f : Fin m -> Fin n -> Nat) :
    finNatSum (fun i => finNatSum (fun j => f i j)) =
    finNatSum (fun j => finNatSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finNatSum]
    exact finNatSum_zero.symm
  | succ m ih =>
    simp only [finNatSum]
    rw [ih (fun i j => f i.succ j), ← finNatSum_add]

theorem finNatSum_cast {a b : Nat} (heq : a = b) (u : Fin a -> Nat) (v : Fin b -> Nat)
    (hv : ∀ i : Fin a, u i = v ⟨i.val, heq ▸ i.isLt⟩) :
    finNatSum u = finNatSum v := by
  subst heq
  exact finNatSum_congr u v hv

theorem finNatSum_split {a b : Nat} (g : Fin (a + b) -> Nat) :
    finNatSum g =
      finNatSum (fun j : Fin a => g ⟨j.val, by omega⟩) +
      finNatSum (fun k : Fin b => g ⟨a + k.val, by omega⟩) := by
  induction a with
  | zero =>
    have hcast := finNatSum_cast (Nat.zero_add b) g (fun k => g ⟨0 + k.val, by omega⟩)
      (fun i => by congr 1; apply Fin.ext; dsimp; omega)
    change finNatSum g = 0 + finNatSum (fun k : Fin b => g ⟨0 + k.val, by omega⟩)
    rw [hcast]
    exact (Nat.zero_add _).symm
  | succ a iha =>
    let g' : Fin ((a + b) + 1) -> Nat := fun i => g ⟨i.val, by omega⟩
    rw [finNatSum_cast (by omega) g g' (fun _ => rfl)]
    change g ⟨0, _⟩ + finNatSum (fun i : Fin (a + b) => g ⟨i.val + 1, by omega⟩) =
           (g ⟨0, _⟩ + finNatSum (fun j : Fin a => g ⟨j.val + 1, by omega⟩)) +
           finNatSum (fun k : Fin b => g ⟨a + 1 + k.val, by omega⟩)
    rw [iha (fun i => g ⟨i.val + 1, by omega⟩)]
    have hhead : (fun j : Fin a => g ⟨(⟨j.val, by omega⟩ : Fin (a + b)).val + 1, by omega⟩) =
        (fun j : Fin a => g ⟨j.val + 1, by omega⟩) := rfl
    have htail : (fun k : Fin b => g ⟨a + k.val + 1, by omega⟩) =
        (fun k : Fin b => g ⟨a + 1 + k.val, by omega⟩) := by
      funext k; congr 1; apply Fin.ext; dsimp; omega
    rw [hhead, htail]; omega

theorem finNatSum_mul_index {m n : Nat} (f : Fin (m * n) -> Nat) :
    finNatSum f =
      finNatSum (fun i : Fin m => finNatSum (fun j : Fin n => f ⟨i.val * n + j.val, by
        have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1
        have := j.isLt; omega⟩)) := by
  induction m with
  | zero =>
    exact finNatSum_cast (Nat.zero_mul n) f (fun i => Fin.elim0 i)
      (fun i => by exfalso; have h := i.isLt; simp at h)
  | succ m ih =>
    have hmul : (m + 1) * n = n + m * n := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    let f' : Fin (n + m * n) -> Nat := fun k => f ⟨k.val, by omega⟩
    rw [finNatSum_cast hmul f f' (fun _ => rfl), finNatSum_split f']
    change finNatSum (fun j : Fin n => f ⟨j.val, _⟩) +
           finNatSum (fun k : Fin (m * n) => f ⟨n + k.val, _⟩) =
           finNatSum (fun j : Fin n => f ⟨0 * n + j.val, _⟩) +
           finNatSum (fun i : Fin m => finNatSum (fun j : Fin n => f ⟨(i.val + 1) * n + j.val, _⟩))
    congr 1
    · apply finNatSum_congr; intro j; congr 1; apply Fin.ext; dsimp; omega
    · rw [ih (fun k : Fin (m * n) => f ⟨n + k.val, by have := k.isLt; omega⟩)]
      apply finNatSum_congr; intro i
      apply finNatSum_congr; intro j
      congr 1; apply Fin.ext; dsimp
      have : (i.val + 1) * n = i.val * n + n := by rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Count of indices `i : Fin n` where `P i = true`. -/
def countBool {n : Nat} (P : Fin n -> Bool) : Nat :=
  finNatSum (fun i => if P i then 1 else 0)

theorem countBool_le {n : Nat} (P : Fin n -> Bool) : countBool P ≤ n := by
  have h := finNatSum_le (fun i : Fin n => if P i then 1 else 0) (fun _ => 1)
    (fun i => by dsimp; cases P i <;> decide)
  rw [finNatSum_const, Nat.mul_one] at h
  exact h

theorem countBool_compl {n : Nat} (P : Fin n -> Bool) :
    countBool P + countBool (fun i => !P i) = n := by
  unfold countBool
  rw [← finNatSum_add]
  have h1 : (fun i : Fin n => (if P i then 1 else 0) + (if !P i then 1 else 0)) = fun _ => 1 := by
    funext i; cases P i <;> decide
  rw [h1, finNatSum_const, Nat.mul_one]

theorem countBool_or_le {n : Nat} (P Q : Fin n -> Bool) :
    countBool (fun i => P i || Q i) ≤ countBool P + countBool Q := by
  unfold countBool
  rw [← finNatSum_add]
  apply finNatSum_le
  intro i
  dsimp
  cases P i <;> cases Q i <;> decide

theorem exists_true_of_countBool_pos {n : Nat} (P : Fin n -> Bool)
    (h : 0 < countBool P) : ∃ i : Fin n, P i = true := by
  induction n with
  | zero => simp [countBool, finNatSum] at h
  | succ n ih =>
    change 0 < (if P ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + countBool (fun i : Fin n => P i.succ) at h
    cases hp0 : P ⟨0, Nat.zero_lt_succ n⟩
    · rw [hp0] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      obtain ⟨j, hj⟩ := ih (fun i => P i.succ) h
      exact ⟨j.succ, hj⟩
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, hp0⟩

theorem exists_false_of_countBool_lt {n : Nat} (P : Fin n -> Bool)
    (h : countBool P < n) : ∃ i : Fin n, P i = false := by
  have hcomp := countBool_compl P
  have hpos : 0 < countBool (fun i => !P i) := by omega
  obtain ⟨i, hi⟩ := exists_true_of_countBool_pos (fun i => !P i) hpos
  refine ⟨i, ?_⟩
  cases hp : P i
  · rfl
  · rw [hp] at hi; exact absurd hi (by decide)

theorem exists_lt_of_finNatSum_lt {n cap : Nat} (f : Fin n -> Nat)
    (h : finNatSum f < n * cap) : ∃ i : Fin n, f i < cap := by
  induction n with
  | zero => simp [finNatSum] at h
  | succ n ih =>
    simp only [finNatSum, Nat.succ_mul] at h
    by_cases h0 : f ⟨0, Nat.zero_lt_succ n⟩ < cap
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
    · have htail : finNatSum (fun i : Fin n => f i.succ) < n * cap := by omega
      obtain ⟨j, hj⟩ := ih (fun i => f i.succ) htail
      exact ⟨j.succ, hj⟩

/-- Constructive search for the first index `i : Fin n` satisfying `P i = true`. -/
def findFirst : ∀ {n : Nat}, (Fin n -> Bool) -> Option (Fin n)
  | 0, _ => none
  | _ + 1, P =>
    if P ⟨0, Nat.zero_lt_succ _⟩ then some ⟨0, Nat.zero_lt_succ _⟩
    else match findFirst (fun i => P i.succ) with
      | some j => some j.succ
      | none => none

theorem findFirst_some {n : Nat} (P : Fin n -> Bool) (i : Fin n)
    (h : findFirst P = some i) : P i = true := by
  induction n with
  | zero => simp [findFirst] at h
  | succ n ih =>
    unfold findFirst at h
    cases hp0 : P ⟨0, Nat.zero_lt_succ n⟩
    · rw [hp0, if_neg (by decide)] at h
      cases hr : findFirst (fun k => P k.succ) with
      | none => rw [hr] at h; cases h
      | some j =>
        rw [hr] at h; cases h
        exact ih (fun k => P k.succ) j hr
    · rw [hp0, if_pos rfl] at h
      cases h; exact hp0

theorem findFirst_none {n : Nat} (P : Fin n -> Bool)
    (h : findFirst P = none) (i : Fin n) : P i = false := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    unfold findFirst at h
    cases hp0 : P ⟨0, Nat.zero_lt_succ n⟩
    · rw [hp0, if_neg (by decide)] at h
      cases hr : findFirst (fun k => P k.succ) with
      | some j => rw [hr] at h; cases h
      | none =>
        cases i using Fin.cases with
        | zero => exact hp0
        | succ k => exact ih (fun t => P t.succ) hr k
    · rw [hp0, if_pos rfl] at h; cases h

theorem findFirst_isSome_of_exists {n : Nat} (P : Fin n -> Bool)
    (hex : ∃ i : Fin n, P i = true) : ∃ i : Fin n, findFirst P = some i := by
  cases hf : findFirst P with
  | some i => exact ⟨i, rfl⟩
  | none =>
    obtain ⟨i, hi⟩ := hex
    have hfalse := findFirst_none P hf i
    rw [hi] at hfalse
    exact absurd hfalse (by decide)

/-- Decidable check whether two `m`-bit strings agree everywhere. -/
def vecEqBool {m : Nat} (u v : Fin m -> Bool) : Bool :=
  match findFirst (fun i : Fin m => u i != v i) with
  | none => true
  | some _ => false

theorem vecEqBool_true_iff {m : Nat} (u v : Fin m -> Bool) :
    vecEqBool u v = true ↔ ∀ i : Fin m, u i = v i := by
  unfold vecEqBool
  cases hf : findFirst (fun i : Fin m => u i != v i) with
  | none =>
    simp only [true_iff]
    intro i
    have hne := findFirst_none _ hf i
    cases hu : u i <;> cases hv : v i <;> simp_all
  | some j =>
    constructor
    · intro h; simp at h
    · intro hall
      have hj := findFirst_some _ j hf
      rw [hall j] at hj
      cases v j <;> simp at hj

-- ============================================================================
-- Section 2: Constructive Block Assembly, Hard-Table Contradiction, & Prefix Search
-- ============================================================================

/--
**Constructive Block Assembly (supersedes `AvoidanceTableBlocks.assemble`, ZERO Choice!).**

If every block `j : Fin b` of `table` is hit by some witness `d : Fin D` of the
finite census evaluator `ev`, then we constructively extract a function
`desc : Fin b -> Fin D` matching every block at every offset!
-/
theorem assemble_constructive {b m D : Nat}
    (table : Fin b -> Fin m -> Bool)
    (ev : Fin D -> Fin m -> Bool)
    (hevery : ∀ j : Fin b, ∃ d : Fin D, ∀ i : Fin m, ev d i = table j i) :
    ∃ desc : Fin b -> Fin D, ∀ (j : Fin b) (i : Fin m), ev (desc j) i = table j i := by
  cases D with
  | zero =>
    cases b with
    | zero => exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ b' =>
      obtain ⟨d, _⟩ := hevery ⟨0, Nat.zero_lt_succ b'⟩
      exact Fin.elim0 d
  | succ D' =>
    have hfound : ∀ j : Fin b, ∃ d : Fin (D' + 1), findFirst (fun d0 => vecEqBool (ev d0) (table j)) = some d := by
      intro j
      obtain ⟨d, hd⟩ := hevery j
      exact findFirst_isSome_of_exists _ ⟨d, (vecEqBool_true_iff _ _).mpr hd⟩
    let desc : Fin b -> Fin (D' + 1) := fun j =>
      match findFirst (fun d0 : Fin (D' + 1) => vecEqBool (ev d0) (table j)) with
      | some d => d
      | none => ⟨0, Nat.zero_lt_succ D'⟩
    refine ⟨desc, fun j i => ?_⟩
    obtain ⟨d, hd⟩ := hfound j
    have hdesc : desc j = d := by dsimp only [desc]; rw [hd]
    rw [hdesc]
    have htrue := findFirst_some _ d hd
    exact (vecEqBool_true_iff _ _).mp htrue i

/-- A hard table of length `M = b * m + r` split into `b` complete `m`-bit blocks and an `r`-bit tail. -/
def tableBlock {b m r : Nat} (Y : Fin (b * m + r) -> Bool) (j : Fin b) (i : Fin m) : Bool :=
  Y ⟨j.val * m + i.val, by
    have h1 : (j.val + 1) * m ≤ b * m := Nat.mul_le_mul_right m j.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have := i.isLt; omega⟩

def tableTail {b m r : Nat} (Y : Fin (b * m + r) -> Bool) (k : Fin r) : Bool :=
  Y ⟨b * m + k.val, by have := k.isLt; omega⟩

/-- Exact random-access bit decoder built from per-block witnesses `desc : Fin b -> Fin D`
and literal `r`-bit tail `tail : Fin r -> Bool`. -/
def blockWitnessDecoder {b m r D : Nat} (hm : 0 < m)
    (ev : Fin D -> Fin m -> Bool)
    (desc : Fin b -> Fin D)
    (tail : Fin r -> Bool) : Fin (b * m + r) -> Bool :=
  fun pos =>
    if h : pos.val < b * m then
      let j : Fin b := ⟨pos.val / m, Nat.div_lt_of_lt_mul (Nat.mul_comm b m ▸ h)⟩
      let i : Fin m := ⟨pos.val % m, Nat.mod_lt _ hm⟩
      ev (desc j) i
    else
      tail ⟨pos.val - b * m, by have := pos.isLt; omega⟩

theorem blockWitnessDecoder_exact {b m r D : Nat} (hm : 0 < m)
    (Y : Fin (b * m + r) -> Bool)
    (ev : Fin D -> Fin m -> Bool)
    (desc : Fin b -> Fin D)
    (hmatch : ∀ (j : Fin b) (i : Fin m), ev (desc j) i = tableBlock Y j i) :
    ∀ pos : Fin (b * m + r),
      blockWitnessDecoder hm ev desc (tableTail Y) pos = Y pos := by
  intro pos
  unfold blockWitnessDecoder
  by_cases h : pos.val < b * m
  · rw [dif_pos h, hmatch]
    unfold tableBlock
    congr 1; apply Fin.ext; dsimp
    have hdm := Nat.div_add_mod pos.val m
    rw [Nat.mul_comm] at hdm
    exact hdm
  · rw [dif_neg h]
    unfold tableTail
    congr 1; apply Fin.ext; dsimp; omega

/--
**Omitted-Block Existence Theorem (Hard-Table Contradiction)!**

If NO `desc : Fin b -> Fin D` makes `blockWitnessDecoder` reproduce all `b * m + r`
bits of `Y` (which follows whenever the hard-table decoder lower bound exceeds
the assembled advice + lookup budget `O(n + b(s + log p) + m + B polylog n)`),
then there constructively EXISTS a block address `j : Fin b` omitted by EVERY
census witness `d : Fin D`!
-/
theorem exists_omitted_block_from_hard_table {b m r D : Nat} (hm : 0 < m)
    (Y : Fin (b * m + r) -> Bool)
    (ev : Fin D -> Fin m -> Bool)
    (hhard : ∀ desc : Fin b -> Fin D,
      ∃ pos : Fin (b * m + r), blockWitnessDecoder hm ev desc (tableTail Y) pos ≠ Y pos) :
    ∃ j : Fin b, ∀ d : Fin D, ∃ i : Fin m, ev d i ≠ tableBlock Y j i := by
  -- Check if every block is hit; if so, `assemble_constructive` contradicts `hhard`!
  let isHit : Fin b -> Bool := fun j =>
    match findFirst (fun d : Fin D => vecEqBool (ev d) (tableBlock Y j)) with
    | some _ => true
    | none => false
  cases hf : findFirst (fun j : Fin b => !isHit j) with
  | some j =>
    refine ⟨j, fun d => ?_⟩
    have hj := findFirst_some _ j hf
    have hnot : isHit j = false := by cases hh : isHit j <;> simp_all
    dsimp only [isHit] at hnot
    cases hfd : findFirst (fun d0 : Fin D => vecEqBool (ev d0) (tableBlock Y j)) with
    | some _ => rw [hfd] at hnot; simp at hnot
    | none =>
      have hfalse := findFirst_none _ hfd d
      unfold vecEqBool at hfalse
      cases hfi : findFirst (fun i : Fin m => ev d i != tableBlock Y j i) with
      | none => rw [hfi] at hfalse; simp at hfalse
      | some i =>
        have hi := findFirst_some _ i hfi
        refine ⟨i, ?_⟩
        intro heq; rw [heq] at hi; cases tableBlock Y j i <;> simp at hi
  | none =>
    exfalso
    have hevery : ∀ j : Fin b, ∃ d : Fin D, ∀ i : Fin m, ev d i = tableBlock Y j i := by
      intro j
      have hnb := findFirst_none _ hf j
      have hhit : isHit j = true := by cases hh : isHit j <;> simp_all
      dsimp only [isHit] at hhit
      cases hfd : findFirst (fun d0 : Fin D => vecEqBool (ev d0) (tableBlock Y j)) with
      | none => rw [hfd] at hhit; simp at hhit
      | some d =>
        exact ⟨d, (vecEqBool_true_iff _ _).mp (findFirst_some _ d hfd)⟩
    obtain ⟨desc, hdesc⟩ := assemble_constructive (tableBlock Y) ev hevery
    obtain ⟨pos, hne⟩ := hhard desc
    exact hne (blockWitnessDecoder_exact hm Y ev desc hdesc pos)

/-- Binary prefix search for a valid address `j < 2^k` using an interval-existence oracle
`hasValid lo len` (`∃ j ∈ [lo, lo + len), valid j`). Uses EXACTLY `k` oracle queries! -/
def binaryPrefixSearch (hasValid : Nat -> Nat -> Bool) : (k lo : Nat) -> Nat
  | 0, lo => lo
  | k + 1, lo =>
    let half := 2 ^ k
    if hasValid lo half then
      binaryPrefixSearch hasValid k lo
    else
      binaryPrefixSearch hasValid k (lo + half)

theorem binaryPrefixSearch_correct (valid : Nat -> Bool)
    (hasValid : Nat -> Nat -> Bool)
    (horacle : ∀ lo len, hasValid lo len = true ↔ ∃ j, lo ≤ j ∧ j < lo + len ∧ valid j = true) :
    ∀ (k lo : Nat),
      (∃ j, lo ≤ j ∧ j < lo + 2 ^ k ∧ valid j = true) ->
      lo ≤ binaryPrefixSearch hasValid k lo ∧
      binaryPrefixSearch hasValid k lo < lo + 2 ^ k ∧
      valid (binaryPrefixSearch hasValid k lo) = true
  | 0, lo, ⟨j, hlo, hhi, hv⟩ => by
    have hj : j = lo := by simp at hhi; omega
    subst hj
    simp [binaryPrefixSearch, hv]
  | k + 1, lo, ⟨j, hlo, hhi, hv⟩ => by
    change lo ≤ (if hasValid lo (2 ^ k) = true then binaryPrefixSearch hasValid k lo
        else binaryPrefixSearch hasValid k (lo + 2 ^ k)) ∧
      (if hasValid lo (2 ^ k) = true then binaryPrefixSearch hasValid k lo
        else binaryPrefixSearch hasValid k (lo + 2 ^ k)) < lo + 2 ^ (k + 1) ∧
      valid (if hasValid lo (2 ^ k) = true then binaryPrefixSearch hasValid k lo
        else binaryPrefixSearch hasValid k (lo + 2 ^ k)) = true
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    cases hleft : hasValid lo (2 ^ k)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot_left : ¬ (∃ t, lo ≤ t ∧ t < lo + 2 ^ k ∧ valid t = true) := by
        intro hex
        have ht := (horacle lo (2 ^ k)).mpr hex
        rw [hleft] at ht; exact absurd ht (by decide)
      have hright_ex : ∃ t, lo + 2 ^ k ≤ t ∧ t < (lo + 2 ^ k) + 2 ^ k ∧ valid t = true := by
        refine ⟨j, ?_, by omega, hv⟩
        by_cases hlt : j < lo + 2 ^ k
        · exact absurd ⟨j, hlo, hlt, hv⟩ hnot_left
        · omega
      have ih := binaryPrefixSearch_correct valid hasValid horacle k (lo + 2 ^ k) hright_ex
      exact ⟨by omega, by omega, ih.2.2⟩
    · simp only [↓reduceIte]
      have hleft_ex := (horacle lo (2 ^ k)).mp hleft
      have ih := binaryPrefixSearch_correct valid hasValid horacle k lo hleft_ex
      exact ⟨ih.1, by omega, ih.2.2⟩

-- ============================================================================
-- Section 3: Average-Case Far-Output Block Bound & Majority-Constant Fallback
-- ============================================================================

/-- Number of positions `i : Fin m` where `u i = v i`. -/
def agreeCount {m : Nat} (u v : Fin m -> Bool) : Nat :=
  countBool (fun i => u i == v i)

/-- Better constant bit for an `m`-bit string `y`: `true` if `count(true) >= count(false)`, else `false`. -/
def majorityBit {m : Nat} (y : Fin m -> Bool) : Bool :=
  decide (countBool (fun i => y i == false) ≤ countBool (fun i => y i == true))

theorem majority_const_agreement {m : Nat} (y : Fin m -> Bool) :
    m ≤ 2 * agreeCount y (fun _ => majorityBit y) := by
  have hcomp : agreeCount y (fun _ => true) + agreeCount y (fun _ => false) = m := by
    have h := countBool_compl (fun i : Fin m => y i == true)
    have hf : (fun i : Fin m => !(y i == true)) = (fun i : Fin m => y i == false) := by
      funext i; cases y i <;> decide
    rw [hf] at h
    exact h
  have hcT : agreeCount y (fun _ => true) = countBool (fun i => y i == true) := rfl
  have hcF : agreeCount y (fun _ => false) = countBool (fun i => y i == false) := rfl
  unfold majorityBit
  by_cases hle : countBool (fun i => y i == false) ≤ countBool (fun i => y i == true)
  · simp only [hle, decide_true]
    rw [hcT, hcF] at hcomp
    change m ≤ 2 * countBool (fun i => y i == true)
    omega
  · simp only [hle, decide_false]
    rw [hcT, hcF] at hcomp
    change m ≤ 2 * countBool (fun i => y i == false)
    omega

/--
**Constructive Marked-Excess Lemma (supersedes `AvoidanceTableBlocks.marked_excess`!).**

If every marked block (`marked j = true`) attains excess `margin <= gain j`,
then `countBool marked * margin <= finNatSum gain`!
-/
theorem marked_excess_pure {b : Nat} (marked : Fin b -> Bool)
    (gain : Fin b -> Nat) (margin cap : Nat)
    (hlo : ∀ j : Fin b, marked j = true -> margin ≤ gain j)
    (hhi : finNatSum gain ≤ cap) :
    countBool marked * margin ≤ cap := by
  have h1 : countBool marked * margin =
      finNatSum (fun j : Fin b => (if marked j then 1 else 0) * margin) := by
    unfold countBool
    rw [finNatSum_mul_right]
  rw [h1]
  have h2 : finNatSum (fun j : Fin b => (if marked j then 1 else 0) * margin) ≤ finNatSum gain := by
    apply finNatSum_le
    intro j
    cases hm : marked j
    · simp
    · simp only [↓reduceIte, Nat.one_mul]
      exact hlo j hm
  exact Nat.le_trans h2 hhi

/-- Hybrid block predictor: uses witness `desc j` on close blocks (`isClose j = true`),
the better constant bit `majorityBit` on non-close blocks, and exact literal bits on the tail! -/
def hybridBlockPredictor {b m r D : Nat} (hm : 0 < m)
    (Y : Fin (b * m + r) -> Bool)
    (ev : Fin D -> Fin m -> Bool)
    (isClose : Fin b -> Bool)
    (desc : Fin b -> Fin D) : Fin (b * m + r) -> Bool :=
  fun pos =>
    if h : pos.val < b * m then
      let j : Fin b := ⟨pos.val / m, Nat.div_lt_of_lt_mul (Nat.mul_comm b m ▸ h)⟩
      let i : Fin m := ⟨pos.val % m, Nat.mod_lt _ hm⟩
      if isClose j then ev (desc j) i else majorityBit (tableBlock Y j)
    else
      Y pos

/-- Exact block + tail decomposition of `agreeCount` on `Fin (b * m + r)`. -/
theorem agreeCount_hybrid_decomp {b m r D : Nat} (hm : 0 < m)
    (Y : Fin (b * m + r) -> Bool)
    (ev : Fin D -> Fin m -> Bool)
    (isClose : Fin b -> Bool)
    (desc : Fin b -> Fin D) :
    agreeCount Y (hybridBlockPredictor hm Y ev isClose desc) =
      finNatSum (fun j : Fin b =>
        if isClose j then agreeCount (tableBlock Y j) (ev (desc j))
        else agreeCount (tableBlock Y j) (fun _ => majorityBit (tableBlock Y j))) + r := by
  unfold agreeCount countBool
  rw [finNatSum_split]
  congr 1
  · rw [finNatSum_mul_index]
    apply finNatSum_congr; intro j
    have hinner :
        (fun i : Fin m =>
          if Y ⟨j.val * m + i.val, by
              have h1 : (j.val + 1) * m ≤ b * m := Nat.mul_le_mul_right m j.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1; have := i.isLt; omega⟩ ==
             hybridBlockPredictor hm Y ev isClose desc ⟨j.val * m + i.val, by
              have h1 : (j.val + 1) * m ≤ b * m := Nat.mul_le_mul_right m j.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1; have := i.isLt; omega⟩
          then 1 else 0) =
        (fun i : Fin m =>
          if tableBlock Y j i == (if isClose j then ev (desc j) i else majorityBit (tableBlock Y j))
          then 1 else 0) := by
      funext i
      unfold hybridBlockPredictor tableBlock
      have hlt : j.val * m + i.val < b * m := by
        have h1 : (j.val + 1) * m ≤ b * m := Nat.mul_le_mul_right m j.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; have := i.isLt; omega
      rw [dif_pos hlt]
      have hdiv : (j.val * m + i.val) / m = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      have hmod : (j.val * m + i.val) % m = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      have hj : (⟨(j.val * m + i.val) / m, Nat.div_lt_of_lt_mul (Nat.mul_comm b m ▸ hlt)⟩ : Fin b) = j := by
        ext; exact hdiv
      have hi : (⟨(j.val * m + i.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = i := by
        ext; exact hmod
      rw [hj, hi]
    rw [hinner]
    cases hc : isClose j <;> simp [agreeCount, countBool]
  · have htail :
        (fun k : Fin r =>
          if Y ⟨b * m + k.val, by omega⟩ ==
             hybridBlockPredictor hm Y ev isClose desc ⟨b * m + k.val, by omega⟩
          then 1 else 0) = fun _ => 1 := by
      funext k
      unfold hybridBlockPredictor
      have hnlt : ¬ (b * m + k.val < b * m) := by omega
      rw [dif_neg hnlt]
      simp
    rw [htail, finNatSum_const, Nat.mul_one]

/--
**Concatenated Block-Decoder Aggregate Agreement Theorem!**

If every close block (`isClose j = true`) has witness agreement
`2 * agreeCount (tableBlock Y j) (ev (desc j)) >= m + 2 * gap`
(i.e. `>= 1/2 + lambda`), then `hybridBlockPredictor` achieves total agreement:
**`2 * agreeCount Y (hybridBlockPredictor ...) >= (b * m + r) + 2 * closeCount * gap + r`**!
-/
theorem concatenated_block_decoder_agreement {b m r D : Nat} (hm : 0 < m)
    (Y : Fin (b * m + r) -> Bool)
    (ev : Fin D -> Fin m -> Bool)
    (isClose : Fin b -> Bool)
    (desc : Fin b -> Fin D)
    (gap : Nat)
    (hclose : ∀ j : Fin b, isClose j = true ->
      m + 2 * gap ≤ 2 * agreeCount (tableBlock Y j) (ev (desc j))) :
    (b * m + r) + 2 * countBool isClose * gap + r ≤
      2 * agreeCount Y (hybridBlockPredictor hm Y ev isClose desc) := by
  rw [agreeCount_hybrid_decomp hm Y ev isClose desc, Nat.mul_add]
  have hsum :
      b * m + 2 * countBool isClose * gap ≤
      2 * finNatSum (fun j : Fin b =>
        if isClose j then agreeCount (tableBlock Y j) (ev (desc j))
        else agreeCount (tableBlock Y j) (fun _ => majorityBit (tableBlock Y j))) := by
    rw [← finNatSum_mul_left]
    have hL : b * m + 2 * countBool isClose * gap =
        finNatSum (fun j : Fin b => m + (if isClose j then 2 * gap else 0)) := by
      rw [finNatSum_add, finNatSum_const]
      congr 1
      have hterm : (fun j : Fin b => if isClose j then 2 * gap else 0) =
          (fun j : Fin b => (if isClose j then 1 else 0) * (2 * gap)) := by
        funext j; cases isClose j <;> simp
      rw [hterm, finNatSum_mul_right]
      unfold countBool
      rw [Nat.mul_comm 2 (finNatSum _), Nat.mul_assoc]
    rw [hL]
    apply finNatSum_le
    intro j
    cases hc : isClose j
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact majority_const_agreement (tableBlock Y j)
    · simp only [↓reduceIte]
      exact hclose j hc
  omega

/--
**Far-Block Fraction Bound & Existence of Almost-All Far Blocks!**

If `hybridBlockPredictor` cannot exceed average-case agreement `1/2 + beta`
(formally `2 * agreeCount <= M + 2 * betaNum`), then the number of close blocks
satisfies **`closeCount * gap <= betaNum`** (i.e., fraction `a <= (beta / lambda) * (M / (b*m))`!).
In particular, whenever `betaNum < b * gap`, there EXISTS a block `j : Fin b`
that is FAR (`2 * agreeCount < m + 2 * gap`) from EVERY witness `d : Fin D`!
-/
theorem far_blocks_bound_from_hard_table {b m r D : Nat} (hm : 0 < m)
    (Y : Fin (b * m + r) -> Bool)
    (ev : Fin D -> Fin m -> Bool)
    (gap betaNum : Nat)
    (havg_hard : ∀ (isClose : Fin b -> Bool) (desc : Fin b -> Fin D),
      2 * agreeCount Y (hybridBlockPredictor hm Y ev isClose desc) ≤ (b * m + r) + 2 * betaNum) :
    let isCloseExact : Fin b -> Bool := fun j =>
      match findFirst (fun d : Fin D => decide (m + 2 * gap ≤ 2 * agreeCount (tableBlock Y j) (ev d))) with
      | some _ => true
      | none => false
    countBool isCloseExact * gap ≤ betaNum ∧
    (betaNum < b * gap ->
      ∃ j : Fin b, ∀ d : Fin D, 2 * agreeCount (tableBlock Y j) (ev d) < m + 2 * gap) := by
  let isCloseExact : Fin b -> Bool := fun j =>
    match findFirst (fun d : Fin D => decide (m + 2 * gap ≤ 2 * agreeCount (tableBlock Y j) (ev d))) with
    | some _ => true
    | none => false
  have hbound : countBool isCloseExact * gap ≤ betaNum := by
    cases D with
    | zero =>
      have hzero : countBool isCloseExact = 0 := by
        unfold countBool
        rw [finNatSum_congr _ (fun _ => 0)]
        · exact finNatSum_zero
        · intro j; rfl
      rw [hzero, Nat.zero_mul]; exact Nat.zero_le _
    | succ D' =>
      let desc : Fin b -> Fin (D' + 1) := fun j =>
        match findFirst (fun d : Fin (D' + 1) => decide (m + 2 * gap ≤ 2 * agreeCount (tableBlock Y j) (ev d))) with
        | some d => d
        | none => ⟨0, Nat.zero_lt_succ D'⟩
      have hclose : ∀ j : Fin b, isCloseExact j = true ->
          m + 2 * gap ≤ 2 * agreeCount (tableBlock Y j) (ev (desc j)) := by
        intro j hj
        dsimp only [isCloseExact] at hj
        dsimp only [desc]
        cases hfd : findFirst (fun d : Fin (D' + 1) => decide (m + 2 * gap ≤ 2 * agreeCount (tableBlock Y j) (ev d))) with
        | none => rw [hfd] at hj; simp at hj
        | some d =>
          have hdec := findFirst_some _ d hfd
          exact of_decide_eq_true hdec
      have hlb := concatenated_block_decoder_agreement hm Y ev isCloseExact desc gap hclose
      have hub := havg_hard isCloseExact desc
      rw [Nat.mul_assoc] at hlb
      omega
  refine ⟨hbound, fun hlt => ?_⟩
  have hcnt_lt : countBool isCloseExact < b := by
    by_cases hge : b ≤ countBool isCloseExact
    · have := Nat.mul_le_mul_right gap hge
      omega
    · omega
  obtain ⟨j, hj⟩ := exists_false_of_countBool_lt isCloseExact hcnt_lt
  refine ⟨j, fun d => ?_⟩
  dsimp only [isCloseExact] at hj
  cases hfd : findFirst (fun d0 : Fin D => decide (m + 2 * gap ≤ 2 * agreeCount (tableBlock Y j) (ev d0))) with
  | some _ => rw [hfd] at hj; simp at hj
  | none =>
    have hfalse := findFirst_none _ hfd d
    have hnot : ¬ (m + 2 * gap ≤ 2 * agreeCount (tableBlock Y j) (ev d)) :=
      of_decide_eq_false hfalse
    omega

-- ============================================================================
-- Section 4: Constructive Lautemann Shift-Covering Theorem (Sigma_2 Amplification)
-- ============================================================================

theorem xor_lt_pow2 {l : Nat} (a b : Nat) (ha : a < 2 ^ l) (hb : b < 2 ^ l) :
    (a ^^^ b) < 2 ^ l := by
  exact Nat.xor_lt_two_pow ha hb

/-- XOR shift on the `l`-bit coin cube `Fin (2^l)`. -/
def xorCube {l : Nat} (a b : Fin (2 ^ l)) : Fin (2 ^ l) :=
  ⟨a.val ^^^ b.val, xor_lt_pow2 a.val b.val a.isLt b.isLt⟩

theorem xorCube_involutive {l : Nat} (a z : Fin (2 ^ l)) :
    xorCube (xorCube a z) z = a := by
  ext
  change (a.val ^^^ z.val) ^^^ z.val = a.val
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Helper: splitting `finNatSum` on `Fin (2^(l+1))` into even (`2*t`) and odd (`2*t+1`). -/
theorem finNatSum_pow2_succ {l : Nat} (f : Fin (2 ^ (l + 1)) -> Nat) :
    finNatSum f =
      finNatSum (fun t : Fin (2 ^ l) => f ⟨2 * t.val, by have := t.isLt; rw [Nat.pow_succ]; omega⟩) +
      finNatSum (fun t : Fin (2 ^ l) => f ⟨2 * t.val + 1, by have := t.isLt; rw [Nat.pow_succ]; omega⟩) := by
  suffices hgen : ∀ (k : Nat) (g : Fin (2 * k) -> Nat),
      finNatSum g =
        finNatSum (fun t : Fin k => g ⟨2 * t.val, by omega⟩) +
        finNatSum (fun t : Fin k => g ⟨2 * t.val + 1, by omega⟩) by
    have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [Nat.pow_succ, Nat.mul_comm]
    let g : Fin (2 * 2 ^ l) -> Nat := fun i => f ⟨i.val, by omega⟩
    rw [finNatSum_cast hpow f g (fun _ => rfl), hgen (2 ^ l) g]
  intro k
  induction k with
  | zero => intro g; rfl
  | succ k ih =>
    intro g
    have hm : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    let g' : Fin ((2 * k + 1) + 1) -> Nat := fun i => g ⟨i.val, by omega⟩
    rw [finNatSum_cast hm g g' (fun _ => rfl)]
    let gtail : Fin (2 * k) -> Nat := fun i => g ⟨i.val + 2, by omega⟩
    have hpeel : finNatSum g' = g ⟨0, by omega⟩ + (g ⟨1, by omega⟩ + finNatSum gtail) := rfl
    rw [hpeel, ih gtail]
    have hL : finNatSum (fun t : Fin (k + 1) => g ⟨2 * t.val, by omega⟩) =
        g ⟨0, by omega⟩ + finNatSum (fun t : Fin k => gtail ⟨2 * t.val, by omega⟩) := by
      change g ⟨0, by omega⟩ + finNatSum (fun t : Fin k => g ⟨2 * (t.val + 1), by omega⟩) = _
      congr 1
    have hR : finNatSum (fun t : Fin (k + 1) => g ⟨2 * t.val + 1, by omega⟩) =
        g ⟨1, by omega⟩ + finNatSum (fun t : Fin k => gtail ⟨2 * t.val + 1, by omega⟩) := by
      change g ⟨1, by omega⟩ + finNatSum (fun t : Fin k => g ⟨2 * (t.val + 1) + 1, by omega⟩) = _
      congr 1
    rw [hL, hR]; omega

theorem xor_two_mul_even (a b : Nat) : (2 * a) ^^^ (2 * b) = 2 * (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    have hA : Nat.testBit (2 * a) (j + 1) = Nat.testBit a j := by
      rw [Nat.testBit_succ]; congr 1; omega
    have hB : Nat.testBit (2 * b) (j + 1) = Nat.testBit b j := by
      rw [Nat.testBit_succ]; congr 1; omega
    have hC : Nat.testBit (2 * (a ^^^ b)) (j + 1) = Nat.testBit (a ^^^ b) j := by
      rw [Nat.testBit_succ]; congr 1; omega
    rw [hA, hB, hC, Nat.testBit_xor]

theorem xor_two_mul_odd_left (a b : Nat) : (2 * a + 1) ^^^ (2 * b) = 2 * (a ^^^ b) + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero => simp [Nat.testBit_zero, Nat.add_mod]
  | succ j =>
    have hA : Nat.testBit (2 * a + 1) (j + 1) = Nat.testBit a j := by
      rw [Nat.testBit_succ]; congr 1; omega
    have hB : Nat.testBit (2 * b) (j + 1) = Nat.testBit b j := by
      rw [Nat.testBit_succ]; congr 1; omega
    have hC : Nat.testBit (2 * (a ^^^ b) + 1) (j + 1) = Nat.testBit (a ^^^ b) j := by
      rw [Nat.testBit_succ]; congr 1; omega
    rw [hA, hB, hC, Nat.testBit_xor]

theorem xor_two_mul_odd_right (a b : Nat) : (2 * a) ^^^ (2 * b + 1) = 2 * (a ^^^ b) + 1 := by
  rw [Nat.xor_comm, xor_two_mul_odd_left, Nat.xor_comm]

theorem xor_two_mul_both_odd (a b : Nat) : (2 * a + 1) ^^^ (2 * b + 1) = 2 * (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero => simp [Nat.testBit_zero, Nat.add_mod]
  | succ j =>
    have hA : Nat.testBit (2 * a + 1) (j + 1) = Nat.testBit a j := by
      rw [Nat.testBit_succ]; congr 1; omega
    have hB : Nat.testBit (2 * b + 1) (j + 1) = Nat.testBit b j := by
      rw [Nat.testBit_succ]; congr 1; omega
    have hC : Nat.testBit (2 * (a ^^^ b)) (j + 1) = Nat.testBit (a ^^^ b) j := by
      rw [Nat.testBit_succ]; congr 1; omega
    rw [hA, hB, hC, Nat.testBit_xor]

/-- Exact XOR translation invariance of sums on `Fin (2^l)`:
`sum_x f (x ^^^ z) = sum_x f x`! -/
theorem finNatSum_xor_invariance : ∀ {l : Nat} (f : Fin (2 ^ l) -> Nat) (z : Fin (2 ^ l)),
    finNatSum (fun x : Fin (2 ^ l) => f (xorCube x z)) = finNatSum f
  | 0, f, z => by
    have hz : z = ⟨0, by decide⟩ := by ext; exact Nat.lt_one_iff.mp z.isLt
    subst hz
    change f ⟨0 ^^^ 0, _⟩ + 0 = f ⟨0, _⟩ + 0
    rfl
  | l + 1, f, z => by
    rw [finNatSum_pow2_succ, finNatSum_pow2_succ]
    let z0 := z.val / 2
    have hz0 : z0 < 2 ^ l := by
      have hzLt : z.val < 2 ^ l * 2 := by rw [← Nat.pow_succ]; exact z.isLt
      omega
    have hz_cases : z.val = 2 * z0 ∨ z.val = 2 * z0 + 1 := by omega
    rcases hz_cases with hze | hzo
    · -- z even: even maps to even, odd maps to odd!
      have hE : (fun t : Fin (2 ^ l) => f (xorCube ⟨2 * t.val, by have := t.isLt; rw [Nat.pow_succ]; omega⟩ z)) =
          (fun t : Fin (2 ^ l) => f ⟨2 * (xorCube t ⟨z0, hz0⟩).val, by have := (xorCube t ⟨z0, hz0⟩).isLt; rw [Nat.pow_succ]; omega⟩) := by
        funext t; congr 1; apply Fin.ext; dsimp [xorCube]; rw [hze, xor_two_mul_even]
      have hO : (fun t : Fin (2 ^ l) => f (xorCube ⟨2 * t.val + 1, by have := t.isLt; rw [Nat.pow_succ]; omega⟩ z)) =
          (fun t : Fin (2 ^ l) => f ⟨2 * (xorCube t ⟨z0, hz0⟩).val + 1, by have := (xorCube t ⟨z0, hz0⟩).isLt; rw [Nat.pow_succ]; omega⟩) := by
        funext t; congr 1; apply Fin.ext; dsimp [xorCube]; rw [hze, xor_two_mul_odd_left]
      rw [hE, hO]
      rw [finNatSum_xor_invariance (fun t : Fin (2 ^ l) => f ⟨2 * t.val, by have := t.isLt; rw [Nat.pow_succ]; omega⟩) ⟨z0, hz0⟩]
      rw [finNatSum_xor_invariance (fun t : Fin (2 ^ l) => f ⟨2 * t.val + 1, by have := t.isLt; rw [Nat.pow_succ]; omega⟩) ⟨z0, hz0⟩]
    · -- z odd: even maps to odd, odd maps to even!
      have hE : (fun t : Fin (2 ^ l) => f (xorCube ⟨2 * t.val, by have := t.isLt; rw [Nat.pow_succ]; omega⟩ z)) =
          (fun t : Fin (2 ^ l) => f ⟨2 * (xorCube t ⟨z0, hz0⟩).val + 1, by have := (xorCube t ⟨z0, hz0⟩).isLt; rw [Nat.pow_succ]; omega⟩) := by
        funext t; congr 1; apply Fin.ext; dsimp [xorCube]; rw [hzo, xor_two_mul_odd_right]
      have hO : (fun t : Fin (2 ^ l) => f (xorCube ⟨2 * t.val + 1, by have := t.isLt; rw [Nat.pow_succ]; omega⟩ z)) =
          (fun t : Fin (2 ^ l) => f ⟨2 * (xorCube t ⟨z0, hz0⟩).val, by have := (xorCube t ⟨z0, hz0⟩).isLt; rw [Nat.pow_succ]; omega⟩) := by
        funext t; congr 1; apply Fin.ext; dsimp [xorCube]; rw [hzo, xor_two_mul_both_odd]
      rw [hE, hO]
      rw [finNatSum_xor_invariance (fun t : Fin (2 ^ l) => f ⟨2 * t.val + 1, by have := t.isLt; rw [Nat.pow_succ]; omega⟩) ⟨z0, hz0⟩]
      rw [finNatSum_xor_invariance (fun t : Fin (2 ^ l) => f ⟨2 * t.val, by have := t.isLt; rw [Nat.pow_succ]; omega⟩) ⟨z0, hz0⟩]
      exact Nat.add_comm _ _

theorem countBool_xor_invariance {l : Nat} (A : Fin (2 ^ l) -> Bool) (z : Fin (2 ^ l)) :
    countBool (fun x => A (xorCube x z)) = countBool A :=
  finNatSum_xor_invariance (fun x => if A x then 1 else 0) z

/-- Does an `h`-tuple of shifts `shifts : Fin h -> Fin (2^l)` cover coin string `z`? -/
def coveredByShifts {l h : Nat} (A : Fin (2 ^ l) -> Bool)
    (shifts : Fin h -> Fin (2 ^ l)) (z : Fin (2 ^ l)) : Bool :=
  match findFirst (fun idx : Fin h => A (xorCube z (shifts idx))) with
  | some _ => true
  | none => false

theorem coveredByShifts_true_iff {l h : Nat} (A : Fin (2 ^ l) -> Bool)
    (shifts : Fin h -> Fin (2 ^ l)) (z : Fin (2 ^ l)) :
    coveredByShifts A shifts z = true ↔ ∃ idx : Fin h, A (xorCube z (shifts idx)) = true := by
  unfold coveredByShifts
  cases hf : findFirst (fun idx : Fin h => A (xorCube z (shifts idx))) with
  | some idx =>
    simp only [true_iff]
    exact ⟨idx, findFirst_some _ idx hf⟩
  | none =>
    constructor
    · intro h; simp at h
    · intro ⟨idx, hidx⟩
      have hfl := findFirst_none _ hf idx
      rw [hidx] at hfl; exact absurd hfl (by decide)

theorem countBool_covered_le_mul {l h : Nat} (A : Fin (2 ^ l) -> Bool)
    (shifts : Fin h -> Fin (2 ^ l)) :
    countBool (coveredByShifts A shifts) ≤ h * countBool A := by
  induction h with
  | zero =>
    have h0 : countBool (coveredByShifts A shifts) = 0 := by
      unfold countBool
      rw [finNatSum_congr _ (fun _ => 0)]
      · exact finNatSum_zero
      · intro z; simp [coveredByShifts, findFirst]
    rw [h0]; exact Nat.zero_le _
  | succ h ih =>
    have hsub : ∀ z : Fin (2 ^ l),
        (if coveredByShifts A shifts z then 1 else 0) ≤
        (if A (xorCube z (shifts ⟨0, Nat.zero_lt_succ h⟩)) then 1 else 0) +
        (if coveredByShifts A (fun i : Fin h => shifts i.succ) z then 1 else 0) := by
      intro z
      cases hc : coveredByShifts A shifts z
      · simp
      · obtain ⟨idx, hidx⟩ := (coveredByShifts_true_iff A shifts z).mp hc
        cases idx using Fin.cases with
        | zero =>
          change A (xorCube z (shifts ⟨0, Nat.zero_lt_succ h⟩)) = true at hidx
          rw [hidx]; simp
        | succ idx' =>
          have htail : coveredByShifts A (fun i : Fin h => shifts i.succ) z = true :=
            (coveredByShifts_true_iff A (fun i => shifts i.succ) z).mpr ⟨idx', hidx⟩
          rw [htail]; simp
    have hsum : countBool (coveredByShifts A shifts) ≤
        countBool (fun z => A (xorCube z (shifts ⟨0, Nat.zero_lt_succ h⟩))) +
        countBool (coveredByShifts A (fun i : Fin h => shifts i.succ)) := by
      unfold countBool
      rw [← finNatSum_add]
      exact finNatSum_le _ _ hsub
    rw [countBool_xor_invariance A (shifts ⟨0, Nat.zero_lt_succ h⟩)] at hsum
    have ih' := ih (fun i : Fin h => shifts i.succ)
    rw [Nat.succ_mul]
    omega

/--
**Lautemann Soundness (High-Agreement / Small Accepting Set `A`):**

If `h * countBool A < 2^l` (i.e. `h * delta < 1`), then NO `h`-tuple of shifts
`shifts : Fin h -> Fin (2^l)` can cover all of `Fin (2^l)`!
-/
theorem lautemann_small_set_cannot_cover {l h : Nat} (A : Fin (2 ^ l) -> Bool)
    (hsmall : h * countBool A < 2 ^ l)
    (shifts : Fin h -> Fin (2 ^ l)) :
    ∃ z : Fin (2 ^ l), coveredByShifts A shifts z = false := by
  have hlt : countBool (coveredByShifts A shifts) < 2 ^ l :=
    Nat.lt_of_le_of_lt (countBool_covered_le_mul A shifts) hsmall
  exact exists_false_of_countBool_lt (coveredByShifts A shifts) hlt

theorem pow2_pos (l : Nat) : 0 < 2 ^ l := by
  induction l with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Decode an index `u : Fin ((2^l)^h)` into an `h`-tuple of shifts `Fin h -> Fin (2^l)`. -/
def decodeShifts (l : Nat) : ∀ {h : Nat}, Fin ((2 ^ l) ^ h) -> Fin h -> Fin (2 ^ l)
  | 0, _, idx => Fin.elim0 idx
  | h + 1, u, idx =>
    let q : Fin ((2 ^ l) ^ h) := ⟨u.val / 2 ^ l,
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact u.isLt)⟩
    let r : Fin (2 ^ l) := ⟨u.val % 2 ^ l, Nat.mod_lt _ (pow2_pos l)⟩
    if _ : idx.val = 0 then r
    else decodeShifts l q ⟨idx.val - 1, by omega⟩

theorem decodeShifts_step_zero {l h : Nat} (u : Fin ((2 ^ l) ^ (h + 1))) :
    decodeShifts l u ⟨0, Nat.zero_lt_succ h⟩ = ⟨u.val % 2 ^ l, Nat.mod_lt _ (pow2_pos l)⟩ := rfl

theorem decodeShifts_step_succ {l h : Nat} (u : Fin ((2 ^ l) ^ (h + 1))) (j : Fin h) :
    decodeShifts l u j.succ =
      decodeShifts l ⟨u.val / 2 ^ l, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact u.isLt)⟩ j := by
  change (if _ : j.succ.val = 0 then (⟨u.val % 2 ^ l, Nat.mod_lt _ (pow2_pos l)⟩ : Fin (2 ^ l)) else
      decodeShifts l ⟨u.val / 2 ^ l, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact u.isLt)⟩ ⟨j.succ.val - 1, by omega⟩) = _
  have hne : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
  rw [dif_neg hne]
  congr 1

/-- Exact count of `h`-tuples of shifts `u : Fin ((2^l)^h)` that MISS a fixed `z : Fin (2^l)`
equals `(countBool (fun x => !A x)) ^ h`! -/
theorem count_tuples_missing_z {l : Nat} (A : Fin (2 ^ l) -> Bool) (z : Fin (2 ^ l)) :
    ∀ h : Nat,
      finNatSum (fun u : Fin ((2 ^ l) ^ h) =>
        if coveredByShifts A (decodeShifts l u) z then 0 else 1) =
      (countBool (fun x => !A x)) ^ h
  | 0 => by
    change (if coveredByShifts A (decodeShifts l ⟨0, by simp⟩) z then 0 else 1) + 0 = 1
    simp [coveredByShifts, findFirst]
  | h + 1 => by
    have hpow : (2 ^ l) ^ (h + 1) = (2 ^ l) ^ h * 2 ^ l := Nat.pow_succ (2 ^ l) h
    have hpos : 0 < 2 ^ l := pow2_pos l
    have hidx_lt : ∀ (q : Fin ((2 ^ l) ^ h)) (r : Fin (2 ^ l)),
        q.val * 2 ^ l + r.val < (2 ^ l) ^ (h + 1) := by
      intro q r
      have h1 : (q.val + 1) * 2 ^ l ≤ (2 ^ l) ^ h * 2 ^ l := Nat.mul_le_mul_right _ q.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      have := r.isLt; rw [Nat.pow_succ]; omega
    rw [finNatSum_cast hpow _
      (fun u : Fin ((2 ^ l) ^ h * 2 ^ l) =>
        if coveredByShifts A (decodeShifts l ⟨u.val, by rw [Nat.pow_succ]; exact u.isLt⟩) z then 0 else 1)
      (fun _ => rfl)]
    rw [finNatSum_mul_index]
    have hsplit : ∀ (q : Fin ((2 ^ l) ^ h)) (r : Fin (2 ^ l)),
        (if coveredByShifts A (decodeShifts l ⟨q.val * 2 ^ l + r.val, hidx_lt q r⟩) z then 0 else 1) =
        (if coveredByShifts A (decodeShifts l q) z then 0 else 1) *
        (if !A (xorCube z r) then 1 else 0) := by
      intro q r
      let u : Fin ((2 ^ l) ^ (h + 1)) := ⟨q.val * 2 ^ l + r.val, hidx_lt q r⟩
      have hdiv : u.val / 2 ^ l = q.val := by
        dsimp only [u]
        rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      have hmod : u.val % 2 ^ l = r.val := by
        dsimp only [u]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have h0 : decodeShifts l u ⟨0, Nat.zero_lt_succ h⟩ = r := by
        rw [decodeShifts_step_zero]; ext; exact hmod
      have hsucc : ∀ j : Fin h, decodeShifts l u j.succ = decodeShifts l q j := by
        intro j
        rw [decodeShifts_step_succ]
        have hq : (⟨u.val / 2 ^ l, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact u.isLt)⟩ : Fin ((2 ^ l) ^ h)) = q := by
          ext; exact hdiv
        rw [hq]
      have hiff : coveredByShifts A (decodeShifts l u) z = false ↔
          (coveredByShifts A (decodeShifts l q) z = false ∧ A (xorCube z r) = false) := by
        constructor
        · intro hmiss
          constructor
          · cases hqcov : coveredByShifts A (decodeShifts l q) z
            · rfl
            · obtain ⟨j, hj⟩ := (coveredByShifts_true_iff A (decodeShifts l q) z).mp hqcov
              have hucov : coveredByShifts A (decodeShifts l u) z = true :=
                (coveredByShifts_true_iff A (decodeShifts l u) z).mpr ⟨j.succ, by rw [hsucc j]; exact hj⟩
              rw [hucov] at hmiss; exact absurd hmiss (by decide)
          · cases hrcov : A (xorCube z r)
            · rfl
            · have hucov : coveredByShifts A (decodeShifts l u) z = true :=
                (coveredByShifts_true_iff A (decodeShifts l u) z).mpr ⟨⟨0, Nat.zero_lt_succ h⟩, by rw [h0]; exact hrcov⟩
              rw [hucov] at hmiss; exact absurd hmiss (by decide)
        · intro ⟨hqm, hrm⟩
          cases hucov : coveredByShifts A (decodeShifts l u) z
          · rfl
          · obtain ⟨idx, hidx⟩ := (coveredByShifts_true_iff A (decodeShifts l u) z).mp hucov
            cases idx using Fin.cases with
            | zero =>
              have h0' : decodeShifts l u 0 = r := h0
              rw [h0', hrm] at hidx; exact absurd hidx (by decide)
            | succ j =>
              rw [hsucc j] at hidx
              have hqt : coveredByShifts A (decodeShifts l q) z = true :=
                (coveredByShifts_true_iff A (decodeShifts l q) z).mpr ⟨j, hidx⟩
              rw [hqt] at hqm; exact absurd hqm (by decide)
      cases huc : coveredByShifts A (decodeShifts l u) z <;>
        cases hqc : coveredByShifts A (decodeShifts l q) z <;>
        cases hra : A (xorCube z r)
      · decide
      · exfalso; exact absurd (hiff.mp huc).2 (by rw [hra]; decide)
      · exfalso; exact absurd (hiff.mp huc).1 (by rw [hqc]; decide)
      · exfalso; exact absurd (hiff.mp huc).1 (by rw [hqc]; decide)
      · exfalso; have := hiff.mpr ⟨hqc, hra⟩; rw [huc] at this; exact absurd this (by decide)
      · decide
      · decide
      · decide
    have hstep :
        finNatSum (fun q : Fin ((2 ^ l) ^ h) => finNatSum (fun r : Fin (2 ^ l) =>
          if coveredByShifts A (decodeShifts l ⟨q.val * 2 ^ l + r.val, hidx_lt q r⟩) z then 0 else 1)) =
        finNatSum (fun q : Fin ((2 ^ l) ^ h) => finNatSum (fun r : Fin (2 ^ l) =>
          (if coveredByShifts A (decodeShifts l q) z then 0 else 1) *
          (if !A (xorCube z r) then 1 else 0))) := by
      apply finNatSum_congr; intro q
      apply finNatSum_congr; intro r
      exact hsplit q r
    rw [hstep]
    rw [finNatSum_congr _ _ (fun q => finNatSum_mul_left _ _)]
    rw [finNatSum_mul_right, count_tuples_missing_z A z h]
    have hxor : finNatSum (fun r : Fin (2 ^ l) => if !A (xorCube z r) then 1 else 0) =
        countBool (fun x => !A x) := by
      have hcomm : (fun r : Fin (2 ^ l) => if !A (xorCube z r) then 1 else 0) =
          (fun r : Fin (2 ^ l) => if !A (xorCube r z) then 1 else 0) := by
        funext r
        have hx : xorCube z r = xorCube r z := by ext; exact Nat.xor_comm z.val r.val
        rw [hx]
      rw [hcomm]
      exact countBool_xor_invariance (fun x => !A x) z
    rw [hxor, Nat.pow_succ]

/--
**Lautemann Completeness (Low-Agreement / Large Accepting Set `A`, Constructive Double-Counting!):**

Whenever **`2^l * (countBool (fun x => !A x)) ^ h < (2^l) ^ h`** (i.e. `2^l * delta^h < 1`),
there EXISTS an `h`-tuple of shifts `shifts : Fin h -> Fin (2^l)` that covers
**EVERY** coin string `z : Fin (2^l)`!
-/
theorem lautemann_large_set_exists_cover {l h : Nat} (A : Fin (2 ^ l) -> Bool)
    (hlarge : 2 ^ l * (countBool (fun x => !A x)) ^ h < (2 ^ l) ^ h) :
    ∃ shifts : Fin h -> Fin (2 ^ l), ∀ z : Fin (2 ^ l), coveredByShifts A shifts z = true := by
  -- Double-count uncovered `(u, z)` pairs!
  let missCount : Fin ((2 ^ l) ^ h) -> Nat := fun u =>
    finNatSum (fun z : Fin (2 ^ l) => if coveredByShifts A (decodeShifts l u) z then 0 else 1)
  have hdouble : finNatSum missCount = 2 ^ l * (countBool (fun x => !A x)) ^ h := by
    dsimp only [missCount]
    rw [finNatSum_comm]
    rw [finNatSum_congr _ (fun _ => (countBool (fun x => !A x)) ^ h) (fun z => count_tuples_missing_z A z h)]
    rw [finNatSum_const]
  have hlt : finNatSum missCount < ((2 ^ l) ^ h) * 1 := by
    rw [hdouble, Nat.mul_one]; exact hlarge
  obtain ⟨u, hu⟩ := exists_lt_of_finNatSum_lt missCount hlt
  have hu0 : missCount u = 0 := by omega
  refine ⟨decodeShifts l u, fun z => ?_⟩
  -- If `coveredByShifts ... z = false`, then `missCount u >= 1`, contradiction!
  have hzero_all : ∀ {n : Nat} (f : Fin n -> Nat), finNatSum f = 0 -> ∀ i, f i = 0 := by
    intro n f hf
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      simp only [finNatSum] at hf
      intro i
      cases i using Fin.cases with
      | zero =>
        change f ⟨0, Nat.zero_lt_succ n⟩ = 0
        omega
      | succ j => exact ih (fun k => f k.succ) (by omega) j
  have hfz := hzero_all _ hu0 z
  cases hc : coveredByShifts A (decodeShifts l u) z
  · rw [hc] at hfz; simp at hfz
  · rfl

-- ============================================================================
-- Section 5: Exact Hamming-Ball Union Bound & Unread-Word Covering Radii (s + t*w)
-- ============================================================================

/-- Binomial coefficient `choose n k`. -/
def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Exact Hamming ball volume `ballSize m d = sum_{j <= d} binom m j`. -/
def ballSize (m : Nat) : Nat -> Nat
  | 0 => 1
  | d + 1 => ballSize m d + binom m (d + 1)

/-- Popcount of `m`-bit mask `x`. -/
def popcountBits : Nat -> Nat -> Nat
  | 0, _ => 0
  | m + 1, x => (if x &&& 1 == 1 then 1 else 0) + popcountBits m (x >>> 1)

theorem popcountBits_two_mul (m x : Nat) : popcountBits (m + 1) (2 * x) = popcountBits m x := by
  change (if (2 * x &&& 1 == 1) then 1 else 0) + popcountBits m ((2 * x) >>> 1) = popcountBits m x
  have h1 : (2 * x &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
  have h2 : (2 * x) >>> 1 = x := by rw [Nat.shiftRight_eq_div_pow]; simp
  rw [h1, h2]; simp

theorem popcountBits_two_mul_succ (m x : Nat) :
    popcountBits (m + 1) (2 * x + 1) = 1 + popcountBits m x := by
  change (if ((2 * x + 1) &&& 1 == 1) then 1 else 0) + popcountBits m ((2 * x + 1) >>> 1) =
    1 + popcountBits m x
  have h1 : ((2 * x + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
  have h2 : (2 * x + 1) >>> 1 = x := by rw [Nat.shiftRight_eq_div_pow]; simp; omega
  rw [h1, h2]; simp

/-- Exact count of `m`-bit strings of Hamming weight `k` equals `binom m k`! -/
theorem count_weight_eq_binom : ∀ (m k : Nat),
    countBool (fun x : Fin (2 ^ m) => popcountBits m x.val == k) = binom m k
  | 0, 0 => by decide
  | 0, k + 1 => by
    change (if (0 == k + 1) then 1 else 0) + 0 = 0
    simp
  | m + 1, k => by
    unfold countBool
    rw [finNatSum_pow2_succ]
    have hE : finNatSum (fun t : Fin (2 ^ m) =>
        if (popcountBits (m + 1) (2 * t.val) == k) then 1 else 0) = binom m k := by
      have heq : (fun t : Fin (2 ^ m) => if (popcountBits (m + 1) (2 * t.val) == k) then 1 else 0) =
          (fun t : Fin (2 ^ m) => if (popcountBits m t.val == k) then 1 else 0) := by
        funext t; rw [popcountBits_two_mul]
      rw [heq]; exact count_weight_eq_binom m k
    cases k with
    | zero =>
      have hO : finNatSum (fun t : Fin (2 ^ m) =>
          if (popcountBits (m + 1) (2 * t.val + 1) == 0) then 1 else 0) = 0 := by
        rw [finNatSum_congr _ (fun _ => 0)]
        · exact finNatSum_zero
        · intro t; rw [popcountBits_two_mul_succ]; simp
      rw [hE, hO]; simp [binom]
    | succ k =>
      have hO : finNatSum (fun t : Fin (2 ^ m) =>
          if (popcountBits (m + 1) (2 * t.val + 1) == k + 1) then 1 else 0) = binom m k := by
        have heq : (fun t : Fin (2 ^ m) => if (popcountBits (m + 1) (2 * t.val + 1) == k + 1) then 1 else 0) =
            (fun t : Fin (2 ^ m) => if (popcountBits m t.val == k) then 1 else 0) := by
          funext t
          rw [popcountBits_two_mul_succ]
          have hiff : (1 + popcountBits m t.val == k + 1) = (popcountBits m t.val == k) := by
            cases h1 : (1 + popcountBits m t.val == k + 1) <;> cases h2 : (popcountBits m t.val == k)
            · rfl
            · simp only [beq_iff_eq] at h2; simp only [beq_eq_false_iff_ne] at h1; omega
            · simp only [beq_iff_eq] at h1; simp only [beq_eq_false_iff_ne] at h2; omega
            · rfl
          rw [hiff]
        rw [heq]; exact count_weight_eq_binom m k
      rw [hE, hO]; simp [binom]; omega

/-- Hamming distance between `m`-bit strings `x, y : Fin (2^m)`. -/
def hammingDist (m : Nat) (x y : Fin (2 ^ m)) : Nat :=
  popcountBits m (x.val ^^^ y.val)

/-- Exact count of `m`-bit strings of weight `<= d` equals `ballSize m d`! -/
theorem count_weight_le_eq_ballSize (m : Nat) : ∀ d : Nat,
    countBool (fun x : Fin (2 ^ m) => decide (popcountBits m x.val ≤ d)) = ballSize m d
  | 0 => by
    have heq : (fun x : Fin (2 ^ m) => decide (popcountBits m x.val ≤ 0)) =
        (fun x : Fin (2 ^ m) => popcountBits m x.val == 0) := by
      funext x
      cases h1 : decide (popcountBits m x.val ≤ 0) <;> cases h2 : (popcountBits m x.val == 0)
      · rfl
      · simp only [beq_iff_eq] at h2; simp only [decide_eq_false_iff_not] at h1; omega
      · simp only [decide_eq_true_eq] at h1; simp only [beq_eq_false_iff_ne] at h2; omega
      · rfl
    rw [heq, count_weight_eq_binom m 0]
    simp [ballSize, binom]
  | d + 1 => by
    unfold ballSize
    rw [← count_weight_le_eq_ballSize m d, ← count_weight_eq_binom m (d + 1)]
    unfold countBool
    rw [← finNatSum_add]
    apply finNatSum_congr; intro x
    by_cases hle : popcountBits m x.val ≤ d
    · have hle1 : popcountBits m x.val ≤ d + 1 := by omega
      have hne : (popcountBits m x.val == d + 1) = false := beq_false_of_ne (by omega)
      simp [hle, hle1, hne]
    · by_cases heq : popcountBits m x.val = d + 1
      · simp [hle, heq]
      · have hnle1 : ¬ (popcountBits m x.val ≤ d + 1) := by omega
        have hne : (popcountBits m x.val == d + 1) = false := beq_false_of_ne heq
        simp [hle, hnle1, hne]

/-- Exact translation-invariant Hamming ball volume around ANY center `c : Fin (2^m)`! -/
theorem hammingBall_count_exact (m d : Nat) (c : Fin (2 ^ m)) :
    countBool (fun y : Fin (2 ^ m) => decide (hammingDist m c y ≤ d)) = ballSize m d := by
  have hcomm : (fun y : Fin (2 ^ m) => decide (hammingDist m c y ≤ d)) =
      (fun y : Fin (2 ^ m) => decide (popcountBits m (xorCube y c).val ≤ d)) := by
    funext y; unfold hammingDist xorCube; dsimp; rw [Nat.xor_comm c.val y.val]
  rw [hcomm, countBool_xor_invariance (fun x => decide (popcountBits m x.val ≤ d)) c]
  exact count_weight_le_eq_ballSize m d

/--
**Exact Hamming-Ball Covering-Radius Omission Theorem!**

For ANY family of `K` strings `code : Fin K -> Fin (2^m)`, if
**`K * ballSize m d < 2^m`**, then there constructively EXISTS a target
`y : Fin (2^m)` at Hamming distance **`> d`** from EVERY string `code i`!
-/
theorem covering_radius_omission {m K d : Nat}
    (code : Fin K -> Fin (2 ^ m))
    (hsmall : K * ballSize m d < 2 ^ m) :
    ∃ y : Fin (2 ^ m), ∀ i : Fin K, d < hammingDist m (code i) y := by
  let nearAny : Fin (2 ^ m) -> Bool := fun y =>
    match findFirst (fun i : Fin K => decide (hammingDist m (code i) y ≤ d)) with
    | some _ => true
    | none => false
  -- Union bound: `countBool nearAny <= sum_i ballSize m d = K * ballSize m d < 2^m`.
  have hpoint : ∀ y : Fin (2 ^ m),
      (if nearAny y then 1 else 0) ≤
      finNatSum (fun i : Fin K => if decide (hammingDist m (code i) y ≤ d) then 1 else 0) := by
    intro y
    dsimp only [nearAny]
    cases hf : findFirst (fun i : Fin K => decide (hammingDist m (code i) y ≤ d)) with
    | none => exact Nat.zero_le _
    | some i0 =>
      have hi0 := findFirst_some _ i0 hf
      have hge1 : ∀ {n : Nat} (f : Fin n -> Nat) (k : Fin n), f k ≤ finNatSum f := by
        intro n f k
        induction n with
        | zero => exact Fin.elim0 k
        | succ n ih =>
          simp only [finNatSum]
          cases k using Fin.cases with
          | zero => exact Nat.le_add_right _ _
          | succ k' => exact Nat.le_trans (ih (fun t => f t.succ) k') (Nat.le_add_left _ _)
      have h1 := hge1 (fun i : Fin K => if decide (hammingDist m (code i) y ≤ d) then 1 else 0) i0
      rw [hi0] at h1
      simpa using h1
  have hub : countBool nearAny ≤ K * ballSize m d := by
    unfold countBool
    calc
      finNatSum (fun y => if nearAny y then 1 else 0)
          ≤ finNatSum (fun y => finNatSum (fun i : Fin K =>
              if decide (hammingDist m (code i) y ≤ d) then 1 else 0)) :=
            finNatSum_le _ _ hpoint
      _ = finNatSum (fun i : Fin K => finNatSum (fun y : Fin (2 ^ m) =>
              if decide (hammingDist m (code i) y ≤ d) then 1 else 0)) :=
            finNatSum_comm _
      _ = finNatSum (fun _ : Fin K => ballSize m d) :=
            finNatSum_congr _ _ (fun i => hammingBall_count_exact m d (code i))
      _ = K * ballSize m d := finNatSum_const _
  have hlt : countBool nearAny < 2 ^ m := Nat.lt_of_le_of_lt hub hsmall
  obtain ⟨y, hy⟩ := exists_false_of_countBool_lt nearAny hlt
  refine ⟨y, fun i => ?_⟩
  dsimp only [nearAny] at hy
  cases hf : findFirst (fun k : Fin K => decide (hammingDist m (code k) y ≤ d)) with
  | some _ => rw [hf] at hy; simp at hy
  | none =>
    have hfl := findFirst_none _ hf i
    have hnot : ¬ (hammingDist m (code i) y ≤ d) := of_decide_eq_false hfl
    omega

/--
**Minimax Unread-Word + Seed Budget (`s + t * w`) — Upper Omission Direction:**

After observing all `L - t` inspected words, the `t` unread `w`-bit words and `s`
external seed bits take at most `2^(s + t * w)` joint values (`Fin (2^(s + t*w))`).
Whenever `2^(s + t * w) * ballSize m d < 2^m`, there EXISTS an `m`-bit output `y`
that avoids Hamming radius `d` against ALL completions and ALL seeds simultaneously!
-/
theorem minimax_unread_word_avoidance {m s t w d : Nat}
    (evAfterObs : Fin (2 ^ (s + t * w)) -> Fin (2 ^ m))
    (hsmall : 2 ^ (s + t * w) * ballSize m d < 2 ^ m) :
    ∃ y : Fin (2 ^ m), ∀ cfg : Fin (2 ^ (s + t * w)), d < hammingDist m (evAfterObs cfg) y :=
  covering_radius_omission evAfterObs hsmall

/--
**Constructive Unread-Word + Seed Coupling (`s + t * w`) — Lower Hit Direction:**

Suppose a deterministic `m`-bit algorithm leaves `t` input words unread on an input
`x_base`, so its output `y = alg(x)` is IDENTICAL on every completion `comp : Fin (2^(t*w))`
of those `t` unread words. Suppose further that an indexed family `C(comp, seed)`
combines the `t` unread words with `s` seed bits surjectively onto all `2^(s + t * w)`
covering codes `cover : Fin (2^(s + t*w)) -> Fin (2^m)` (e.g., via Vandermonde
moments over `GF(2^w)`!). If `cover` has covering radius `d` (hits every target
within Hamming distance `<= d`), then SOME actual completion `comp` and seed `u`
hit `alg(comp)` within Hamming distance `<= d`!
-/
theorem unread_words_couple_with_seed_budget {m s t w d : Nat}
    (alg : Fin (2 ^ (t * w)) -> Fin (2 ^ m))
    (y0 : Fin (2 ^ m))
    (hunread : ∀ comp : Fin (2 ^ (t * w)), alg comp = y0)
    (cover : Fin (2 ^ (s + t * w)) -> Fin (2 ^ m))
    (hcover : ∀ y : Fin (2 ^ m), ∃ a : Fin (2 ^ (s + t * w)), hammingDist m (cover a) y ≤ d)
    (momentSeedMap : Fin (2 ^ (t * w)) -> Fin (2 ^ s) -> Fin (2 ^ (s + t * w)))
    (hsurj : ∀ a : Fin (2 ^ (s + t * w)),
      ∃ (comp : Fin (2 ^ (t * w))) (seed : Fin (2 ^ s)), momentSeedMap comp seed = a) :
    ∃ (comp : Fin (2 ^ (t * w))) (seed : Fin (2 ^ s)),
      hammingDist m (cover (momentSeedMap comp seed)) (alg comp) ≤ d := by
  obtain ⟨a, ha⟩ := hcover y0
  obtain ⟨comp, seed, hcs⟩ := hsurj a
  refine ⟨comp, seed, ?_⟩
  rw [hcs, hunread comp]
  exact ha

-- ============================================================================
-- Section 6: Live Kernel-Decided Witnesses
-- ============================================================================

theorem sample_whole_output_avoidance_witnesses :
    ballSize 4 1 = 5 ∧
    ballSize 8 2 = 37 ∧
    ballSize 10 2 = 56 ∧
    2 ^ 4 * 1 ^ 4 < (2 ^ 4) ^ 4 ∧
    binaryPrefixSearch (fun lo len => decide (lo ≤ 11 ∧ 11 < lo + len)) 4 0 = 11 := by
  decide

end WholeOutputAvoidance
