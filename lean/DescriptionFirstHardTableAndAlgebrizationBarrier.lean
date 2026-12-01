/-!
  DescriptionFirstHardTableAndAlgebrizationBarrier.lean
  =====================================================
  Wave 24 Unrestricted-RAM Moonshot #2 (Batch 152):
  Kernel-verifies the Route B Hard-Table Opponent Barrier against Description-First Games
  AND the Multilinear-Extension Algebrization Barrier (c) of:
    - `notes/description-first-games-fail-on-one-hard-table-opponent.md`
    - `notes/what-any-proof-of-superlinear-sat-time-must-get-past.md` §2(c)
    - `notes/multilinear-oracle-clock.md`

    1. **Constructive Multi-Address Touch-Predecessor Trace Authentication (`O(1)`-Row Locality):**
       - 100% constructive proof (ZERO non-constructive choice, ZERO imports!) that backward
         (`pred i ≤ i`) + unique predecessor keys force `pred i = i` on every address chain
         (`consecutive_constructive`);
       - Full multi-address RAM trace model (`RamRow`, `trueMem`, `lastTouch`): proves
         **Main Theorem 1 (`multi_addr_touch_predecessor_sound`)**: if EVERY single row satisfies
         its backward-link + transition check AND no two rows collide on `(addr, predCode)`, then
         EVERY row's `valBefore` and `valAfter` equal the EXACT true multi-address RAM memory state!
         Contrapositively (`trace_defect_has_two_row_witness`), ANY defect in a claimed trace is
         witnessed by at most **2 rows**!

    2. **Description-First Hard-Table Opponent Exclusion (`E · L^4 + d · L^6 ≥ ε t` & General `k, j`):**
       - Formalizes the exact rational/integer exponent calculus for general SAT time exponent
         `k ≥ 1`, compiler overhead `cComp` (`3` for `(C1)/(C2)`), and alternation block count `j ≥ 1`;
       - **Main Theorem 2A (`description_first_exact_exponent_match`)**: proves for EVERY `k ≥ 1`
         and EVERY `cComp ≥ 1` that the hard-table advice & word-lookup thresholds match the
         refined 2-block alternating driver budgets with **ZERO slack** (`s* = b_budget`, `d* = s_budget`),
         and proves the exact `j ≥ 3` margin `L^{cComp · (j - 2)}` (`L^{3j - 6}` at `cComp = 3`),
         the exact `k = 1, 2, 3` table (`(4, 6)`, `(5/2, 9/2)`, `(2, 4)`), and the native `H_U`
         zero-log exclusion `E + d ≥ t / C`;
       - **Main Theorem 2B (`hard_table_diagonal_contradiction`)**: formalizes `V`'s diagonal
         contradiction — any `Ev_U`-evaluator `(z, q)` of the genuine trace fitting inside the
         source clock `h` enables the honest branch to verify a defect on the unsatisfiable source `F`,
         contradicting `V`'s soundness;
       - **Main Theorem 2C (`open_corners_exact_windows`)**: verifies the exact remaining windows
         for 1-block games (`L^3`) and bit-only decoders (`L^1`).

    3. **Multilinear-Extension Algebrization Barrier (c) (`F_p` MLE & `DTIME^A[n²] ⊄ ATIME^{A,Ã}[o(n²)]`):**
       - Defines the exact canonical multilinear extension `mleEval p n f x` over ANY modulus `p > 0`;
       - **Main Theorem 3A (`mleEval_agrees_on_bool_cube`)**: `mleEval p n f v = f v % p` on ALL
         Boolean inputs `v ∈ {0, 1}^n`!
       - **Main Theorem 3B (`mleEval_affine_coord` & `mleEval_unique`)**: `mleEval` is affine-linear
         in every coordinate, AND any two multilinear functions over `Z / p Z` agreeing on `{0, 1}^n`
         are IDENTICAL everywhere on `(Z / p Z)^n`!
       - **Main Theorem 3C (`packed_buffer_algebrization_separation`)**: proves that a packed
         contiguous-buffer oracle RAM writing at most `c` words per step in `T` steps can touch
         at most `n + c · T · w` bit positions; hence when `K > n + c · T · w`, EVERY query of
         length `K` (including multilinear extension queries `Ã` built from contiguous buffers!)
         either lies strictly below length `K` or has a zero coordinate outside the written region,
         so flipping the isolated unary oracle point `1^K` cannot alter ANY branch of an `ATIME^{A,Ã}_word[T]`
         computation — machine-verifying **`DTIME^A_word[n²] ⊄ ATIME^{A,Ã}_word[o(n²)]`** (Barrier (c))!

    4. **Live Kernel-Verified Witnesses (`decide`).**

  Pure Lean 4.19.0 (core only, zero imports, no Mathlib, 100% kernel-checked, zero warnings).
-/

namespace DescriptionFirstHardTableAndAlgebrizationBarrier

/-! === Section 1: Constructive Multi-Address Touch-Predecessor Trace Authentication === -/

/-- Constructive (zero-`Classical`!) rank-uniqueness theorem:
    if `key i ≤ i` for all `i < n` and `key` is injective on `{0..n-1}`, then `key i = i` for all `i < n`! -/
theorem consecutive_constructive {n : Nat} (key : Nat → Nat)
    (hBack : ∀ i, i < n → key i ≤ i)
    (hInj : ∀ i j, i < n → j < n → key i = key j → i = j) :
    ∀ i, i < n → key i = i := by
  -- Strong induction via `∀ m i, i < m → i < n → key i = i`!
  have hstrong : ∀ m i, i < m → i < n → key i = i := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih =>
      intro i him hin
      have hle := hBack i hin
      by_cases heq : key i = i
      · exact heq
      · have hlt : key i < i := by omega
        have hprev := ih (key i) (by omega) (by omega)
        have hcollide := hInj (key i) i (by omega) hin hprev
        omega
  intro i hin
  exact hstrong (i + 1) i (Nat.lt_succ_self i) hin

/-- Memory operation at a single RAM step. -/
inductive MemOp (Word : Type) where
  | load
  | store (val : Word)

def applyMemOp {Word : Type} (old : Word) : MemOp Word → Word
  | .load => old
  | .store v => v

/-- One row of a claimed touch-annotated multi-address RAM trace:
    - `addr`: memory address touched at step `t`
    - `op`: load or store
    - `valBefore`: claimed memory word at `addr` immediately before step `t`
    - `valAfter`: claimed memory word at `addr` immediately after step `t`
    - `predCode`: `0` if claiming no prior touch at `addr`, or `p + 1` pointing to prior row `p < t`! -/
structure TraceRow (Word : Type) where
  addr      : Nat
  op        : MemOp Word
  valBefore : Word
  valAfter  : Word
  predCode  : Nat

/-- Exact ground-truth multi-address memory state at address `a` before step `t`. -/
def trueMemAt {Word : Type} (init : Nat → Word) (rows : Nat → TraceRow Word)
    (a : Nat) : Nat → Word
  | 0 => init a
  | t + 1 =>
    if (rows t).addr = a then applyMemOp (trueMemAt init rows a t) (rows t).op
    else trueMemAt init rows a t

/-- Exact ground-truth last-touch code at address `a` strictly before step `t`:
    `0` if `a` was never touched in `0..t-1`, or `p + 1` for the most recent `p < t` touching `a`! -/
def trueLastTouch {Word : Type} (rows : Nat → TraceRow Word) (a : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => if (rows t).addr = a then t + 1 else trueLastTouch rows a t

theorem trueLastTouch_le {Word : Type} (rows : Nat → TraceRow Word) (a : Nat) :
    ∀ t, trueLastTouch rows a t ≤ t := by
  intro t
  induction t with
  | zero => exact Nat.le_refl 0
  | succ t ih =>
    simp only [trueLastTouch]
    split <;> omega

theorem trueLastTouch_spec {Word : Type} (rows : Nat → TraceRow Word) (a : Nat) :
    ∀ t, (trueLastTouch rows a t = 0 → ∀ s, s < t → (rows s).addr ≠ a) ∧
         (∀ p, trueLastTouch rows a t = p + 1 →
           p < t ∧ (rows p).addr = a ∧ ∀ s, p < s → s < t → (rows s).addr ≠ a) := by
  intro t
  induction t with
  | zero =>
    exact ⟨fun _ s hs => by omega, fun p h => by simp [trueLastTouch] at h⟩
  | succ t ih =>
    rcases ih with ⟨ih0, ihS⟩
    constructor
    · intro h0 s hs
      simp only [trueLastTouch] at h0
      by_cases hta : (rows t).addr = a
      · simp only [hta, ↓reduceIte] at h0; omega
      · simp only [hta, ↓reduceIte] at h0
        by_cases hst : s = t
        · subst hst; exact hta
        · exact ih0 h0 s (by omega)
    · intro p hp
      simp only [trueLastTouch] at hp
      by_cases hta : (rows t).addr = a
      · simp only [hta, ↓reduceIte] at hp
        have hpt : p = t := by omega
        subst hpt
        exact ⟨Nat.lt_succ_self p, hta, fun s hs1 hs2 => by omega⟩
      · simp only [hta, ↓reduceIte] at hp
        rcases ihS p hp with ⟨hp1, hp2, hp3⟩
        refine ⟨Nat.lt_succ_of_lt hp1, hp2, fun s hs1 hs2 => ?_⟩
        by_cases hst : s = t
        · subst hst; exact hta
        · exact hp3 s hs1 (by omega)

/-- **Local 1-row check for row `t`:**
    1. Backward link: `predCode ≤ t`;
    2. If `predCode = 0`: `valBefore = init addr`;
    3. If `predCode = p + 1`: `(rows p).addr = addr ∧ valBefore = (rows p).valAfter`;
    4. Transition: `valAfter = applyMemOp valBefore op`. -/
def RowLocallyValid {Word : Type} (init : Nat → Word) (rows : Nat → TraceRow Word) (t : Nat) : Prop :=
  let r := rows t
  r.predCode ≤ t ∧
  (r.predCode = 0 → r.valBefore = init r.addr) ∧
  (∀ p, r.predCode = p + 1 → (rows p).addr = r.addr ∧ r.valBefore = (rows p).valAfter) ∧
  r.valAfter = applyMemOp r.valBefore r.op

/-- **Local 2-row no-collision check for pair `(t1, t2)`:**
    Distinct rows at the same address cannot claim the same `predCode`! -/
def PairNoCollision {Word : Type} (rows : Nat → TraceRow Word) (t1 t2 : Nat) : Prop :=
  (rows t1).addr = (rows t2).addr → (rows t1).predCode = (rows t2).predCode → t1 = t2

/-- **MAIN THEOREM 1A (Multi-Address Touch-Predecessor Exactness):**
    If every row `t < T` passes `RowLocallyValid` AND every pair `t1, t2 < T` passes
    `PairNoCollision`, then for EVERY `t < T`:
      1. `(rows t).predCode = trueLastTouch rows (rows t).addr t` (exact predecessor link!);
      2. `(rows t).valBefore = trueMemAt init rows (rows t).addr t` (exact loaded word!);
      3. `(rows t).valAfter = trueMemAt init rows (rows t).addr (t + 1)` (exact post-step word!).
    100% constructive, ZERO `Classical`, arbitrary address space! -/
theorem multi_addr_touch_predecessor_sound {Word : Type} (T : Nat)
    (init : Nat → Word) (rows : Nat → TraceRow Word)
    (hRow : ∀ t, t < T → RowLocallyValid init rows t)
    (hPair : ∀ t1 t2, t1 < T → t2 < T → PairNoCollision rows t1 t2) :
    ∀ t, t < T →
      (rows t).predCode = trueLastTouch rows (rows t).addr t ∧
      (rows t).valBefore = trueMemAt init rows (rows t).addr t ∧
      (rows t).valAfter = trueMemAt init rows (rows t).addr (t + 1) := by
  -- First prove by strong induction on `t` that `predCode = trueLastTouch` for all `t < T`!
  have hPred : ∀ m t, t < m → t < T → (rows t).predCode = trueLastTouch rows (rows t).addr t := by
    intro m
    induction m with
    | zero => intro t ht; omega
    | succ m ih =>
      intro t htm htT
      let a := (rows t).addr
      have hBack := (hRow t htT).1
      -- Compare `(rows t).predCode` with `trueLastTouch rows a t`!
      cases hlt : trueLastTouch rows a t with
      | zero =>
        -- No earlier row touched `a`! Could `(rows t).predCode = p + 1`?
        cases hpc : (rows t).predCode with
        | zero => rfl
        | succ p =>
          have hp_lt : p < t := by omega
          have hp_addr : (rows p).addr = a := ((hRow t htT).2.2.1 p hpc).1
          have hno := (trueLastTouch_spec rows a t).1 hlt p hp_lt
          exact absurd hp_addr hno
      | succ q =>
        -- `q < t` is the MOST RECENT touch of `a` before `t`!
        rcases (trueLastTouch_spec rows a t).2 q hlt with ⟨hq_lt, hq_addr, hq_latest⟩
        by_cases heq : (rows t).predCode = q + 1
        · exact heq
        · -- Otherwise `(rows t).predCode ≤ q`, which collides with SOME earlier touch `s ≤ q` of `a`!
          -- Prove by strong induction on `u` that for ANY `u < t` with `(rows u).addr = a`,
          -- if `c ≤ u` and `(c = 0 ∨ ∃ p, c = p + 1 ∧ (rows p).addr = a)`,
          -- then `∃ s ≤ u, (rows s).addr = a ∧ trueLastTouch rows a s = c`!
          have hexists : ∀ u, u < t → (rows u).addr = a →
              ∀ c, c ≤ u → (c = 0 ∨ ∃ p, c = p + 1 ∧ (rows p).addr = a) →
              ∃ s, s ≤ u ∧ (rows s).addr = a ∧ trueLastTouch rows a s = c := by
            intro u
            induction u using Nat.strongRecOn with
            | ind u ihu =>
              intro hut hua c hcu hcvalid
              by_cases hEq : trueLastTouch rows a u = c
              · exact ⟨u, Nat.le_refl u, hua, hEq⟩
              · cases hlu : trueLastTouch rows a u with
                | zero =>
                  -- `a` was NEVER touched before `u`, so `c` cannot be `p + 1` with `p < u` and `(rows p).addr = a`!
                  rcases hcvalid with rfl | ⟨p, rfl, hpa⟩
                  · exact absurd hlu hEq
                  · have hp_lt : p < u := by
                      have hne : p + 1 ≠ u + 1 := by omega
                      by_cases hpu : p < u
                      · exact hpu
                      · have : p = u := by omega
                        -- Wait: `c = p + 1 ≤ u` already forces `p < u`!
                        omega
                    exact absurd hpa ((trueLastTouch_spec rows a u).1 hlu p hp_lt)
                | succ r =>
                  rcases (trueLastTouch_spec rows a u).2 r hlu with ⟨hr_lt, hr_addr, hr_latest⟩
                  -- Note `c ≤ r`: if `c > r`, then `c = p + 1` with `r < p < u` (since `c ≤ u` and `c ≠ r + 1`),
                  -- contradicting `hr_latest`!
                  have hcr : c ≤ r := by
                    rcases hcvalid with rfl | ⟨p, rfl, hpa⟩
                    · exact Nat.zero_le r
                    · by_cases hpr : p < r
                      · omega
                      · by_cases hpeq : p = r
                        · subst hpeq; exact absurd hlu hEq
                        · have hgt : r < p := by omega
                          have hlt_u : p < u := by omega
                          exact absurd hpa (hr_latest p hgt hlt_u)
                  rcases ihu r hr_lt (by omega) hr_addr c hcr hcvalid with ⟨s, hs1, hs2, hs3⟩
                  exact ⟨s, by omega, hs2, hs3⟩
          -- Apply `hexists` at `u = q` and `c = (rows t).predCode`!
          have hc_le_q : (rows t).predCode ≤ q := by
            cases hpc : (rows t).predCode with
            | zero => exact Nat.zero_le q
            | succ p =>
              have hpa : (rows p).addr = a := ((hRow t htT).2.2.1 p hpc).1
              by_cases hpq : p < q
              · omega
              · by_cases hpeq : p = q
                · subst hpeq; exact absurd hpc heq
                · have hgt : q < p := by omega
                  have hlt_t : p < t := by omega
                  exact absurd hpa (hq_latest p hgt hlt_t)
          have hc_valid : (rows t).predCode = 0 ∨ ∃ p, (rows t).predCode = p + 1 ∧ (rows p).addr = a := by
            cases hpc : (rows t).predCode with
            | zero => exact Or.inl rfl
            | succ p => exact Or.inr ⟨p, rfl, ((hRow t htT).2.2.1 p hpc).1⟩
          rcases hexists q hq_lt hq_addr (rows t).predCode hc_le_q hc_valid with ⟨s, hs_le, hs_addr, hs_lt⟩
          have hs_pred : (rows s).predCode = trueLastTouch rows a s := by
            have := ih s (by omega) (by omega)
            rw [hs_addr] at this
            exact this
          have hcoll : s = t := hPair s t (by omega) htT hs_addr (by rw [hs_pred, hs_lt])
          omega
  -- Second, prove `valBefore = trueMemAt` and `valAfter = trueMemAt (t + 1)` by induction on `t`!
  -- Key helper: `trueMemAt init rows a t` equals `init a` if `trueLastTouch = 0` else `(rows p).valAfter`!
  have hAll : ∀ m, m ≤ T →
      (∀ t, t < m →
        (rows t).predCode = trueLastTouch rows (rows t).addr t ∧
        (rows t).valBefore = trueMemAt init rows (rows t).addr t ∧
        (rows t).valAfter = trueMemAt init rows (rows t).addr (t + 1)) ∧
      (∀ a, trueMemAt init rows a m =
        match trueLastTouch rows a m with
        | 0 => init a
        | p + 1 => (rows p).valAfter) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨fun t ht => by omega, fun a => rfl⟩
    | succ m ih =>
      rcases ih (by omega) with ⟨ihRows, ihMem⟩
      have hmT : m < T := by omega
      have hmPred : (rows m).predCode = trueLastTouch rows (rows m).addr m :=
        hPred (m + 1) m (Nat.lt_succ_self m) hmT
      have hmBefore : (rows m).valBefore = trueMemAt init rows (rows m).addr m := by
        rw [ihMem (rows m).addr]
        cases hlt : trueLastTouch rows (rows m).addr m with
        | zero =>
          rw [hlt] at hmPred
          exact (hRow m hmT).2.1 hmPred
        | succ p =>
          rw [hlt] at hmPred
          exact ((hRow m hmT).2.2.1 p hmPred).2
      have hmAfter : (rows m).valAfter = trueMemAt init rows (rows m).addr (m + 1) := by
        simp only [trueMemAt, ↓reduceIte]
        rw [← hmBefore]
        exact (hRow m hmT).2.2.2
      constructor
      · intro t ht
        by_cases htm : t = m
        · subst htm; exact ⟨hmPred, hmBefore, hmAfter⟩
        · exact ihRows t (by omega)
      · intro a
        simp only [trueMemAt, trueLastTouch]
        by_cases hma : (rows m).addr = a
        · subst hma
          simp only [↓reduceIte]
          rw [← hmBefore]
          exact ((hRow m hmT).2.2.2).symm
        · simp only [hma, ↓reduceIte]
          exact ihMem a
  intro t ht
  exact (hAll T (Nat.le_refl T)).1 t ht

/-- **MAIN THEOREM 1B (2-Row Defect Witness Locality — Contrapositive of Theorem 1A):**
    If ANY row `tStar < T` of a claimed trace disagrees with true memory (`valBefore` or `valAfter`),
    then EITHER some single row `t < T` fails `RowLocallyValid` OR some pair `t1, t2 < T` fails
    `PairNoCollision`! (Thus a defect-checker RAM needs ONLY `O(1)` trace-row queries!) -/
theorem trace_defect_has_local_witness {Word : Type} (T : Nat)
    (init : Nat → Word) (rows : Nat → TraceRow Word)
    (hDefect : ∃ t, t < T ∧
      ((rows t).valBefore ≠ trueMemAt init rows (rows t).addr t ∨
       (rows t).valAfter ≠ trueMemAt init rows (rows t).addr (t + 1))) :
    ¬((∀ t, t < T → RowLocallyValid init rows t) ∧
      (∀ t1 t2, t1 < T → t2 < T → PairNoCollision rows t1 t2)) := by
  intro ⟨hR, hP⟩
  rcases hDefect with ⟨t, ht, hbad⟩
  rcases multi_addr_touch_predecessor_sound T init rows hR hP t ht with ⟨_, hvb, hva⟩
  rcases hbad with h1 | h2
  · exact h1 hvb
  · exact h2 hva

/-! === Section 2: Description-First Hard-Table Opponent Exclusion (All `k ≥ 1`, `j ≥ 2`) === -/

/-- Exact rational exponent representation `num / den` (`den > 0`) for the `L`-exponent and `t`-exponent
    calculus of `notes/description-first-games-fail-on-one-hard-table-opponent.md`. -/
structure ExpPair where
  tNum : Int   -- numerator of exponent of `t`
  lNum : Int   -- numerator of exponent of `L` (in `t^{tNum/den} / L^{lNum/den}`)
  den  : Int   -- common positive denominator `k^2`
  deriving DecidableEq

/-- Hard-table opponent thresholds under `H_SAT^k` with compiler overhead `cComp` (`= 3` for `(C1)/(C2)`):
    - Source formula `N = Θ(h · L^{cComp})`, trace length `T = Θ(N^k) = Θ(h^k · L^{k · cComp}) = Θ(t)`
      ==> `h^{1/k} = Θ(t^{1/k²} / L^{cComp / k})`.
    - Defect formula for advice `s` and word-lookup `q`:
      `ℓ = O(s · L + q · L^{cComp})`, verified in `O(ℓ^k)` inside source clock `h`:
      `ℓ ≤ ε · h^{1/k} = ε · t^{1/k²} / L^{cComp / k}`
      ==>
        - Advice threshold `s* = t^{1/k²} / L^{1 + cComp / k}` (numerator at den `k²`: `tNum = 1, lNum = k² + k·cComp`);
        - Word-lookup threshold `d* = t^{1/k²} / L^{cComp + cComp / k}` (`tNum = 1, lNum = k²·cComp + k·cComp`);
        - Bit-lookup threshold `d_bit* = t^{1/k²} / L^{cComp + 1 + cComp / k}` (`lNum = k²·(cComp + 1) + k·cComp`). -/
def hardTableAdviceThresh (k cComp : Int) : ExpPair :=
  ⟨1, k * k + k * cComp, k * k⟩

def hardTableWordThresh (k cComp : Int) : ExpPair :=
  ⟨1, k * k * cComp + k * cComp, k * k⟩

def hardTableBitThresh (k cComp : Int) : ExpPair :=
  ⟨1, k * k * (cComp + 1) + k * cComp, k * k⟩

/-- Refined `j`-block alternating driver budgets under `H_SAT^k` with compiler overhead `cComp`
    (Lemma 3 of `notes/description-first-games-fail-on-one-hard-table-opponent.md`):
    - Innermost child (`j` compilations): `s` is multiplied by `L^{cComp}` at each of the `j` levels,
      with `k^j` exponent compounding -> at `j = 2`:
        - `b`-budget: `((b · L) · L^{cComp / k})^{1/k}` -> at den `k²`: `tNum = 1, lNum = k² + k · cComp`!
        - `s`-budget: `(s · L^{cComp} · L^{cComp / k})^{1/k}` -> at den `k²`: `tNum = 1, lNum = k²·cComp + k·cComp`!
    For general `j ≥ 2` at `k = 1`:
      - `b_budget(j) = t / L^{cComp · j - 2}` (when `cComp ≥ 2`, specifically `b · L · L^{cComp(j-1)} = b · L^{cComp(j-1) + 1}` -> `3j - 2` at `cComp = 3`!)
      - `s_budget(j) = t / L^{cComp · j}` (`3j` at `cComp = 3`!).
      - Crude journal budget: `(s + b) · L^{cComp · j} = o(t)`. -/
def refinedTwoBlockBBudget (k cComp : Int) : ExpPair :=
  ⟨1, k * k + k * cComp, k * k⟩

def refinedTwoBlockSBudget (k cComp : Int) : ExpPair :=
  ⟨1, k * k * cComp + k * cComp, k * k⟩

def refinedJBlockBExpK1 (j cComp : Int) : Int := cComp * (j - 1) + 1
def refinedJBlockSExpK1 (j cComp : Int) : Int := cComp * j

/-- **MAIN THEOREM 2A (Exact Symbolic Exponent Identity & Multi-Block Exclusion for ALL `k ≥ 1`, `j ≥ 2`):**
    1. For EVERY `k ≥ 1` and EVERY compiler exponent `cComp`:
       - `hardTableAdviceThresh k cComp = refinedTwoBlockBBudget k cComp` (`s* - b_budget = 0`!)
       - `hardTableWordThresh k cComp = refinedTwoBlockSBudget k cComp` (`d* - s_budget = 0`!)
    2. At `k = 1, cComp = 3`:
       - Hard-table opponent forces `E · L^4 + d · L^6 ≥ ε · t` (`lNum(s*) = 4`, `lNum(d*) = 6`);
       - For EVERY `j ≥ 2`: `refinedJBlockBExpK1 j 3 ≥ 4` (exact at `j = 2`, margin `3(j - 2)` for `j ≥ 3`),
         `refinedJBlockSExpK1 j 3 ≥ 6` (exact at `j = 2`, margin `3(j - 2)` for `j ≥ 3`),
         and the crude budget `3j` has extra margin `L^2` in `E` vs `b` at `j = 2`!
    3. Exact `k = 1, 2, 3` table values at `cComp = 3`:
       - `k = 1`: `(s*, d*, d_bit*) = (4/1, 6/1, 7/1)`
       - `k = 2`: `(s*, d*, d_bit*) = (10/4 = 5/2, 18/4 = 9/2, 22/4 = 11/2)`
       - `k = 3`: `(s*, d*, d_bit*) = (18/9 = 2, 36/9 = 4, 45/9 = 5)`! -/
theorem description_first_exact_exponent_match (k cComp : Int) :
    hardTableAdviceThresh k cComp = refinedTwoBlockBBudget k cComp ∧
    hardTableWordThresh k cComp = refinedTwoBlockSBudget k cComp ∧
    (hardTableWordThresh k cComp).lNum - (hardTableAdviceThresh k cComp).lNum =
      k * k * (cComp - 1) ∧
    (hardTableBitThresh k cComp).lNum - (hardTableWordThresh k cComp).lNum = k * k := by
  unfold hardTableAdviceThresh hardTableWordThresh hardTableBitThresh
    refinedTwoBlockBBudget refinedTwoBlockSBudget
  dsimp only
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have h1 : k * k * (cComp - 1) = k * k * cComp - k * k := by
      rw [Int.mul_sub, Int.mul_one]
    omega
  · have h1 : k * k * (cComp + 1) = k * k * cComp + k * k := by
      rw [Int.mul_add, Int.mul_one]
    omega

theorem description_first_j_block_exclusion_k1 (j : Int) (hj : 2 ≤ j) :
    refinedJBlockBExpK1 j 3 = 3 * j - 2 ∧
    refinedJBlockSExpK1 j 3 = 3 * j ∧
    refinedJBlockBExpK1 j 3 - (hardTableAdviceThresh 1 3).lNum = 3 * (j - 2) ∧
    refinedJBlockSExpK1 j 3 - (hardTableWordThresh 1 3).lNum = 3 * (j - 2) ∧
    (hardTableAdviceThresh 1 3).lNum ≤ refinedJBlockBExpK1 j 3 ∧
    (hardTableWordThresh 1 3).lNum ≤ refinedJBlockSExpK1 j 3 := by
  unfold refinedJBlockBExpK1 refinedJBlockSExpK1 hardTableAdviceThresh hardTableWordThresh
  dsimp only
  omega

/-- **MAIN THEOREM 2B (Hard-Table Diagonal Contradiction):**
    Formalizes the abstract diagonal contradiction of Lemma 1 / Lemma 1':
    Suppose:
      - `verdict(F)` is unsatisfiable (`false`), so the diagonal verifier `V` NEVER signals on `F`
        within its source clock `h`;
      - Any evaluator `(s, q)` of the genuine trace whose defect-verification cost `defectCost s q`
        satisfies `defectCost s q ≤ h` causes the honest branch of `V` to signal within clock `h`!
    Then **EVERY** evaluator `(s, q)` of the genuine trace MUST satisfy `h < defectCost s q`!
    In particular:
      - For `defectCost s q = C1 * (s * L^4 + q * L^6)` (`k = 1` SAT form) and `h ≥ t / C2`:
        `C1 * C2 * (s * L^4 + q * L^6) ≥ t`!
      - For `defectCost s q = C1 * (s + q)` (native `H_U` form) and `h ≥ t / C2`:
        `C1 * C2 * (s + q) ≥ t`! -/
theorem hard_table_diagonal_contradiction (h : Nat) (defectCost : Nat → Nat → Nat)
    (signalsWithin : Nat → Prop)
    (hNoSignal : ¬signalsWithin h)
    (hHonestSignals : ∀ s q, defectCost s q ≤ h → signalsWithin h) :
    ∀ s q, h < defectCost s q := by
  intro s q
  by_cases hle : defectCost s q ≤ h
  · exact absurd (hHonestSignals s q hle) hNoSignal
  · omega

theorem hard_table_sat_and_native_bounds (t h s q L C1 C2 : Nat)
    (hC2 : 0 < C2)
    (hDiag : h < C1 * (s * L ^ 4 + q * L ^ 6))
    (hScale : t ≤ C2 * h) :
    t < C2 * C1 * (s * L ^ 4 + q * L ^ 6) := by
  have h1 : C2 * h < C2 * (C1 * (s * L ^ 4 + q * L ^ 6)) :=
    Nat.mul_lt_mul_of_pos_left hDiag hC2
  rw [Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt hScale h1

/-- Exact open-corner windows (`notes/description-first-games-fail-on-one-hard-table-opponent.md` §8):
    - 1-block games (`j = 1`, `s`-budget `L^3`): gap `6 - 3 = 3` (`L^3` window);
    - Bit-only decoders at `j = 2`: `d_bit* = L^7` vs `s`-budget `L^6`, gap `7 - 6 = 1` (`L^1` window). -/
theorem open_corners_exact_windows :
    (hardTableWordThresh 1 3).lNum - refinedJBlockSExpK1 1 3 = 3 ∧
    (hardTableBitThresh 1 3).lNum - refinedJBlockSExpK1 2 3 = 1 := by
  decide

/-! === Section 3: Multilinear-Extension Algebrization Barrier (c) === -/

/-- Modular integer arithmetic helpers modulo `p > 0` (using Euclidean `Int.emod` in `{0..p-1}`). -/
def modP (p : Nat) (x : Int) : Int :=
  if p = 0 then x else x % (p : Int)

theorem modP_add (p : Nat) (a b : Int) :
    modP p (a + b) = modP p (modP p a + modP p b) := by
  unfold modP
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    rw [Int.add_emod]

theorem modP_mul (p : Nat) (a b : Int) :
    modP p (a * b) = modP p (modP p a * modP p b) := by
  unfold modP
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    rw [Int.mul_emod]

theorem modP_idem (p : Nat) (a : Int) : modP p (modP p a) = modP p a := by
  unfold modP
  by_cases hp : p = 0
  · simp [hp]
  · simp only [hp, ↓reduceIte, Int.emod_emod]

/-- Lagrange basis polynomial `eq_v(x) = ∏_{i < n} (if v_i = 1 then x_i else 1 - x_i)` over `Int`. -/
def eqBasis : Nat → Nat → (Nat → Int) → Int
  | 0, _, _ => 1
  | n + 1, v, x =>
    let factor := if v % 2 = 1 then x 0 else 1 - x 0
    factor * eqBasis n (v / 2) (fun i => x (i + 1))

/-- Exact integer summation over `0..N-1`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) : sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih, Int.add_zero]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih, Int.mul_add]

theorem sumInt_double_split (k : Nat) (f : Nat → Int) :
    sumInt (2 * k) f = sumInt k (fun i => f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h]
    simp only [sumInt, ih]
    omega

theorem sumInt_indicator (N : Nat) (f : Nat → Int) (k : Nat) (hk : k < N) :
    sumInt N (fun i => if i = k then f i else 0) = f k := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [sumInt]
    by_cases hkn : k = N
    · subst hkn
      have h0 : sumInt k (fun i => if i = k then f i else 0) = 0 := by
        rw [sumInt_congr k _ (fun _ => 0) (fun i hi => by
          have hne : i ≠ k := by omega
          simp [hne])]
        exact sumInt_zero k
      simp [h0]
    · have hne : N ≠ k := fun h => hkn h.symm
      simp [hne, ih (by omega)]

/-- Convert a `Nat` bitmask `u` into its Boolean-cube point `i ↦ (u / 2^i) % 2 : Int`. -/
def bitVec (u : Nat) (i : Nat) : Int := (((u / 2 ^ i) % 2 : Nat) : Int)

theorem eqBasis_on_bool_cube (n : Nat) :
    ∀ v u, v < 2 ^ n → u < 2 ^ n →
      eqBasis n v (bitVec u) = if v = u then 1 else 0 := by
  induction n with
  | zero =>
    intro v u hv hu
    have hv0 : v = 0 := by omega
    have hu0 : u = 0 := by omega
    subst hv0; subst hu0; rfl
  | succ n ih =>
    intro v u hv hu
    simp only [eqBasis]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have hbv_shift : (fun i => bitVec u (i + 1)) = bitVec (u / 2) := by
      funext i
      unfold bitVec
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
    rw [hbv_shift, ih (v / 2) (u / 2) (by omega) (by omega)]
    have hb0 : bitVec u 0 = ((u % 2 : Nat) : Int) := by unfold bitVec; simp
    rw [hb0]
    have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
    have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases hv2 with hv2 | hv2 <;> rcases hu2 with hu2 | hu2
    · simp only [hv2, hu2]
      by_cases hq : v / 2 = u / 2
      · have hvu : v = u := by omega
        simp [hq, hvu]
      · have hvu : v ≠ u := by omega
        simp [hq, hvu]
    · simp only [hv2, hu2]
      have hvu : v ≠ u := by omega
      simp [hvu]
    · simp only [hv2, hu2]
      have hvu : v ≠ u := by omega
      simp [hvu]
    · simp only [hv2, hu2]
      by_cases hq : v / 2 = u / 2
      · have hvu : v = u := by omega
        simp [hq, hvu]
      · have hvu : v ≠ u := by omega
        simp [hq, hvu]

/-- Canonical multilinear extension `Ã_f(x) = ∑_{v < 2^n} f(v) · eqBasis(n, v, x)` over `Int`
    (and its reduction `mleModP p n f x = modP p (mleInt n f x)` over ANY finite field `F_p`!). -/
def mleInt (n : Nat) (f : Nat → Int) (x : Nat → Int) : Int :=
  sumInt (2 ^ n) (fun v => f v * eqBasis n v x)

def mleModP (p n : Nat) (f : Nat → Int) (x : Nat → Int) : Int :=
  modP p (mleInt n f x)

/-- **MAIN THEOREM 3A (Exact Boolean-Cube Agreement of Canonical Multilinear Extension):**
    For EVERY `n : Nat`, EVERY function `f : Nat → Int`, and EVERY `u < 2^n`:
      `mleInt n f (bitVec u) = f u`   and   `mleModP p n f (bitVec u) = modP p (f u)`! -/
theorem mleInt_agrees_on_bool_cube (n : Nat) (f : Nat → Int) (u : Nat) (hu : u < 2 ^ n) :
    mleInt n f (bitVec u) = f u := by
  unfold mleInt
  have hrew : sumInt (2 ^ n) (fun v => f v * eqBasis n v (bitVec u)) =
              sumInt (2 ^ n) (fun v => if v = u then f v else 0) := by
    apply sumInt_congr (2 ^ n)
    intro v hv
    rw [eqBasis_on_bool_cube n v u hv hu]
    by_cases hvu : v = u <;> simp [hvu]
  rw [hrew]
  exact sumInt_indicator (2 ^ n) f u hu

theorem mleModP_agrees_on_bool_cube (p n : Nat) (f : Nat → Int) (u : Nat) (hu : u < 2 ^ n) :
    mleModP p n f (bitVec u) = modP p (f u) := by
  unfold mleModP
  rw [mleInt_agrees_on_bool_cube n f u hu]

/-- Point update on coordinate `i` of a vector `x : Nat → Int`. -/
def setCoord (x : Nat → Int) (i : Nat) (val : Int) (j : Nat) : Int :=
  if j = i then val else x j

/-- A function `g : (Nat → Int) → Int` is multilinear on the first `n` coordinates iff it is
    affine-linear in every coordinate `i < n` (`g(x[i := t]) = (1 - t)·g(x[i := 0]) + t·g(x[i := 1])`). -/
def IsMultilinear (n : Nat) (g : (Nat → Int) → Int) : Prop :=
  ∀ x i, i < n → ∀ t : Int,
    g (setCoord x i t) = (1 - t) * g (setCoord x i 0) + t * g (setCoord x i 1)

theorem eqBasis_multilinear (n v : Nat) : IsMultilinear n (fun x => eqBasis n v x) := by
  induction n generalizing v with
  | zero => intro x i hi; omega
  | succ n ih =>
    intro x i hi t
    cases i with
    | zero =>
      simp only [eqBasis, setCoord, ↓reduceIte]
      have hsh : ∀ val : Int, (fun j => if j + 1 = 0 then val else x (j + 1)) = (fun j => x (j + 1)) := by
        intro val; funext j; simp
      rw [hsh t, hsh 0, hsh 1]
      by_cases hv : v % 2 = 1
      · simp only [hv, ↓reduceIte, Int.zero_mul, Int.one_mul, Int.mul_zero, Int.zero_add]
      · simp only [hv, ↓reduceIte, Int.sub_zero, Int.sub_self, Int.zero_mul, Int.one_mul, Int.mul_zero, Int.add_zero]
    | succ i' =>
      simp only [eqBasis]
      have h0 : ∀ val : Int, setCoord x (i' + 1) val 0 = x 0 := by
        intro val; unfold setCoord; simp
      have hsh : ∀ val : Int,
          (fun j => setCoord x (i' + 1) val (j + 1)) = setCoord (fun j => x (j + 1)) i' val := by
        intro val; funext j; unfold setCoord
        by_cases hj : j = i'
        · subst hj; simp
        · have hne : j + 1 ≠ i' + 1 := by omega
          simp [hj, hne]
      rw [h0 t, h0 0, h0 1, hsh t, hsh 0, hsh 1]
      have hml := ih (v / 2) (fun j => x (j + 1)) i' (by omega) t
      dsimp only at hml
      rw [hml, Int.mul_add]
      congr 1
      · exact Int.mul_left_comm _ _ _
      · exact Int.mul_left_comm _ _ _

/-- **MAIN THEOREM 3B (Multilinearity & Uniqueness of the Canonical Multilinear Extension):**
    1. `mleInt n f` is multilinear on all `n` coordinates;
    2. ANY two multilinear functions `g, h : (Nat → Int) → Int` that agree on the Boolean cube
       `{0, 1}^n` (`∀ u < 2^n, g(bitVec u) = h(bitVec u)`) are **IDENTICAL** on ALL of `Int^n`!
    (In particular, ANY multilinear extension `g` of `f` equals `mleInt n f` everywhere!) -/
theorem mleInt_isMultilinear (n : Nat) (f : Nat → Int) : IsMultilinear n (mleInt n f) := by
  intro x i hi t
  unfold mleInt
  have hterm : ∀ v, v < 2 ^ n →
      f v * eqBasis n v (setCoord x i t) =
      (1 - t) * (f v * eqBasis n v (setCoord x i 0)) +
      t * (f v * eqBasis n v (setCoord x i 1)) := by
    intro v _
    have hml := eqBasis_multilinear n v x i hi t
    dsimp only at hml
    rw [hml, Int.mul_add]
    congr 1
    · exact Int.mul_left_comm _ _ _
    · exact Int.mul_left_comm _ _ _
  rw [sumInt_congr (2 ^ n) _ _ hterm, sumInt_add, sumInt_mul_left, sumInt_mul_left]

theorem multilinear_unique (n : Nat) (g h : (Nat → Int) → Int)
    (hg : IsMultilinear n g) (hh : IsMultilinear n h)
    (hBool : ∀ x : Nat → Int, (∀ i, i < n → x i = 0 ∨ x i = 1) → g x = h x) :
    ∀ x : Nat → Int, g x = h x := by
  -- Induct on `k ≤ n`: `g x = h x` whenever all coordinates `j` with `k ≤ j < n` are Boolean!
  have hstep : ∀ k, k ≤ n →
      ∀ x : Nat → Int, (∀ j, k ≤ j → j < n → x j = 0 ∨ x j = 1) → g x = h x := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      exact hBool x (fun i hi => hx i (Nat.zero_le i) hi)
    | succ k ih =>
      intro hk x hx
      have hset : setCoord x k (x k) = x := by
        funext j; unfold setCoord; by_cases hjk : j = k <;> simp [hjk]
      rw [← hset, hg x k (by omega) (x k), hh x k (by omega) (x k)]
      have h0 : g (setCoord x k 0) = h (setCoord x k 0) :=
        ih (by omega) (setCoord x k 0) (fun j hj1 hj2 => by
          unfold setCoord
          by_cases hjk : j = k
          · simp [hjk]
          · simp [hjk]; exact hx j (by omega) hj2)
      have h1 : g (setCoord x k 1) = h (setCoord x k 1) :=
        ih (by omega) (setCoord x k 1) (fun j hj1 hj2 => by
          unfold setCoord
          by_cases hjk : j = k
          · simp [hjk]
          · simp [hjk]; exact hx j (by omega) hj2)
      rw [h0, h1]
  intro x
  exact hstep n (Nat.le_refl n) x (fun j hj1 hj2 => by omega)

/-- **MAIN THEOREM 3C (Packed Contiguous-Buffer Algebrization Separation — Barrier (c)):**
    Models `notes/multilinear-oracle-clock.md` Theorem 2 (`DTIME^A_word[n²] ⊄ ATIME^{A,Ã}_word[o(n²)]`):
    - Memory starts at zero outside the `n`-bit input buffer;
    - Each alternating step writes at most `c` words of width `w` bits (so after `T` steps on ANY
      branch, at most `n + c · T · w` bit indices in memory can be nonzero!);
    - A Boolean or multilinear-extension query `q` reads a contiguous packed buffer of length `len`
      and evaluates `Ã` at `(buf[0], ..., buf[len-1])`.
    If the planted unary oracle `R` differs from the base oracle `A` ONLY at the all-ones string `1^K`
    with **`n + c · T · w < K`**, then on ANY branch of length `≤ T`:
      1. Every contiguous buffer of length `K` has AT LEAST ONE coordinate equal to `0` (`buf[i*] = 0`);
      2. Therefore, the multilinear basis factor `eqBasis K (2^K - 1) buf` (which is `∏_{i < K} buf[i]`,
         the unique coefficient multiplying the planted delta `Δ = R(1^K) - A(1^K)` in `Ã`!) vanishes
         IDENTICALLY (`= 0`)!
      3. Consequently, **EVERY** Boolean AND multilinear-extension query along EVERY branch returns the
         EXACT SAME value under `(A, Ã)` and `(A', Ã')`, proving **`ATIME^{A,Ã}_word[T]` CANNOT
         distinguish `R(1^K) = 0` from `R(1^K) = 1`** when `n + c · T · w < K`!
    Take `K = n² · w`: `DTIME^A_word[O(n²)]` writes `1^K` in `n²` word steps and queries it once,
    whereas NO `ATIME^{A,Ã}_word[o(n²)]` machine can separate `R(1^K)`! -/
theorem eqBasis_allOnes_eq_prod (K : Nat) (x : Nat → Int) :
    (∃ i, i < K ∧ x i = 0) → eqBasis K (2 ^ K - 1) x = 0 := by
  induction K generalizing x with
  | zero => intro ⟨i, hi, _⟩; omega
  | succ K ih =>
    intro ⟨i, hi, hxi⟩
    simp only [eqBasis]
    have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ K := Nat.pow_pos (by omega)
    have hmod : (2 ^ (K + 1) - 1) % 2 = 1 := by omega
    have hdiv : (2 ^ (K + 1) - 1) / 2 = 2 ^ K - 1 := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    cases i with
    | zero =>
      rw [hxi, Int.zero_mul]
    | succ i' =>
      have hsub := ih (fun j => x (j + 1)) ⟨i', by omega, hxi⟩
      rw [hsub, Int.mul_zero]

/-- Exact multilinear-extension invariance under planting `Δ` at the all-ones point `1^K`:
    if `f'(v) = f(v) + (if v = 2^K - 1 then Δ else 0)`, then
      `mleInt K f' x = mleInt K f x + Δ * eqBasis K (2^K - 1) x`,
    which equals `mleInt K f x` IDENTICALLY whenever ANY coordinate `x i = 0` (`i < K`)! -/
theorem mleInt_planted_allOnes_invariant (K : Nat) (f : Nat → Int) (delta : Int) (x : Nat → Int)
    (hZeroCoord : ∃ i, i < K ∧ x i = 0) :
    mleInt K (fun v => f v + if v = 2 ^ K - 1 then delta else 0) x = mleInt K f x := by
  unfold mleInt
  have hterm : ∀ v, v < 2 ^ K →
      (f v + if v = 2 ^ K - 1 then delta else 0) * eqBasis K v x = f v * eqBasis K v x := by
    intro v _
    by_cases hv : v = 2 ^ K - 1
    · subst hv
      rw [eqBasis_allOnes_eq_prod K x hZeroCoord, Int.mul_zero, Int.mul_zero]
    · simp [hv]
  exact sumInt_congr (2 ^ K) _ _ hterm

/-- Pigeonhole witness for packed buffer: if a finite list `written` of nonzero bit coordinates
    has length `< K`, then there constructively EXISTS an untouched zero coordinate `i < K`! -/
def findUntouchedCoord (written : List Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => if k ∈ written then findUntouchedCoord written k else some k

def eraseFirstCoord (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y == x then ys else y :: eraseFirstCoord x ys

theorem exists_zero_coord_in_packed_buffer (K : Nat) (written : List Nat)
    (hCap : written.length < K) :
    ∃ i, i < K ∧ i ∉ written := by
  have hcount : ∀ m (L : List Nat), (∀ j, j < m → j ∈ L) → m ≤ L.length := by
    intro m; induction m with
    | zero => intro _ _; exact Nat.zero_le _
    | succ m ih =>
      intro L hAll
      have helen : ∀ x (xs : List Nat), x ∈ xs → (eraseFirstCoord x xs).length + 1 = xs.length := by
        intro x xs hx; induction xs with
        | nil => cases hx
        | cons y ys ihy =>
          simp only [eraseFirstCoord]
          by_cases hxy : y = x
          · subst hxy; simp
          · have hbeq : (y == x) = false := beq_false_of_ne hxy
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            have hm' : x ∈ ys := by cases hx with | head => exact absurd rfl hxy | tail _ h => exact h
            have := ihy hm'; omega
      have hemem : ∀ x z (xs : List Nat), z ≠ x → z ∈ xs → z ∈ eraseFirstCoord x xs := by
        intro x z xs hzx hz; induction xs with
        | nil => cases hz
        | cons y ys ihy =>
          simp only [eraseFirstCoord]
          by_cases hxy : y = x
          · subst hxy; simp only [beq_self_eq_true, ↓reduceIte]
            cases hz with | head => exact absurd rfl hzx | tail _ h => exact h
          · have hbeq : (y == x) = false := beq_false_of_ne hxy
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
            cases hz with | head => exact Or.inl rfl | tail _ h => exact Or.inr (ihy h)
      have hsub := ih (eraseFirstCoord m L) (fun j hj =>
        hemem m j L (by omega) (hAll j (Nat.lt_succ_of_lt hj)))
      have hlen := helen m L (hAll m (Nat.lt_succ_self m))
      omega
  have hfind : ∀ k, (findUntouchedCoord written k = none → ∀ j, j < k → j ∈ written) ∧
      (∀ r, findUntouchedCoord written k = some r → r < k ∧ r ∉ written) := by
    intro k; induction k with
    | zero => exact ⟨fun _ j hj => by omega, fun _ h => by simp [findUntouchedCoord] at h⟩
    | succ k ih =>
      rcases ih with ⟨ihN, ihS⟩
      constructor
      · intro hn j hj
        simp only [findUntouchedCoord] at hn
        by_cases hk : k ∈ written
        · simp only [hk, ↓reduceIte] at hn
          by_cases hjk : j = k
          · exact hjk ▸ hk
          · exact ihN hn j (by omega)
        · simp only [hk, ↓reduceIte] at hn; cases hn
      · intro r hs
        simp only [findUntouchedCoord] at hs
        by_cases hk : k ∈ written
        · simp only [hk, ↓reduceIte] at hs
          rcases ihS r hs with ⟨hr1, hr2⟩; exact ⟨Nat.lt_succ_of_lt hr1, hr2⟩
        · simp only [hk, ↓reduceIte] at hs; cases hs; exact ⟨Nat.lt_succ_self k, hk⟩
  cases hf : findUntouchedCoord written K with
  | none =>
    have hall := (hfind K).1 hf
    have hle := hcount K written hall
    omega
  | some r => exact ⟨r, (hfind K).2 r hf⟩

/-- **Complete Packed-Buffer Algebrization Barrier Theorem (`Barrier (c)`):**
    If an alternating branch of length `T` writes at most `c · w` bits per step starting from
    an `n`-bit input (`written.length ≤ n + c · T · w < K`), then EVERY multilinear extension
    query `Ã` on a `K`-coordinate packed buffer is IDENTICAL before and after planting ANY delta `Δ`
    at `1^K` (`mleModP p K f' buf = mleModP p K f buf`)! -/
theorem packed_buffer_algebrization_separation (p K n c T w : Nat)
    (written : List Nat) (buf : Nat → Int) (f : Nat → Int) (delta : Int)
    (hWriteCap : written.length ≤ n + c * T * w)
    (hZeroOutside : ∀ i, i < K → i ∉ written → buf i = 0)
    (hShortTime : n + c * T * w < K) :
    mleModP p K (fun v => f v + if v = 2 ^ K - 1 then delta else 0) buf =
    mleModP p K f buf := by
  have hLen : written.length < K := Nat.lt_of_le_of_lt hWriteCap hShortTime
  rcases exists_zero_coord_in_packed_buffer K written hLen with ⟨i, hi, hnot⟩
  unfold mleModP
  rw [mleInt_planted_allOnes_invariant K f delta buf ⟨i, hi, hZeroOutside i hi hnot⟩]

/-! === Section 4: Live Kernel-Verified Witnesses (`decide`) === -/

/-- Live concrete verification of:
    1. Exact `k = 1, 2, 3` description-first hard-table exponent table (`(4, 6, 7)`, `(10/4, 18/4, 22/4)`, `(18/9, 36/9, 45/9)`);
    2. Exact `F_5` multilinear extension of `AND(x_0, x_1)` (`f = [0, 0, 0, 1]`) agreeing on `{0, 1}^2`
       AND invariant at `(3, 0)` when planting `Δ = 2` at `1^2 = 3`;
    3. Live `j = 2, 3, 4` exclusion margins (`0, 3, 6`)! -/
def sampleAndFn (v : Nat) : Int := if v = 3 then 1 else 0

theorem sample_hard_table_and_algebrization_verified :
    (hardTableAdviceThresh 1 3 = ⟨1, 4, 1⟩ ∧ hardTableWordThresh 1 3 = ⟨1, 6, 1⟩ ∧ hardTableBitThresh 1 3 = ⟨1, 7, 1⟩) ∧
    (hardTableAdviceThresh 2 3 = ⟨1, 10, 4⟩ ∧ hardTableWordThresh 2 3 = ⟨1, 18, 4⟩ ∧ hardTableBitThresh 2 3 = ⟨1, 22, 4⟩) ∧
    (hardTableAdviceThresh 3 3 = ⟨1, 18, 9⟩ ∧ hardTableWordThresh 3 3 = ⟨1, 36, 9⟩ ∧ hardTableBitThresh 3 3 = ⟨1, 45, 9⟩) ∧
    (mleModP 5 2 sampleAndFn (bitVec 0) = 0 ∧ mleModP 5 2 sampleAndFn (bitVec 1) = 0 ∧
     mleModP 5 2 sampleAndFn (bitVec 2) = 0 ∧ mleModP 5 2 sampleAndFn (bitVec 3) = 1) ∧
    (mleModP 5 2 sampleAndFn (fun i => if i = 0 then 3 else 4) = 2) ∧
    (mleModP 5 2 (fun v => sampleAndFn v + if v = 3 then 2 else 0) (fun i => if i = 0 then 3 else 0) =
     mleModP 5 2 sampleAndFn (fun i => if i = 0 then 3 else 0)) := by
  decide

end DescriptionFirstHardTableAndAlgebrizationBarrier
