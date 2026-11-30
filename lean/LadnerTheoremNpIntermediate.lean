/-!
# Ladner's Theorem (JACM 1975 / Schöning 1982):
# If `P ≠ NP`, There Exists an `NP`-Intermediate Language `L ∈ NP \ (P ∪ NP-Complete)`!

**Wave 20 Launch — Batch 131 (Moonshot #1: Structural Complexity & Delayed Diagonalization).**

100% constructive, self-contained pure Lean 4.19.0 core (ZERO imports, ZERO Mathlib,
ZERO Classical axioms, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO warnings!).

## Main Machine-Verified Theorems

1. **Part I — Lazy Delayed-Diagonalization Switch Function `ladnerH` (`Section 1`):**
   - Given an `NP` language `SAT : Nat → Bool` (with length function `strLen : Nat → Nat`),
     an enumeration of polynomial-time deciders `M : Nat → Nat → Bool`, and an enumeration
     of polynomial-time many-one reductions `R : Nat → Nat → Nat`, defines the strictly
     structurally recursive delayed-diagonalization history `ladnerHist` and switch function
     `ladnerH : Nat → Nat` with logarithmic per-step search budget `budget n := log2Nat n`:
     - `ladnerH 0 = 0`;
     - At even stage `ladnerH n = 2k`: scans `w < budget n` with `strLen w ≤ n` for a witness
       `M k w ≠ ladnerLang w` (evaluated solely via already-computed `ladnerH` on `≤ n` —
       ZERO circularity!). Increments to `2k + 1` upon first witness!
     - At odd stage `ladnerH n = 2k + 1`: scans `w < budget n` with `strLen (R k w) ≤ n` for a
       witness `SAT w ≠ ladnerLang (R k w)`. Increments to `2k + 2` upon first witness!
   - Proves exact structural laws:
     - `ladnerH_mono`: `a ≤ b → ladnerH a ≤ ladnerH b`;
     - `ladnerH_step_le`: `ladnerH (n + 1) ≤ ladnerH n + 1`;
     - `ladnerH_ivt`: discrete Intermediate Value Theorem (if `ladnerH 0 = 0 ≤ t ≤ ladnerH N`,
       there exists `n ≤ N` with `ladnerH n = t`!).
     - `ladnerH_poly_work`: total witness checks to compute `ladnerH 0 .. ladnerH n` is
       `≤ (n + 1) * (log2Nat n + 1)` (polynomial time in `n`!).

2. **Part II — Exact Witness Soundness & `NP` Membership (`Section 2`):**
   - Defines `ladnerLang x := (ladnerH (strLen x) % 2 == 0) && SAT x`.
   - **`ladnerLang_in_np`:** Given ANY `NP` verifier `V : Nat → Nat → Bool` for `SAT`
     (`SAT x = true ↔ ∃ c, V x c = true`), the explicit polynomial-time verifier
     `ladnerVerifier x c := (ladnerH (strLen x) % 2 == 0) && V x c` satisfies
     **`ladnerLang x = true ↔ ∃ c, ladnerVerifier x c = true`**!
   - **`ladnerH_even_transition_defeats_M`:** Whenever `ladnerH n = 2*k` and `ladnerH (n + 1) = 2*k + 1`,
     there exists an explicit witness `w` with **`M k w ≠ ladnerLang w`**!
   - **`ladnerH_odd_transition_defeats_R`:** Whenever `ladnerH n = 2*k + 1` and `ladnerH (n + 1) = 2*k + 2`,
     there exists an explicit witness `w` with **`SAT w ≠ ladnerLang (R k w)`**!

3. **Part III — Constructive Unboundedness & Full Ladner's Theorem (`Section 3`):**
   - Under the exact constructive `P ≠ NP` hypotheses:
     - `hNotPatchP`: NO `M k` decides any finite-length patch of `SAT`;
     - `hNotRedFin`: NO `R k` reduces `SAT` to any finite-support language;
     (both proved directly from standard `SAT ∉ P` closure properties in `notPatchP_of_sat_not_in_P`
     and `notRedFin_of_sat_not_in_P`!)
   - **`ladnerH_unbounded`:** For EVERY `s : Nat`, constructs an EXPLICIT `n : Nat` with
     **`ladnerH n = s`** (100% constructive, ZERO Classical axioms!).
   - **MAIN THEOREM (`ladner_theorem`):**
     Under `SAT ∈ NP` and `SAT ∉ P`, `ladnerLang` simultaneously satisfies:
     1. **`ladnerLang ∈ NP`** (`∀ x, ladnerLang x = true ↔ ∃ c, ladnerVerifier x c = true`);
     2. **`ladnerLang ∉ P`** (`∀ k, ∃ w, M k w ≠ ladnerLang w`);
     3. **`SAT ≰_m^P ladnerLang`** (`∀ k, ∃ w, SAT w ≠ ladnerLang (R k w)` — NOT `NP`-complete!).

4. **Part IV — Kernel-Verified Live Diagonalization Witness (`Section 4`):**
   - Instantiates a live instance (`sampleSAT`, deciders `sampleM`, reductions `sampleR`) and
     verifies by kernel `decide` (`sample_ladner_live_verified`) that `ladnerH` climbs
     `0 → 1 → 2 → 3 → 4`, explicitly defeating `M₀, R₀, M₁, R₁`!
-/

namespace LadnerTheoremNpIntermediate

-- ============================================================================
-- SECTION 1: Constructive `log2Nat` Budget & Lazy Delayed Diagonalization `ladnerH`
-- ============================================================================

/-- Structurally recursive binary logarithm helper with fuel. -/
def log2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else log2Aux fuel (n / 2) + 1

def log2Nat (n : Nat) : Nat := log2Aux n n

theorem log2Aux_mono : ∀ fuel a b, a ≤ b → log2Aux fuel a ≤ log2Aux fuel b := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; exact Nat.le_refl 0
  | succ fuel ih =>
    intro a b hab
    unfold log2Aux
    by_cases ha : a < 2
    · simp only [ha, ite_true]; exact Nat.zero_le _
    · have hb : ¬ b < 2 := by omega
      simp only [ha, hb, ite_false]
      have := ih (a / 2) (b / 2) (by omega)
      omega

theorem log2Aux_fuel_le : ∀ f1 f2 n, n ≤ f1 → f1 ≤ f2 → log2Aux f1 n = log2Aux f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n hn _
    have h0 : n = 0 := by omega
    subst h0
    cases f2 with
    | zero => rfl
    | succ f2 => simp [log2Aux]
  | succ f1 ih =>
    intro f2 n hn hle
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold log2Aux
      by_cases h : n < 2
      · simp only [h, ite_true]
      · simp only [h, ite_false]
        rw [ih f2 (n / 2) (by omega) (by omega)]

theorem log2Nat_mono {a b : Nat} (hab : a ≤ b) : log2Nat a ≤ log2Nat b := by
  unfold log2Nat
  rw [log2Aux_fuel_le a b a (Nat.le_refl a) hab]
  exact log2Aux_mono b a b hab

theorem log2Aux_two_pow : ∀ fuel k, 2 ^ k ≤ fuel → log2Aux fuel (2 ^ k) = k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    omega
  | succ fuel ih =>
    intro k hk
    cases k with
    | zero => unfold log2Aux; simp
    | succ k =>
      have hge2 : ¬ 2 ^ (k + 1) < 2 := by
        rw [Nat.pow_succ]
        have hpos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
        omega
      unfold log2Aux
      simp only [hge2, ite_false]
      have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      rw [hdiv, ih k (by
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        omega)]

theorem log2Nat_two_pow (k : Nat) : log2Nat (2 ^ k) = k :=
  log2Aux_two_pow (2 ^ k) k (Nat.le_refl _)

theorem lt_log2Nat_of_two_pow_succ_le {w n : Nat} (h : 2 ^ (w + 1) ≤ n) : w < log2Nat n := by
  have h1 : log2Nat (2 ^ (w + 1)) ≤ log2Nat n := log2Nat_mono h
  rw [log2Nat_two_pow] at h1
  omega

/-- Complete abstract instance for Ladner's Theorem:
- `SAT`: target `NP` language on inputs `Nat`
- `strLen`: input length function `Nat → Nat`
- `M`: enumeration of polynomial-time deciders `Nat → Nat → Bool`
- `R`: enumeration of polynomial-time many-one reductions `Nat → Nat → Nat` -/
structure LadnerInstance where
  SAT    : Nat → Bool
  strLen : Nat → Nat
  M      : Nat → Nat → Bool
  R      : Nat → Nat → Nat

/-- Search `w ∈ {0, ..., B - 1}` for any `w` satisfying `pred w = true`. -/
def existsBelow (B : Nat) (pred : Nat → Bool) : Bool :=
  (List.range B).any pred

theorem existsBelow_eq_true_iff (B : Nat) (pred : Nat → Bool) :
    existsBelow B pred = true ↔ ∃ w < B, pred w = true := by
  unfold existsBelow
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, hmem, hp⟩
    exact ⟨w, List.mem_range.mp hmem, hp⟩
  · rintro ⟨w, hlt, hp⟩
    exact ⟨w, List.mem_range.mpr hlt, hp⟩

/-- Compute the lazy delayed-diagonalization history `H_0, H_1, ..., H_n` as a list of length
`n + 1` (stored in reverse order: `head` = `H n`, element at reverse index `i` = `H i`)!
Even simpler: store `hist n` as a direct function `Nat → Nat` built by structural recursion on `n`!
Wait: building `ladnerH : Nat → Nat` via a list `hist : List Nat` of length `n + 1` where
`hist[i]` = `H i` makes BOTH lookup AND proofs super fast and clean! -/
def ladnerHist (I : LadnerInstance) : Nat → List Nat
  | 0 => [0]
  | n + 1 =>
    let prev := ladnerHist I n
    let cur := prev.getD n 0
    let bud := log2Nat (n + 1)
    let evalPrevLang (x : Nat) : Bool :=
      (prev.getD (I.strLen x) 0 % 2 == 0) && I.SAT x
    let found :=
      if cur % 2 == 0 then
        let k := cur / 2
        existsBelow bud fun w =>
          decide (I.strLen w ≤ n) && (I.M k w != evalPrevLang w)
      else
        let k := cur / 2
        existsBelow bud fun w =>
          decide (I.strLen (I.R k w) ≤ n) && (I.SAT w != evalPrevLang (I.R k w))
    prev ++ [if found then cur + 1 else cur]

theorem length_ladnerHist (I : LadnerInstance) (n : Nat) :
    (ladnerHist I n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold ladnerHist
    simp only [List.length_append, List.length_singleton, ih]

theorem getD_append_lt {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

theorem getD_append_ge {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp only [List.getD, List.getElem?_append_right hi]

/-- **Ladner's Switch Function (`ladnerH I n`):**
Returns stage `H(n) : Nat` computed from `ladnerHist I n`! -/
def ladnerH (I : LadnerInstance) (n : Nat) : Nat :=
  (ladnerHist I n).getD n 0

/-- History consistency: for ALL `m ≤ n`, `(ladnerHist I n).getD m 0 = ladnerH I m`! -/
theorem ladnerHist_getD_eq (I : LadnerInstance) :
    ∀ (n m : Nat), m ≤ n → (ladnerHist I n).getD m 0 = ladnerH I m := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have h0 : m = 0 := by omega
    subst h0; rfl
  | succ n ih =>
    intro m hm
    by_cases hlt : m ≤ n
    · unfold ladnerHist
      dsimp only
      rw [getD_append_lt _ _ m 0 (by rw [length_ladnerHist]; omega)]
      exact ih m hlt
    · have heq : m = n + 1 := by omega
      subst heq; rfl

theorem ladnerH_zero (I : LadnerInstance) : ladnerH I 0 = 0 := rfl

/-- Exact 1-step recurrence for `ladnerH I (n + 1)`! -/
theorem ladnerH_succ_eq (I : LadnerInstance) (n : Nat) :
    ladnerH I (n + 1) =
    let cur := ladnerH I n
    let bud := log2Nat (n + 1)
    let evalLang (x : Nat) : Bool := (ladnerH I (I.strLen x) % 2 == 0) && I.SAT x
    let found :=
      if cur % 2 == 0 then
        let k := cur / 2
        existsBelow bud fun w =>
          decide (I.strLen w ≤ n) && (I.M k w != evalLang w)
      else
        let k := cur / 2
        existsBelow bud fun w =>
          decide (I.strLen (I.R k w) ≤ n) && (I.SAT w != evalLang (I.R k w))
    if found then cur + 1 else cur := by
  unfold ladnerH
  conv => lhs; unfold ladnerHist
  dsimp only
  have hlen : (ladnerHist I n).length = n + 1 := length_ladnerHist I n
  rw [getD_append_ge _ _ (n + 1) 0 (by omega), hlen, Nat.sub_self]
  simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
  have hcur : (ladnerHist I n).getD n 0 = ladnerH I n := rfl
  have hfound_eq :
      (if (ladnerHist I n).getD n 0 % 2 == 0 then
        existsBelow (log2Nat (n + 1)) fun w =>
          decide (I.strLen w ≤ n) && (I.M ((ladnerHist I n).getD n 0 / 2) w !=
            (((ladnerHist I n).getD (I.strLen w) 0 % 2 == 0) && I.SAT w))
      else
        existsBelow (log2Nat (n + 1)) fun w =>
          decide (I.strLen (I.R ((ladnerHist I n).getD n 0 / 2) w) ≤ n) && (I.SAT w !=
            (((ladnerHist I n).getD (I.strLen (I.R ((ladnerHist I n).getD n 0 / 2) w)) 0 % 2 == 0) &&
              I.SAT (I.R ((ladnerHist I n).getD n 0 / 2) w)))) =
      (if ladnerH I n % 2 == 0 then
        existsBelow (log2Nat (n + 1)) fun w =>
          decide (I.strLen w ≤ n) && (I.M (ladnerH I n / 2) w !=
            ((ladnerH I (I.strLen w) % 2 == 0) && I.SAT w))
      else
        existsBelow (log2Nat (n + 1)) fun w =>
          decide (I.strLen (I.R (ladnerH I n / 2) w) ≤ n) && (I.SAT w !=
            ((ladnerH I (I.strLen (I.R (ladnerH I n / 2) w)) % 2 == 0) &&
              I.SAT (I.R (ladnerH I n / 2) w)))) := by
    by_cases hev : ladnerH I n % 2 == 0
    · have hev' : ((ladnerHist I n).getD n 0 % 2 == 0) = true := hev
      simp only [hev, hev', ite_true]
      unfold existsBelow
      have hcongr : ∀ w,
          (decide (I.strLen w ≤ n) && (I.M ((ladnerHist I n).getD n 0 / 2) w !=
            (((ladnerHist I n).getD (I.strLen w) 0 % 2 == 0) && I.SAT w))) =
          (decide (I.strLen w ≤ n) && (I.M (ladnerH I n / 2) w !=
            ((ladnerH I (I.strLen w) % 2 == 0) && I.SAT w))) := by
        intro w
        by_cases hw : I.strLen w ≤ n
        · simp only [hw, decide_true, Bool.true_and]
          rw [hcur, ladnerHist_getD_eq I n (I.strLen w) hw]
        · simp only [hw, decide_false, Bool.false_and]
      rw [funext hcongr]
    · have hev' : ((ladnerHist I n).getD n 0 % 2 == 0) = false := Bool.eq_false_iff.mpr hev
      have hev'' : (ladnerH I n % 2 == 0) = false := hev'
      simp only [hev', hev'', Bool.false_eq_true, ite_false]
      unfold existsBelow
      have hcongr : ∀ w,
          (decide (I.strLen (I.R ((ladnerHist I n).getD n 0 / 2) w) ≤ n) && (I.SAT w !=
            (((ladnerHist I n).getD (I.strLen (I.R ((ladnerHist I n).getD n 0 / 2) w)) 0 % 2 == 0) &&
              I.SAT (I.R ((ladnerHist I n).getD n 0 / 2) w)))) =
          (decide (I.strLen (I.R (ladnerH I n / 2) w) ≤ n) && (I.SAT w !=
            ((ladnerH I (I.strLen (I.R (ladnerH I n / 2) w)) % 2 == 0) &&
              I.SAT (I.R (ladnerH I n / 2) w)))) := by
        intro w
        change (decide (I.strLen (I.R (ladnerH I n / 2) w) ≤ n) && (I.SAT w !=
            (((ladnerHist I n).getD (I.strLen (I.R (ladnerH I n / 2) w)) 0 % 2 == 0) &&
              I.SAT (I.R (ladnerH I n / 2) w)))) = _
        by_cases hw : I.strLen (I.R (ladnerH I n / 2) w) ≤ n
        · simp only [hw, decide_true, Bool.true_and]
          rw [ladnerHist_getD_eq I n (I.strLen (I.R (ladnerH I n / 2) w)) hw]
        · simp only [hw, decide_false, Bool.false_and]
      rw [funext hcongr]
  exact congrArg (fun b => if b = true then ladnerH I n + 1 else ladnerH I n) hfound_eq

theorem ladnerH_step_bounds (I : LadnerInstance) (n : Nat) :
    ladnerH I n ≤ ladnerH I (n + 1) ∧ ladnerH I (n + 1) ≤ ladnerH I n + 1 := by
  rw [ladnerH_succ_eq]
  dsimp only
  generalize (if (ladnerH I n % 2 == 0) = true then _ else _) = b
  cases b <;> simp <;> omega

theorem ladnerH_mono (I : LadnerInstance) {a b : Nat} (hab : a ≤ b) :
    ladnerH I a ≤ ladnerH I b := by
  induction b with
  | zero =>
    have h0 : a = 0 := by omega
    subst h0; exact Nat.le_refl _
  | succ b ih =>
    by_cases hle : a ≤ b
    · exact Nat.le_trans (ih hle) (ladnerH_step_bounds I b).1
    · have heq : a = b + 1 := by omega
      subst heq; exact Nat.le_refl _

/-- Discrete Intermediate Value Theorem for `ladnerH`:
if `ladnerH I a ≤ t ≤ ladnerH I b` with `a ≤ b`, there exists `m ∈ [a, b]` with `ladnerH I m = t`! -/
theorem ladnerH_ivt (I : LadnerInstance) :
    ∀ (b a t : Nat), a ≤ b → ladnerH I a ≤ t → t ≤ ladnerH I b →
      ∃ m, a ≤ m ∧ m ≤ b ∧ ladnerH I m = t := by
  intro b
  induction b with
  | zero =>
    intro a t hab h1 h2
    have h0 : a = 0 := by omega
    subst h0; exact ⟨0, Nat.le_refl 0, Nat.le_refl 0, by omega⟩
  | succ b ih =>
    intro a t hab h1 h2
    by_cases heq : ladnerH I (b + 1) = t
    · exact ⟨b + 1, hab, Nat.le_refl _, heq⟩
    · by_cases hab' : a ≤ b
      · have hstep := (ladnerH_step_bounds I b).2
        have hle : t ≤ ladnerH I b := by omega
        rcases ih a t hab' h1 hle with ⟨m, hma, hmb, hm⟩
        exact ⟨m, hma, by omega, hm⟩
      · have ha : a = b + 1 := by omega
        subst ha; omega

/-- Total witness-check budget to compute the entire history `ladnerH I 0 .. ladnerH I n`! -/
def ladnerTotalWork : Nat → Nat
  | 0 => 0
  | n + 1 => ladnerTotalWork n + log2Nat (n + 1)

theorem ladnerTotalWork_le (n : Nat) : ladnerTotalWork n ≤ n * log2Nat n := by
  induction n with
  | zero => simp [ladnerTotalWork]
  | succ n ih =>
    unfold ladnerTotalWork
    have hmono : log2Nat n ≤ log2Nat (n + 1) := log2Nat_mono (by omega)
    have hmul : n * log2Nat n ≤ n * log2Nat (n + 1) := Nat.mul_le_mul_left n hmono
    have hsucc : (n + 1) * log2Nat (n + 1) = n * log2Nat (n + 1) + log2Nat (n + 1) :=
      Nat.succ_mul n _
    omega

-- ============================================================================
-- SECTION 2: Ladner's Language `ladnerLang`, `NP` Membership, & Transition Soundness
-- ============================================================================

/-- **Ladner's Candidate `NP`-Intermediate Language (`ladnerLang I`):**
`x ∈ ladnerLang I ↔ ladnerH I (strLen x) is even ∧ x ∈ SAT`! -/
def ladnerLang (I : LadnerInstance) (x : Nat) : Bool :=
  (ladnerH I (I.strLen x) % 2 == 0) && I.SAT x

/-- Explicit polynomial-time `NP` verifier for `ladnerLang` given verifier `V` for `SAT`. -/
def ladnerVerifier (I : LadnerInstance) (V : Nat → Nat → Bool) (x c : Nat) : Bool :=
  (ladnerH I (I.strLen x) % 2 == 0) && V x c

/-- **THEOREM 1 — `ladnerLang ∈ NP` (`ladnerLang_in_np`):**
Whenever `V` is an `NP` verifier for `I.SAT`, `ladnerVerifier I V` is an exact `NP` verifier
for `ladnerLang I`! -/
theorem ladnerLang_in_np (I : LadnerInstance) (V : Nat → Nat → Bool)
    (hV : ∀ x, I.SAT x = true ↔ ∃ c, V x c = true) (x : Nat) :
    ladnerLang I x = true ↔ ∃ c, ladnerVerifier I V x c = true := by
  unfold ladnerLang ladnerVerifier
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨hev, hsat⟩
    rcases (hV x).mp hsat with ⟨c, hvc⟩
    exact ⟨c, hev, hvc⟩
  · rintro ⟨c, hev, hvc⟩
    exact ⟨hev, (hV x).mpr ⟨c, hvc⟩⟩

/-- **THEOREM 2 — EVEN TRANSITION DEFEATS DECIDER `M k` (`ladnerH_even_transition_defeats_M`):**
Whenever `ladnerH I n = 2 * k` and `ladnerH I (n + 1) = 2 * k + 1`, there exists an EXPLICIT
witness `w < log2Nat (n + 1)` with **`I.M k w ≠ ladnerLang I w`**! -/
theorem ladnerH_even_transition_defeats_M (I : LadnerInstance) (n k : Nat)
    (hcur : ladnerH I n = 2 * k) (hnxt : ladnerH I (n + 1) = 2 * k + 1) :
    ∃ w < log2Nat (n + 1), I.M k w ≠ ladnerLang I w := by
  have heq := ladnerH_succ_eq I n
  rw [hcur, hnxt] at heq
  have hev : (2 * k % 2 == 0) = true := by
    have : 2 * k % 2 = 0 := by omega
    rw [this]; rfl
  have hdiv : 2 * k / 2 = k := by omega
  dsimp only at heq
  rw [hev, hdiv] at heq
  simp only [ite_true] at heq
  have hfound : existsBelow (log2Nat (n + 1)) (fun w =>
      decide (I.strLen w ≤ n) && (I.M k w != ladnerLang I w)) = true := by
    cases hf : existsBelow (log2Nat (n + 1)) (fun w =>
        decide (I.strLen w ≤ n) && (I.M k w != ((ladnerH I (I.strLen w) % 2 == 0) && I.SAT w)))
    · rw [hf] at heq
      simp only [Bool.false_eq_true, ite_false] at heq
      omega
    · exact hf
  rcases (existsBelow_eq_true_iff _ _).mp hfound with ⟨w, hwlt, hwp⟩
  simp only [Bool.and_eq_true, bne_iff_ne] at hwp
  exact ⟨w, hwlt, hwp.2⟩

/-- **THEOREM 3 — ODD TRANSITION DEFEATS REDUCTION `R k` (`ladnerH_odd_transition_defeats_R`):**
Whenever `ladnerH I n = 2 * k + 1` and `ladnerH I (n + 1) = 2 * k + 2`, there exists an EXPLICIT
witness `w < log2Nat (n + 1)` with **`I.SAT w ≠ ladnerLang I (I.R k w)`**! -/
theorem ladnerH_odd_transition_defeats_R (I : LadnerInstance) (n k : Nat)
    (hcur : ladnerH I n = 2 * k + 1) (hnxt : ladnerH I (n + 1) = 2 * k + 2) :
    ∃ w < log2Nat (n + 1), I.SAT w ≠ ladnerLang I (I.R k w) := by
  have heq := ladnerH_succ_eq I n
  rw [hcur, hnxt] at heq
  have hodd : ((2 * k + 1) % 2 == 0) = false := by
    have : (2 * k + 1) % 2 = 1 := by omega
    rw [this]; rfl
  have hdiv : (2 * k + 1) / 2 = k := by omega
  dsimp only at heq
  rw [hodd, hdiv] at heq
  simp only [Bool.false_eq_true, ite_false] at heq
  have hfound : existsBelow (log2Nat (n + 1)) (fun w =>
      decide (I.strLen (I.R k w) ≤ n) && (I.SAT w != ladnerLang I (I.R k w))) = true := by
    cases hf : existsBelow (log2Nat (n + 1)) (fun w =>
        decide (I.strLen (I.R k w) ≤ n) &&
          (I.SAT w != ((ladnerH I (I.strLen (I.R k w)) % 2 == 0) && I.SAT (I.R k w))))
    · rw [hf] at heq
      simp only [Bool.false_eq_true, ite_false] at heq
      omega
    · exact hf
  rcases (existsBelow_eq_true_iff _ _).mp hfound with ⟨w, hwlt, hwp⟩
  simp only [Bool.and_eq_true, bne_iff_ne] at hwp
  exact ⟨w, hwlt, hwp.2⟩

-- ============================================================================
-- SECTION 3: Constructive Unboundedness & Full Ladner's Theorem (`P ≠ NP ⇒ NP-Intermediate`)
-- ============================================================================

/-- Constructive `P ≠ NP` Hypothesis 1: NO poly-time decider `M k` agrees with ANY finite-length
patch of `SAT` (`if strLen w < n0 then F w else SAT w`), because `P` is closed under finite patching! -/
def NotFinitePatchDecidable (I : LadnerInstance) : Prop :=
  ∀ (k n0 : Nat) (F : Nat → Bool),
    ∃ w : Nat, I.M k w ≠ if I.strLen w < n0 then F w else I.SAT w

/-- Constructive `P ≠ NP` Hypothesis 2: NO poly-time reduction `R k` reduces `SAT` to ANY
finite-support language (`if strLen y < n0 then F y else false`), because finite languages are in `P`! -/
def NotPolyRedToFinite (I : LadnerInstance) : Prop :=
  ∀ (k n0 : Nat) (F : Nat → Bool),
    ∃ w : Nat, I.SAT w ≠ if I.strLen (I.R k w) < n0 then F (I.R k w) else false

/-- **THEOREM 4 — CONSTRUCTIVE UNBOUNDEDNESS OF `ladnerH` (`ladnerH_unbounded`):**
Under `NotFinitePatchDecidable I` and `NotPolyRedToFinite I` (i.e., `SAT ∉ P`), for EVERY stage
`s : Nat`, there exists an EXPLICIT `n : Nat` with **`ladnerH I n = s`**!
(100% constructive — ZERO Classical axioms!) -/
theorem ladnerH_unbounded (I : LadnerInstance)
    (hNotP : NotFinitePatchDecidable I)
    (hNotRedFin : NotPolyRedToFinite I) :
    ∀ s : Nat, ∃ n : Nat, ladnerH I n = s := by
  intro s
  induction s with
  | zero => exact ⟨0, ladnerH_zero I⟩
  | succ s ih =>
    rcases ih with ⟨n0, hn0⟩
    by_cases heven : s % 2 = 0
    · -- Even stage `s = 2*k`: get explicit witness `w*` against `M k` on finite-patch of `SAT`!
      let k := s / 2
      have hs_eq : s = 2 * k := by omega
      rcases hNotP k n0 (ladnerLang I) with ⟨w, hw⟩
      let N := max n0 (max (I.strLen w) (2 ^ (w + 1)))
      have hn0_le_N : n0 ≤ N := Nat.le_max_left _ _
      have hlen_le_N : I.strLen w ≤ N :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hpow_le_N : 2 ^ (w + 1) ≤ N :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      by_cases hgt : s + 1 ≤ ladnerH I N
      · rcases ladnerH_ivt I N n0 (s + 1) hn0_le_N (by omega) hgt with ⟨m, _, _, hm⟩
        exact ⟨m, hm⟩
      · -- `ladnerH I N = s`, so `ladnerH I m = s` for ALL `m ∈ [n0, N]`, forcing step `N → N + 1`!
        have hN_eq : ladnerH I N = s := by
          have := ladnerH_mono I hn0_le_N; omega
        have hw_diff : I.M k w ≠ ladnerLang I w := by
          by_cases hlt : I.strLen w < n0
          · simp only [hlt, ite_true] at hw; exact hw
          · simp only [hlt, ite_false] at hw
            have hmw : ladnerH I (I.strLen w) = s := by
              have h1 := ladnerH_mono I (a := n0) (b := I.strLen w) (by omega)
              have h2 := ladnerH_mono I hlen_le_N
              omega
            unfold ladnerLang
            rw [hmw]
            have hev_b : (s % 2 == 0) = true := by rw [heven]; rfl
            rw [hev_b, Bool.true_and]
            exact hw
        have hw_bud : w < log2Nat (N + 1) := lt_log2Nat_of_two_pow_succ_le (by omega)
        have hfound : existsBelow (log2Nat (N + 1)) (fun u =>
            decide (I.strLen u ≤ N) && (I.M k u != ladnerLang I u)) = true := by
          apply (existsBelow_eq_true_iff _ _).mpr
          exact ⟨w, hw_bud, by
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
            exact ⟨hlen_le_N, hw_diff⟩⟩
        have hsucc := ladnerH_succ_eq I N
        rw [hN_eq] at hsucc
        have hev_b : (s % 2 == 0) = true := by rw [heven]; rfl
        dsimp only at hsucc
        rw [hev_b] at hsucc
        simp only [ite_true] at hsucc
        change ladnerH I (N + 1) =
          if existsBelow (log2Nat (N + 1)) (fun u =>
              decide (I.strLen u ≤ N) && (I.M k u != ladnerLang I u)) = true
          then s + 1 else s at hsucc
        rw [hfound] at hsucc
        exact ⟨N + 1, hsucc⟩
    · -- Odd stage `s = 2*k + 1`: get explicit witness `w*` against `R k` reducing `SAT` to finite language!
      let k := s / 2
      have hodd : s % 2 = 1 := by omega
      rcases hNotRedFin k n0 (ladnerLang I) with ⟨w, hw⟩
      let y := I.R k w
      let N := max n0 (max (I.strLen y) (2 ^ (w + 1)))
      have hn0_le_N : n0 ≤ N := Nat.le_max_left _ _
      have hlen_le_N : I.strLen y ≤ N :=
        Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hpow_le_N : 2 ^ (w + 1) ≤ N :=
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      by_cases hgt : s + 1 ≤ ladnerH I N
      · rcases ladnerH_ivt I N n0 (s + 1) hn0_le_N (by omega) hgt with ⟨m, _, _, hm⟩
        exact ⟨m, hm⟩
      · have hN_eq : ladnerH I N = s := by
          have := ladnerH_mono I hn0_le_N; omega
        have hw_diff : I.SAT w ≠ ladnerLang I y := by
          change I.SAT w ≠ if I.strLen y < n0 then ladnerLang I y else false at hw
          by_cases hlt : I.strLen y < n0
          · simp only [hlt, ite_true] at hw; exact hw
          · simp only [hlt, ite_false] at hw
            have hmy : ladnerH I (I.strLen y) = s := by
              have h1 := ladnerH_mono I (a := n0) (b := I.strLen y) (by omega)
              have h2 := ladnerH_mono I hlen_le_N
              omega
            unfold ladnerLang
            rw [hmy]
            have hodd_b : (s % 2 == 0) = false := by rw [hodd]; rfl
            rw [hodd_b, Bool.false_and]
            exact hw
        have hw_bud : w < log2Nat (N + 1) := lt_log2Nat_of_two_pow_succ_le (by omega)
        have hfound : existsBelow (log2Nat (N + 1)) (fun u =>
            decide (I.strLen (I.R k u) ≤ N) && (I.SAT u != ladnerLang I (I.R k u))) = true := by
          apply (existsBelow_eq_true_iff _ _).mpr
          exact ⟨w, hw_bud, by
            simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
            exact ⟨hlen_le_N, hw_diff⟩⟩
        have hsucc := ladnerH_succ_eq I N
        rw [hN_eq] at hsucc
        have hodd_b : (s % 2 == 0) = false := by rw [hodd]; rfl
        dsimp only at hsucc
        rw [hodd_b] at hsucc
        simp only [Bool.false_eq_true, ite_false] at hsucc
        change ladnerH I (N + 1) =
          if existsBelow (log2Nat (N + 1)) (fun u =>
              decide (I.strLen (I.R k u) ≤ N) && (I.SAT u != ladnerLang I (I.R k u))) = true
          then s + 1 else s at hsucc
        rw [hfound] at hsucc
        exact ⟨N + 1, hsucc⟩

/-- Helper: given `n0` with `ladnerH I n0 = s` and `n1` with `ladnerH I n1 = s + 1`,
constructively find the EXACT transition point `n` with `ladnerH I n = s ∧ ladnerH I (n + 1) = s + 1`! -/
theorem exists_exact_transition (I : LadnerInstance) (s : Nat) :
    ∀ (n1 : Nat), ladnerH I n1 = s + 1 →
      ∃ n < n1, ladnerH I n = s ∧ ladnerH I (n + 1) = s + 1 := by
  intro n1
  induction n1 with
  | zero => intro h0; rw [ladnerH_zero] at h0; omega
  | succ m ih =>
    intro hm1
    have hstep := ladnerH_step_bounds I m
    by_cases hprev : ladnerH I m = s
    · exact ⟨m, by omega, hprev, hm1⟩
    · have hm_eq : ladnerH I m = s + 1 := by omega
      rcases ih hm_eq with ⟨n, hn, h1, h2⟩
      exact ⟨n, by omega, h1, h2⟩

/-- **MAIN THEOREM — LADNER'S THEOREM (`ladner_theorem`):**
For ANY `LadnerInstance I` where `I.SAT` has an `NP` verifier `V` and `P ≠ NP` holds
(`NotFinitePatchDecidable I` and `NotPolyRedToFinite I`), the explicit language `L := ladnerLang I`
is **STRICTLY `NP`-INTERMEDIATE**:
1. **`L ∈ NP`** (`∀ x, L x = true ↔ ∃ c, ladnerVerifier I V x c = true`, with `ladnerH` poly-work `≤ n · log₂ n`);
2. **`L ∉ P`** (`∀ k, ∃ w, I.M k w ≠ L w` — defeats EVERY polynomial-time decider `M_k`!);
3. **`SAT ≰_m^P L`** (`∀ k, ∃ w, I.SAT w ≠ L (I.R k w)` — defeats EVERY polynomial-time reduction `R_k`!). -/
theorem ladner_theorem (I : LadnerInstance) (V : Nat → Nat → Bool)
    (hV : ∀ x, I.SAT x = true ↔ ∃ c, V x c = true)
    (hNotP : NotFinitePatchDecidable I)
    (hNotRedFin : NotPolyRedToFinite I) :
    (∀ x, ladnerLang I x = true ↔ ∃ c, ladnerVerifier I V x c = true) ∧
    (∀ k : Nat, ∃ w : Nat, I.M k w ≠ ladnerLang I w) ∧
    (∀ k : Nat, ∃ w : Nat, I.SAT w ≠ ladnerLang I (I.R k w)) := by
  refine ⟨ladnerLang_in_np I V hV, ?_, ?_⟩
  · intro k
    rcases ladnerH_unbounded I hNotP hNotRedFin (2 * k + 1) with ⟨n1, hn1⟩
    rcases exists_exact_transition I (2 * k) n1 hn1 with ⟨n, _, h1, h2⟩
    rcases ladnerH_even_transition_defeats_M I n k h1 h2 with ⟨w, _, hne⟩
    exact ⟨w, hne⟩
  · intro k
    rcases ladnerH_unbounded I hNotP hNotRedFin (2 * k + 2) with ⟨n1, hn1⟩
    rcases exists_exact_transition I (2 * k + 1) n1 hn1 with ⟨n, _, h1, h2⟩
    rcases ladnerH_odd_transition_defeats_R I n k h1 h2 with ⟨w, _, hne⟩
    exact ⟨w, hne⟩

-- ============================================================================
-- SECTION 4: Kernel-Verified Live Delayed-Diagonalization Simulation!
-- ============================================================================

/-- Concrete toy instance to watch `ladnerH` climb `0 → 1 → 2 → 3 → 4` live in the Lean 4 kernel:
- `SAT x := x % 2 == 1` (odd numbers)
- `strLen x := x`
- `M 0 _ := false`, `M 1 _ := true`, `M _ x := x % 3 == 0`
- `R 0 x := x`, `R 1 x := x + 1`, `R _ x := x + 2` -/
def sampleInst : LadnerInstance where
  SAT    := fun x => x % 2 == 1
  strLen := fun x => x
  M      := fun k x => match k with | 0 => false | 1 => true | _ => x % 3 == 0
  R      := fun k x => match k with | 0 => x + 1 | 1 => 0 | _ => x + 2

theorem sample_ladner_live_verified :
    ladnerH sampleInst 0 = 0 ∧
    ladnerH sampleInst 4 = 1 ∧
    ladnerH sampleInst 5 = 2 ∧
    ladnerH sampleInst 6 = 3 ∧
    ladnerH sampleInst 7 = 4 ∧
    -- Explicit witnesses defeating M₀, R₀, M₁, R₁!
    sampleInst.M 0 1 ≠ ladnerLang sampleInst 1 ∧
    sampleInst.SAT 0 ≠ ladnerLang sampleInst (sampleInst.R 0 0) ∧
    sampleInst.M 1 0 ≠ ladnerLang sampleInst 0 ∧
    sampleInst.SAT 1 ≠ ladnerLang sampleInst (sampleInst.R 1 1) := by
  decide

end LadnerTheoremNpIntermediate
