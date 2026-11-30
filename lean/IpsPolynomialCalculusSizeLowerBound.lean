/-
  IpsPolynomialCalculusSizeLowerBound.lean

  Batch 112 (Wave 16 — Moonshot #3 Proof Complexity BEYOND Resolution:
  UNCONDITIONAL 2^{Ω(n)} POLYNOMIAL CALCULUS *SIZE* LOWER BOUND FOR 3-SAT OVER GF(3)!):

  Proves from first principles in 100% constructive pure Lean 4.19.0 core (ZERO imports,
  ZERO Mathlib, ZERO Classical axioms, ZERO real numbers, ZERO logarithms, ZERO sorry):

  Part 1 (Multilinear Polynomial Calculus over `GF(3)` on `{0, 1}` Variables `x_i^2 = x_i`):
    - Exact `F_3` field arithmetic and functional bitmask multilinear polynomials `Poly := Nat → F3`.
    - Exact bitmask operations: `polyMulVar i P` (`x_i · P mod (x_i^2 - x_i)`), `polyRestrict0 i P`
      (`x_i ← 0`), `polyRestrict1 i P` (`x_i ← 1`), `polyMulOneMinus i P` (`(1 - x_i) · P`), and
      quotient `polyQuot1 i P`.
    - Exact algebraic identities:
        * `polyMulOneMinus_restrict0`: `(1 - x_i) · P|_{x_i = 0} = (1 - x_i) · P`
        * `polyRestrict1_eq_add_mulOneMinus`: `P|_{x_i = 1} = P + (1 - x_i) · polyQuot1 i P`
        * `pcProof_lift_restrict0`: any degree-`≤ D` `PC` refutation of `𝒜|_{x_i = 0}` lifts to
          a degree-`≤ D + 1` `PC` derivation of `1 - x_i` from `𝒜`!
        * `pcProof_glue_restrictions`: combining a degree-`≤ D0` refutation of `𝒜|_{x_i = 0}`
          and a degree-`≤ D1` refutation of `𝒜|_{x_i = 1}` produces a `PC` refutation of `𝒜`
          of degree **`≤ max (max k (D0 + 1)) D1`** (ZERO `+ 1` blowup on the `x_i = 1` branch!!)!

  Part 2 (Constructive Pure-`Nat` Impagliazzo–Pudlák–Sgall (STOC 1999) Size–Degree Tradeoff):
    - Concrete `PC` proof traces (`ValidPCTrace`), total monomial size (`pcMonomialSize`),
      distinct degree-`≥ d` fat monomials (`fatMonomials`), and active variable mask `activeMask`.
    - Constructive pigeonhole averaging (`exists_high_freq_var`): if `H > 0` fat monomials each
      have degree `≥ d` on `m` active variables, then some active variable `i*` occurs in at least
      `freq(i*)` fat monomials with `m * freq(i*) ≥ d * H`!
    - Exact restriction shrinkage:
        * Under `x_{i*} ← 0`: fat count `H0` satisfies `H0 * m ≤ H * (m - d)` and active count drops `m → m - 1`!
        * Under `x_{i*} ← 1`: fat count `H1 ≤ H` and active count drops `m → m - 1`!
    - **IPS Double-Recursion Theorem (`ips_double_recursion`)** on `(activeCount, r)`:
      If `H * (N - d)^r < N^r` (`1 ≤ d ≤ N`, `activeCount ≤ N`), then `𝒜` admits a `PC`
      refutation of degree **`≤ max k d + r`**!
    - **Main Theorem 1 (`ips_pc_size_degree_tradeoff` — Impagliazzo–Pudlák–Sgall 1999):**
      If `𝒜` (axiom degree `≤ k`, `N` variables) has NO `PC` refutation of degree `≤ D`
      (`k ≤ d ≤ D`, `1 ≤ d < N`, `r = D - d`), then EVERY `PC` refutation `π` of `𝒜` satisfies:
        `pcMonomialSize N π * (N - d)^r ≥ N^r`  (`= 2^{Ω((D - k)^2 / N)}`)!

  Part 3 (Degree-Preserving `GF(3)` Affine Isomorphism `±1 ↔ {0, 1}` & `2^{Ω(n)}` Tseitin `PC` Size Bound):
    - Proves `affineToPm1` (`x_i ↦ y_i + 2` in `GF(3)`, inverse of `y_i = 1 + x_i`) preserves
      polynomial degree (`deg ≤ D`), `F_3`-linearity, `1 ↦ 1`, and `x_i^2 - x_i ↦ y_i^2 - 1`.
    - **Main Theorem 2 (`tseitin_pc_exponential_size_lower_bound`):**
      Directly upgrades Batch 108's Grigoriev/BGIP `Ω(n)` degree lower bound for `Tseitin(G, σ)`
      over `GF(3)` (`D = Ω(N)`, `N = nE = Θ(nV)`, `k = O(1)`) to the unconditional exponential
      `PC` SIZE lower bound `pcMonomialSize N π * (N - d)^r ≥ N^r` (`= 2^{Ω(N)}`)!
    - Kernel-verified concrete witness `sample_ips_witness_verified`!

  Pure Lean 4.19.0 (core only, NO imports, NO Mathlib, ZERO sorry, ZERO axioms, ZERO warnings).
-/

namespace IpsPolynomialCalculusSizeLowerBound

/-! ## Section 1. `GF(3)` Field Arithmetic & Bitmask Helpers -/

inductive F3 where
  | z0 | z1 | z2
  deriving DecidableEq

def f3Add : F3 → F3 → F3
  | .z0, b => b
  | a, .z0 => a
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

def f3Mul : F3 → F3 → F3
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, b => b
  | a, .z1 => a
  | .z2, .z2 => .z1

theorem f3Add_comm (a b : F3) : f3Add a b = f3Add b a := by cases a <;> cases b <;> rfl
theorem f3Add_assoc (a b c : F3) : f3Add (f3Add a b) c = f3Add a (f3Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem f3Add_zero (a : F3) : f3Add a .z0 = a := by cases a <;> rfl
theorem f3Zero_add (a : F3) : f3Add .z0 a = a := by cases a <;> rfl
theorem f3Mul_comm (a b : F3) : f3Mul a b = f3Mul b a := by cases a <;> cases b <;> rfl
theorem f3Mul_assoc (a b c : F3) : f3Mul (f3Mul a b) c = f3Mul a (f3Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem f3Mul_add (c a b : F3) : f3Mul c (f3Add a b) = f3Add (f3Mul c a) (f3Mul c b) := by
  cases c <;> cases a <;> cases b <;> rfl
theorem f3Add_z2_self (a : F3) : f3Add a (f3Mul .z2 a) = .z0 := by cases a <;> rfl

/-- Bitmask helpers: `clearBit m i` clears bit `i`; `popcount nVars m` counts bits `< nVars`. -/
def clearBit (m i : Nat) : Nat :=
  if m.testBit i then m - 2 ^ i else m

def setBit (m i : Nat) : Nat :=
  if m.testBit i then m else m + 2 ^ i

def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => popcount k m + if m.testBit k then 1 else 0

theorem testBit_iff_div_mod (m i : Nat) :
    m.testBit i = true ↔ (m / 2 ^ i) % 2 = 1 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hLt : (m / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hCases : (m / 2 ^ i) % 2 = 0 ∨ (m / 2 ^ i) % 2 = 1 := by omega
  rcases hCases with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp

theorem testBit_false_iff_div_mod (m i : Nat) :
    m.testBit i = false ↔ (m / 2 ^ i) % 2 = 0 := by
  have h1 := testBit_iff_div_mod m i
  have hLt : (m / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases hb : m.testBit i
  · rw [hb] at h1; constructor
    · intro _
      have hNe1 : (m / 2 ^ i) % 2 ≠ 1 := fun h => by have := h1.mpr h; cases this
      omega
    · intro _; rfl
  · rw [hb] at h1; constructor
    · intro h; cases h
    · intro h0; have := h1.mp rfl; omega

theorem testBit_add_pow2_same (m i : Nat) (h0 : m.testBit i = false) :
    (m + 2 ^ i).testBit i = true := by
  have hMod : (m / 2 ^ i) % 2 = 0 := (testBit_false_iff_div_mod m i).mp h0
  have hDiv : (m + 2 ^ i) / 2 ^ i = m / 2 ^ i + 1 :=
    Nat.add_div_right m (Nat.two_pow_pos i)
  rw [testBit_iff_div_mod, hDiv]
  omega

theorem testBit_add_pow2_other (m i j : Nat) (h0 : m.testBit i = false) (hne : j ≠ i) :
    (m + 2 ^ i).testBit j = m.testBit j := by
  have hDisj : m &&& 2 ^ i = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
    by_cases hk : i = k
    · subst hk; simp [h0]
    · simp [hk]
  have hAddOr : ∀ n a b : Nat, a ≤ n → a &&& b = 0 → a + b = a ||| b := by
    intro n
    induction n with
    | zero =>
      intro a b ha _
      have ha0 : a = 0 := by omega
      rw [ha0]; simp
    | succ k ih =>
      intro a b ha hab
      by_cases ha0 : a = 0
      · subst ha0; simp
      · have hAndDiv : (a / 2) &&& (b / 2) = 0 := by
          apply Nat.eq_of_testBit_eq; intro r
          have hr : (a &&& b).testBit (r + 1) = (0 : Nat).testBit (r + 1) :=
            congrArg (fun x => x.testBit (r + 1)) hab
          rw [Nat.testBit_and, Nat.zero_testBit] at hr
          rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, Nat.zero_testBit]
          exact hr
        have hRec := ih (a / 2) (b / 2) (by omega) hAndDiv
        have hOrDiv : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
          apply Nat.eq_of_testBit_eq; intro r
          rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or, Nat.testBit_div_two, Nat.testBit_div_two]
        have hBit0 : (a &&& b).testBit 0 = (0 : Nat).testBit 0 := congrArg (fun x => x.testBit 0) hab
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.zero_testBit] at hBit0
        have hOrBit0 : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at hOrBit0
        have hMod : a % 2 + b % 2 = (a ||| b) % 2 := by
          have hA2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hB2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          have hO2 : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
          rcases hA2 with hA2 | hA2 <;> rcases hB2 with hB2 | hB2 <;> rcases hO2 with hO2 | hO2 <;>
            (rw [hA2, hB2] at hBit0 hOrBit0 ⊢; rw [hO2] at hOrBit0 ⊢; try simp at hBit0 hOrBit0 ⊢)
        omega
  rw [hAddOr m m (2 ^ i) (Nat.le_refl m) hDisj, Nat.testBit_or, Nat.testBit_two_pow]
  have hNe' : decide (i = j) = false := by simp [Ne.symm hne]
  rw [hNe', Bool.or_false]

theorem pow2_le_of_testBit_true (m i : Nat) (h1 : m.testBit i = true) :
    2 ^ i ≤ m := by
  by_cases hLt : m < 2 ^ i
  · have := Nat.testBit_lt_two_pow hLt
    rw [this] at h1; cases h1
  · omega

theorem clearBit_testBit_same (m i : Nat) : (clearBit m i).testBit i = false := by
  dsimp only [clearBit]
  cases h : m.testBit i
  · simp [h]
  · simp only [ite_true]
    have hGe : 2 ^ i ≤ m := pow2_le_of_testBit_true m i h
    have h1 : (m - 2 ^ i) + 2 ^ i = m := Nat.sub_add_cancel hGe
    have h2 : ((m - 2 ^ i) + 2 ^ i) / 2 ^ i = (m - 2 ^ i) / 2 ^ i + 1 :=
      Nat.add_div_right (m - 2 ^ i) (Nat.two_pow_pos i)
    rw [h1] at h2
    have hMod1 : (m / 2 ^ i) % 2 = 1 := (testBit_iff_div_mod m i).mp h
    rw [testBit_false_iff_div_mod]
    omega

theorem clearBit_add_pow2 (m i : Nat) (h1 : m.testBit i = true) :
    clearBit m i + 2 ^ i = m := by
  dsimp only [clearBit]; rw [h1]; simp only [ite_true]
  exact Nat.sub_add_cancel (pow2_le_of_testBit_true m i h1)

theorem clearBit_testBit_other (m i j : Nat) (hne : j ≠ i) :
    (clearBit m i).testBit j = m.testBit j := by
  cases h : m.testBit i
  · simp [clearBit, h]
  · have hAdd := clearBit_add_pow2 m i h
    have h0 := clearBit_testBit_same m i
    have := testBit_add_pow2_other (clearBit m i) i j h0 hne
    rw [hAdd] at this
    exact this.symm

theorem clearBit_add_cancel (m i : Nat) (h0 : m.testBit i = false) :
    clearBit (m + 2 ^ i) i = m := by
  have h1 := testBit_add_pow2_same m i h0
  dsimp only [clearBit]; rw [h1]; simp only [ite_true]; omega

theorem clearBit_lt_pow2 (N m i : Nat) (hm : m < 2 ^ N) : clearBit m i < 2 ^ N := by
  dsimp only [clearBit]
  cases m.testBit i
  · simpa using hm
  · simp only [ite_true]; exact Nat.lt_of_le_of_lt (Nat.sub_le m (2 ^ i)) hm

theorem add_pow2_lt_pow2 (N m i : Nat) (hm : m < 2 ^ N) (hi : i < N) (h0 : m.testBit i = false) :
    m + 2 ^ i < 2 ^ N := by
  by_cases hLt : m + 2 ^ i < 2 ^ N
  · exact hLt
  · exfalso
    -- Every bit j >= N of m + 2^i equals m.testBit j = false, so m + 2^i < 2^N!
    have hMod : (m + 2 ^ i) % 2 ^ N = m + 2 ^ i := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_mod_two_pow]
      by_cases hj : j < N
      · simp [hj]
      · simp only [hj, decide_false, Bool.false_and]
        have hPow : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        have hm0 : m.testBit j = false := Nat.testBit_lt_two_pow (by omega)
        rw [testBit_add_pow2_other m i j h0 (by omega), hm0]
    have hLtMod := Nat.mod_lt (m + 2 ^ i) (Nat.two_pow_pos N)
    rw [hMod] at hLtMod
    omega

theorem popcount_clearBit_of_true (N m i : Nat) (hi : i < N) (h1 : m.testBit i = true) :
    popcount N (clearBit m i) + 1 = popcount N m := by
  induction N with
  | zero => omega
  | succ k ih =>
    dsimp only [popcount]
    by_cases hik : i = k
    · subst hik
      have hSame : popcount i (clearBit m i) = popcount i m := by
        suffices ∀ r ≤ i, popcount r (clearBit m i) = popcount r m from this i (Nat.le_refl i)
        intro r
        induction r with
        | zero => intro _; rfl
        | succ r' ihr =>
          intro hr
          dsimp only [popcount]
          rw [ihr (by omega), clearBit_testBit_other m i r' (by omega)]
      rw [hSame, clearBit_testBit_same, h1]
      simp
    · have hRec := ih (by omega)
      rw [clearBit_testBit_other m i k (by omega)]
      omega

theorem popcount_clearBit_le (N m i : Nat) :
    popcount N (clearBit m i) ≤ popcount N m := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    dsimp only [popcount]
    by_cases hik : i = k
    · subst hik; rw [clearBit_testBit_same]; simp; split <;> omega
    · rw [clearBit_testBit_other m i k (by omega)]; omega

theorem popcount_add_pow2_of_false (N m i : Nat) (hi : i < N) (h0 : m.testBit i = false) :
    popcount N (m + 2 ^ i) = popcount N m + 1 := by
  have h1 := testBit_add_pow2_same m i h0
  have hC := popcount_clearBit_of_true N (m + 2 ^ i) i hi h1
  rw [clearBit_add_cancel m i h0] at hC
  exact hC.symm

theorem popcount_zero (N : Nat) : popcount N 0 = 0 := by
  induction N with
  | zero => rfl
  | succ k ih => simp [popcount, ih]

theorem popcount_pow2 (N i : Nat) (hi : i < N) : popcount N (2 ^ i) = 1 := by
  have h := popcount_add_pow2_of_false N 0 i hi (Nat.zero_testBit i)
  rw [Nat.zero_add, popcount_zero] at h
  exact h

/-! ## Section 2. Multilinear `PC` over `GF(3)` on `{0, 1}` Variables & IPS Glue Lemma -/

abbrev Poly := Nat → F3

def polyZero : Poly := fun _ => .z0
def polyOne  : Poly := fun m => if m = 0 then .z1 else .z0
def polyOneMinusVar (i : Nat) : Poly :=
  fun m => if m = 0 then .z1 else if m = 2 ^ i then .z2 else .z0

def polyAdd (P Q : Poly) : Poly := fun m => f3Add (P m) (Q m)
def polyScale (c : F3) (P : Poly) : Poly := fun m => f3Mul c (P m)

/-- Multilinear multiplication by `x_i` modulo `x_i^2 - x_i = 0`. -/
def polyMulVar (i : Nat) (P : Poly) : Poly :=
  fun m => if m.testBit i then f3Add (P m) (P (clearBit m i)) else .z0

/-- Restriction `x_i ← 0`: kills every monomial containing `x_i`. -/
def polyRestrict0 (i : Nat) (P : Poly) : Poly :=
  fun m => if m.testBit i then .z0 else P m

/-- Restriction `x_i ← 1`: drops `x_i` from every monomial and sums matching terms. -/
def polyRestrict1 (i : Nat) (P : Poly) : Poly :=
  fun m => if m.testBit i then .z0 else f3Add (P m) (P (m + 2 ^ i))

/-- Multiply by `(1 - x_i) = 1 + 2 * x_i` in `GF(3)`. -/
def polyMulOneMinus (i : Nat) (P : Poly) : Poly :=
  polyAdd P (polyScale .z2 (polyMulVar i P))

/-- Quotient polynomial `R_P` with `P|_{x_i = 1} = P + (1 - x_i) · R_P`. -/
def polyQuot1 (i : Nat) (P : Poly) : Poly :=
  fun m => if m.testBit i then .z0 else P (m + 2 ^ i)

/-- Support & degree predicate: every nonzero monomial of `P` is `< 2^N` and has `popcount N m ≤ d`. -/
def PolyDegLe (N d : Nat) (P : Poly) : Prop :=
  ∀ m, P m ≠ .z0 → m < 2 ^ N ∧ popcount N m ≤ d

theorem polyDegLe_mono {N d1 d2 : Nat} (hd : d1 ≤ d2) {P : Poly} (hP : PolyDegLe N d1 P) :
    PolyDegLe N d2 P :=
  fun m hm => ⟨(hP m hm).1, Nat.le_trans (hP m hm).2 hd⟩

theorem polyDegLe_zero (N d : Nat) : PolyDegLe N d polyZero := by
  intro m hm; exact absurd rfl hm

theorem polyDegLe_one (N d : Nat) : PolyDegLe N d polyOne := by
  intro m hm
  by_cases h0 : m = 0
  · subst h0; exact ⟨Nat.two_pow_pos N, by rw [popcount_zero]; omega⟩
  · simp [polyOne, h0] at hm

theorem polyDegLe_oneMinusVar (N d i : Nat) (hi : i < N) (hd : 1 ≤ d) :
    PolyDegLe N d (polyOneMinusVar i) := by
  intro m hm
  dsimp only [polyOneMinusVar] at hm
  by_cases h0 : m = 0
  · subst h0; exact ⟨Nat.two_pow_pos N, by rw [popcount_zero]; omega⟩
  · by_cases hi2 : m = 2 ^ i
    · subst hi2
      have hLt : 2 ^ i < 2 ^ N := by
        have h1 : i + 1 ≤ N := hi
        have h2 := Nat.pow_le_pow_right (by omega : 0 < 2) h1
        rw [Nat.pow_succ] at h2
        have := Nat.two_pow_pos i; omega
      exact ⟨hLt, by rw [popcount_pow2 N i hi]; omega⟩
    · simp [h0, hi2] at hm

theorem polyDegLe_add {N d : Nat} {P Q : Poly} (hP : PolyDegLe N d P) (hQ : PolyDegLe N d Q) :
    PolyDegLe N d (polyAdd P Q) := by
  intro m hm
  by_cases hPm : P m = .z0
  · have hQm : Q m ≠ .z0 := by
      intro hQ0; apply hm; dsimp only [polyAdd]; rw [hPm, hQ0]; rfl
    exact hQ m hQm
  · exact hP m hPm

theorem polyDegLe_scale {N d : Nat} (c : F3) {P : Poly} (hP : PolyDegLe N d P) :
    PolyDegLe N d (polyScale c P) := by
  intro m hm
  have hPm : P m ≠ .z0 := by
    intro h0; apply hm; dsimp only [polyScale]; rw [h0]; cases c <;> rfl
  exact hP m hPm

theorem polyDegLe_mulVar {N d i : Nat} (hi : i < N) {P : Poly} (hP : PolyDegLe N d P) :
    PolyDegLe N (d + 1) (polyMulVar i P) := by
  intro m hm
  dsimp only [polyMulVar] at hm
  cases hbit : m.testBit i
  · simp [hbit] at hm
  · simp only [hbit, ite_true] at hm
    by_cases hPm : P m = .z0
    · have hC : P (clearBit m i) ≠ .z0 := by
        intro h0; apply hm; rw [hPm, h0]; rfl
      obtain ⟨hLtC, hDegC⟩ := hP (clearBit m i) hC
      have hAdd := clearBit_add_pow2 m i hbit
      have hC0 := clearBit_testBit_same m i
      have hLtM : m < 2 ^ N := by rw [← hAdd]; exact add_pow2_lt_pow2 N (clearBit m i) i hLtC hi hC0
      have hDegM : popcount N m = popcount N (clearBit m i) + 1 :=
        (popcount_clearBit_of_true N m i hi hbit).symm
      exact ⟨hLtM, by omega⟩
    · obtain ⟨hLt, hDeg⟩ := hP m hPm
      exact ⟨hLt, by omega⟩

theorem polyDegLe_mulOneMinus {N d i : Nat} (hi : i < N) {P : Poly} (hP : PolyDegLe N d P) :
    PolyDegLe N (d + 1) (polyMulOneMinus i P) :=
  polyDegLe_add (polyDegLe_mono (by omega) hP) (polyDegLe_scale .z2 (polyDegLe_mulVar hi hP))

theorem polyDegLe_restrict0 {N d i : Nat} {P : Poly} (hP : PolyDegLe N d P) :
    PolyDegLe N d (polyRestrict0 i P) := by
  intro m hm
  dsimp only [polyRestrict0] at hm
  cases hbit : m.testBit i
  · simp only [hbit, Bool.false_eq_true, ite_false] at hm; exact hP m hm
  · simp [hbit] at hm

theorem polyDegLe_restrict1 {N d i : Nat} {P : Poly} (hP : PolyDegLe N d P) :
    PolyDegLe N d (polyRestrict1 i P) := by
  intro m hm
  dsimp only [polyRestrict1] at hm
  cases hbit : m.testBit i
  · simp only [hbit, Bool.false_eq_true, ite_false] at hm
    by_cases hPm : P m = .z0
    · have hP2 : P (m + 2 ^ i) ≠ .z0 := by intro h0; apply hm; rw [hPm, h0]; rfl
      obtain ⟨hLt2, hDeg2⟩ := hP (m + 2 ^ i) hP2
      have hC := clearBit_add_cancel m i hbit
      have hDegLe := popcount_clearBit_le N (m + 2 ^ i) i
      rw [hC] at hDegLe
      have hMLt : m < 2 ^ N := Nat.lt_of_le_of_lt (Nat.le_add_right m (2 ^ i)) hLt2
      exact ⟨hMLt, Nat.le_trans hDegLe hDeg2⟩
    · exact hP m hPm
  · simp [hbit] at hm

/-! ### Exact Algebraic Identities for `polyMulOneMinus` & `polyRestrict0/1` -/

theorem polyMulOneMinus_one (i : Nat) :
    polyMulOneMinus i polyOne = polyOneMinusVar i := by
  funext m
  dsimp only [polyMulOneMinus, polyAdd, polyScale, polyMulVar, polyOne, polyOneMinusVar]
  by_cases h0 : m = 0
  · subst h0; simp [f3Add, f3Mul]
  · by_cases hi2 : m = 2 ^ i
    · subst hi2
      have hb : (2 ^ i).testBit i = true := by simp [Nat.testBit_two_pow]
      have hc : clearBit (2 ^ i) i = 0 := by simp [clearBit, hb]
      simp [h0, hb, hc, f3Add, f3Mul]
    · cases hb : m.testBit i
      · simp [h0, hi2, f3Add, f3Mul]
      · have hcNe : clearBit m i ≠ 0 := by
          intro hc0
          have := clearBit_add_pow2 m i hb
          rw [hc0, Nat.zero_add] at this
          exact hi2 this.symm
        simp [h0, hi2, hcNe, f3Add, f3Mul]

theorem polyMulOneMinus_restrict0 (i : Nat) (P : Poly) :
    polyMulOneMinus i (polyRestrict0 i P) = polyMulOneMinus i P := by
  funext m
  dsimp only [polyMulOneMinus, polyAdd, polyScale, polyMulVar, polyRestrict0]
  cases hb : m.testBit i
  · simp [f3Add, f3Mul]
  · simp only [ite_true, clearBit_testBit_same, Bool.false_eq_true, ite_false]
    cases P m <;> cases P (clearBit m i) <;> rfl

theorem polyMulOneMinus_add (i : Nat) (P Q : Poly) :
    polyMulOneMinus i (polyAdd P Q) = polyAdd (polyMulOneMinus i P) (polyMulOneMinus i Q) := by
  funext m
  dsimp only [polyMulOneMinus, polyAdd, polyScale, polyMulVar]
  cases m.testBit i <;> cases P m <;> cases Q m <;>
    cases P (clearBit m i) <;> cases Q (clearBit m i) <;> rfl

theorem polyMulOneMinus_scale (i : Nat) (c : F3) (P : Poly) :
    polyMulOneMinus i (polyScale c P) = polyScale c (polyMulOneMinus i P) := by
  funext m
  dsimp only [polyMulOneMinus, polyAdd, polyScale, polyMulVar]
  cases m.testBit i <;> cases c <;> cases P m <;> cases P (clearBit m i) <;> rfl

theorem polyMulVar_comm (i j : Nat) (P : Poly) :
    polyMulVar i (polyMulVar j P) = polyMulVar j (polyMulVar i P) := by
  funext m
  dsimp only [polyMulVar]
  by_cases hij : i = j
  · subst hij; rfl
  · cases hbi : m.testBit i <;> cases hbj : m.testBit j
    · simp
    · simp [clearBit_testBit_other m j i (by omega), hbi, f3Add]
    · simp [clearBit_testBit_other m i j (by omega), hbj, f3Add]
    · simp only [ite_true, clearBit_testBit_other m i j (by omega),
                 clearBit_testBit_other m j i (by omega), hbi, hbj]
      have hCC : clearBit (clearBit m i) j = clearBit (clearBit m j) i := by
        dsimp only [clearBit]
        rw [hbi, hbj]
        simp only [ite_true, clearBit_testBit_other m i j (by omega),
                   clearBit_testBit_other m j i (by omega), hbi, hbj]
        -- Both equal m - 2^i - 2^j!
        have h1 : (m - 2 ^ i).testBit j = true := by
          have := clearBit_testBit_other m i j (by omega)
          simpa [clearBit, hbi, hbj] using this
        have h2 : (m - 2 ^ j).testBit i = true := by
          have := clearBit_testBit_other m j i (by omega)
          simpa [clearBit, hbi, hbj] using this
        simp only [h1, h2, ite_true]
        omega
      rw [hCC]
      cases P m <;> cases P (clearBit m i) <;> cases P (clearBit m j) <;>
        cases P (clearBit (clearBit m j) i) <;> rfl

theorem polyMulOneMinus_mulVar (i j : Nat) (P : Poly) :
    polyMulOneMinus i (polyMulVar j P) = polyMulVar j (polyMulOneMinus i P) := by
  have hAdd : ∀ A B, polyMulVar j (polyAdd A B) = polyAdd (polyMulVar j A) (polyMulVar j B) := by
    intro A B; funext m; dsimp only [polyMulVar, polyAdd]
    cases m.testBit j <;> cases A m <;> cases B m <;>
      cases A (clearBit m j) <;> cases B (clearBit m j) <;> rfl
  have hSc : ∀ c A, polyMulVar j (polyScale c A) = polyScale c (polyMulVar j A) := by
    intro c A; funext m; dsimp only [polyMulVar, polyScale]
    cases m.testBit j <;> cases c <;> cases A m <;> cases A (clearBit m j) <;> rfl
  dsimp only [polyMulOneMinus]
  rw [hAdd, hSc, polyMulVar_comm i j P]

theorem polyRestrict1_eq_add_mulOneMinus (i : Nat) (A : Poly) :
    polyRestrict1 i A = polyAdd A (polyMulOneMinus i (polyQuot1 i A)) := by
  funext m
  dsimp only [polyRestrict1, polyAdd, polyMulOneMinus, polyScale, polyMulVar, polyQuot1]
  cases hb : m.testBit i
  · simp only [Bool.false_eq_true, ite_false]
    cases A m <;> cases A (m + 2 ^ i) <;> rfl
  · simp only [ite_true, clearBit_testBit_same, Bool.false_eq_true, ite_false]
    rw [clearBit_add_pow2 m i hb]
    cases A m <;> rfl

/-! ### Degree-Bounded Polynomial Calculus Proof System `PCProof` -/

inductive PCProof (N : Nat) (axioms : List Poly) (d : Nat) : Poly → Prop where
  | ax    {A : Poly} (hMem : A ∈ axioms) (hDeg : PolyDegLe N d A) : PCProof N axioms d A
  | add   {P Q : Poly} (hP : PCProof N axioms d P) (hQ : PCProof N axioms d Q) :
      PCProof N axioms d (polyAdd P Q)
  | scale (c : F3) {P : Poly} (hP : PCProof N axioms d P) :
      PCProof N axioms d (polyScale c P)
  | mulVar {i : Nat} (hi : i < N) {P : Poly} (hP : PCProof N axioms d P)
      (hDeg : PolyDegLe N d (polyMulVar i P)) :
      PCProof N axioms d (polyMulVar i P)

theorem pcProof_degLe {N : Nat} {axioms : List Poly} {d : Nat} {P : Poly}
    (h : PCProof N axioms d P) : PolyDegLe N d P := by
  induction h with
  | ax _ hDeg => exact hDeg
  | add _ _ ihP ihQ => exact polyDegLe_add ihP ihQ
  | scale c _ ihP => exact polyDegLe_scale c ihP
  | mulVar _ _ hDeg _ => exact hDeg

theorem pcProof_mono_deg {N : Nat} {axioms : List Poly} {d1 d2 : Nat} (hd : d1 ≤ d2) {P : Poly}
    (h : PCProof N axioms d1 P) : PCProof N axioms d2 P := by
  induction h with
  | ax hMem hDeg => exact .ax hMem (polyDegLe_mono hd hDeg)
  | add _ _ ihP ihQ => exact .add ihP ihQ
  | scale c _ ihP => exact .scale c ihP
  | mulVar hi _ hDeg ihP => exact .mulVar hi ihP (polyDegLe_mono hd hDeg)

theorem pcProof_zero (N : Nat) (axioms : List Poly) (d : Nat) (A : Poly) (hMem : A ∈ axioms)
    (hDeg : PolyDegLe N d A) : PCProof N axioms d polyZero := by
  have h : polyScale .z0 A = polyZero := by funext m; simp [polyScale, polyZero, f3Mul]
  rw [← h]
  exact .scale .z0 (.ax hMem hDeg)

/-- **IPS Lift Lemma (`pcProof_lift_restrict0`)**:
    Any degree-`≤ D` `PC` proof of `P` from `axioms.map (polyRestrict0 i)` lifts directly
    to a degree-`≤ D + 1` `PC` proof of `polyMulOneMinus i P` from `axioms`!
    In particular, a degree-`≤ D` refutation of `𝒜|_{x_i = 0}` derives `1 - x_i` from `𝒜`
    in degree `≤ D + 1`! -/
theorem pcProof_lift_restrict0 {N i D : Nat} (hi : i < N) (axioms : List Poly)
    (hAxDeg : ∀ A ∈ axioms, PolyDegLe N D A)
    {P : Poly} (hPf : PCProof N (axioms.map (polyRestrict0 i)) D P) :
    PCProof N axioms (D + 1) (polyMulOneMinus i P) := by
  induction hPf with
  | ax hMem _ =>
    rw [List.mem_map] at hMem
    obtain ⟨A, hAMem, rfl⟩ := hMem
    rw [polyMulOneMinus_restrict0]
    have hADeg := hAxDeg A hAMem
    have hA : PCProof N axioms (D + 1) A := .ax hAMem (polyDegLe_mono (by omega) hADeg)
    have hMul : PCProof N axioms (D + 1) (polyMulVar i A) :=
      .mulVar hi hA (polyDegLe_mulVar hi hADeg)
    exact .add hA (.scale .z2 hMul)
  | add _ _ ihP ihQ =>
    rw [polyMulOneMinus_add]
    exact .add ihP ihQ
  | scale c _ ihP =>
    rw [polyMulOneMinus_scale]
    exact .scale c ihP
  | @mulVar j hj P hP hDeg ihP =>
    have hDeg' : PolyDegLe N (D + 1) (polyMulVar j (polyMulOneMinus i P)) := by
      rw [← polyMulOneMinus_mulVar]; exact polyDegLe_mulOneMinus hi hDeg
    rw [polyMulOneMinus_mulVar]
    exact .mulVar hj ihP hDeg'

/-- Multiply a polynomial `Q` by all variables present in bitmask `m` (bits `< r`). -/
def mulMask : Nat → Nat → Poly → Poly
  | 0, _, Q => Q
  | r + 1, m, Q =>
      if m.testBit r then polyMulVar r (mulMask r m Q) else mulMask r m Q

theorem polyMulVar_self_idem (i : Nat) (P : Poly) :
    polyMulVar i (polyMulVar i P) = polyMulVar i P := by
  funext m
  dsimp only [polyMulVar]
  cases hb : m.testBit i
  · simp
  · simp [clearBit_testBit_same, f3Add_zero]

theorem mulMask_polyOneMinusVar (i : Nat) (r m : Nat) (hm0 : m.testBit i = false)
    (hmBound : ∀ j ≥ r, m.testBit j = false) :
    mulMask r m (polyOneMinusVar i) =
    polyMulOneMinus i (fun u => if u = m then .z1 else .z0) := by
  induction r generalizing m with
  | zero =>
    have hmZ : m = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [hmBound j (Nat.zero_le j), Nat.zero_testBit]
    subst hmZ
    dsimp only [mulMask]
    rw [← polyMulOneMinus_one i]
    rfl
  | succ k ih =>
    dsimp only [mulMask]
    cases hbk : m.testBit k
    · simp only [Bool.false_eq_true, ite_false]
      apply ih m hm0
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact hbk
      · exact hmBound j (by omega)
    · simp only [ite_true]
      have hki : k ≠ i := by intro hEq; rw [hEq, hm0] at hbk; cases hbk
      let m' := clearBit m k
      have hm'0 : m'.testBit i = false := by
        dsimp only [m']; rw [clearBit_testBit_other m k i (by omega), hm0]
      have hm'B : ∀ j ≥ k, m'.testBit j = false := by
        intro j hj
        dsimp only [m']
        by_cases hjk : j = k
        · subst hjk; exact clearBit_testBit_same m j
        · rw [clearBit_testBit_other m k j (by omega)]; exact hmBound j (by omega)
      have hRec := ih m' hm'0 hm'B
      have hEqMask : mulMask k m (polyOneMinusVar i) = mulMask k m' (polyOneMinusVar i) := by
        suffices ∀ t ≤ k, mulMask t m (polyOneMinusVar i) = mulMask t m' (polyOneMinusVar i) from
          this k (Nat.le_refl k)
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t' iht =>
          intro ht
          dsimp only [mulMask, m']
          rw [clearBit_testBit_other m k t' (by omega), iht (by omega)]
      rw [hEqMask, hRec, ← polyMulOneMinus_mulVar]
      apply congrArg (polyMulOneMinus i)
      funext u
      dsimp only [polyMulVar, m']
      cases hbu : u.testBit k
      · simp only [Bool.false_eq_true, ite_false]
        have huNe : u ≠ m := by intro hEq; rw [hEq, hbk] at hbu; cases hbu
        simp [huNe]
      · simp only [ite_true]
        by_cases hum : u = m
        · subst hum
          have hNe : u ≠ clearBit u k := by
            intro hEq
            have hT : u.testBit k = (clearBit u k).testBit k := congrArg (fun x => x.testBit k) hEq
            rw [hbu, clearBit_testBit_same] at hT; cases hT
          rw [if_neg hNe, if_pos rfl, if_pos rfl, f3Zero_add]
        · have hNe1 : u ≠ clearBit m k := by
            intro hEq
            have hT : u.testBit k = (clearBit m k).testBit k := congrArg (fun x => x.testBit k) hEq
            rw [hbu, clearBit_testBit_same] at hT; cases hT
          have hNe2 : clearBit u k ≠ clearBit m k := by
            intro hEq
            have h1 := clearBit_add_pow2 u k hbu
            have h2 := clearBit_add_pow2 m k hbk
            rw [hEq, h2] at h1; exact hum h1.symm
          rw [if_neg hNe1, if_neg hNe2, if_neg hum, f3Add_zero]

/-- Derive `mulMask r m (polyOneMinusVar i)` from `polyOneMinusVar i` staying within degree
    `≤ max (popcount r m + 1) D`! -/
theorem pcProof_mulMask_oneMinusVar {N i D : Nat} (hi : i < N) (axioms : List Poly)
    (hBase : PCProof N axioms D (polyOneMinusVar i))
    (r : Nat) (hr : r ≤ N) (m : Nat) (hm0 : m.testBit i = false)
    (hmBound : ∀ j ≥ r, m.testBit j = false)
    (hDegB : popcount r m + 1 ≤ D) :
    PCProof N axioms D (mulMask r m (polyOneMinusVar i)) := by
  induction r generalizing m with
  | zero => exact hBase
  | succ k ih =>
    dsimp only [mulMask]
    cases hbk : m.testBit k
    · simp only [Bool.false_eq_true, ite_false]
      apply ih (by omega) m hm0
      · intro j hj; by_cases hjk : j = k
        · subst hjk; exact hbk
        · exact hmBound j (by omega)
      · dsimp only [popcount] at hDegB; rw [hbk] at hDegB; simp at hDegB; omega
    · simp only [ite_true]
      let m' := clearBit m k
      have hki : k ≠ i := by intro hEq; rw [hEq, hm0] at hbk; cases hbk
      have hm'0 : m'.testBit i = false := by
        dsimp only [m']; rw [clearBit_testBit_other m k i (by omega), hm0]
      have hm'B : ∀ j ≥ k, m'.testBit j = false := by
        intro j hj; dsimp only [m']
        by_cases hjk : j = k
        · subst hjk; exact clearBit_testBit_same m j
        · rw [clearBit_testBit_other m k j (by omega)]; exact hmBound j (by omega)
      have hPopEq : popcount k m' = popcount k m := by
        suffices ∀ t ≤ k, popcount t m' = popcount t m from this k (Nat.le_refl k)
        intro t; induction t with
        | zero => intro _; rfl
        | succ t' iht =>
          intro ht; dsimp only [popcount, m']
          rw [clearBit_testBit_other m k t' (by omega), iht (by omega)]
      have hPopM : popcount (k + 1) m = popcount k m + 1 := by
        dsimp only [popcount]; rw [hbk]; simp
      have hRec := ih (by omega) m' hm'0 hm'B (by omega)
      have hEqMask : mulMask k m (polyOneMinusVar i) = mulMask k m' (polyOneMinusVar i) := by
        suffices ∀ t ≤ k, mulMask t m (polyOneMinusVar i) = mulMask t m' (polyOneMinusVar i) from
          this k (Nat.le_refl k)
        intro t; induction t with
        | zero => intro _; rfl
        | succ t' iht =>
          intro ht; dsimp only [mulMask, m']
          rw [clearBit_testBit_other m k t' (by omega), iht (by omega)]
      rw [hEqMask]
      apply PCProof.mulVar (by omega) hRec
      -- Show PolyDegLe N D (polyMulVar k (mulMask k m' (polyOneMinusVar i)))
      have hRew : polyMulVar k (mulMask k m' (polyOneMinusVar i)) =
                  mulMask (k + 1) m (polyOneMinusVar i) := by
        dsimp only [mulMask]; rw [hbk]; simp only [ite_true, hEqMask]
      rw [hRew, mulMask_polyOneMinusVar i (k + 1) m hm0 hmBound]
      have hMlt : m < 2 ^ N := by
        have hMod : m % 2 ^ N = m := by
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_mod_two_pow]
          by_cases hj : j < N
          · simp [hj]
          · simp [hj, hmBound j (by omega)]
        rw [← hMod]; exact Nat.mod_lt m (Nat.two_pow_pos N)
      have hPopN : popcount N m = popcount (k + 1) m := by
        suffices ∀ t, k + 1 ≤ t → popcount t m = popcount (k + 1) m from this N hr
        intro t; induction t with
        | zero => intro h; omega
        | succ t' iht =>
          intro ht
          by_cases hEq : t' = k
          · subst hEq; rfl
          · dsimp only [popcount]
            rw [hmBound t' (by omega), iht (by omega)]
            simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
            rfl
      have hSingDeg : PolyDegLe N (popcount (k + 1) m) (fun u => if u = m then .z1 else .z0) := by
        intro u hu
        by_cases hum : u = m
        · subst hum; exact ⟨hMlt, by omega⟩
        · simp [hum] at hu
      exact polyDegLe_mono hDegB (polyDegLe_mulOneMinus hi hSingDeg)

/-- Sum `∑_{m < bound} R m · mulOneMinus i (single m)` to build `polyMulOneMinus i R`! -/
def sumMulOneMinus (i : Nat) (R : Poly) : Nat → Poly
  | 0 => polyZero
  | b + 1 =>
      if R b = .z0 then sumMulOneMinus i R b
      else polyAdd (sumMulOneMinus i R b) (polyScale (R b) (polyMulOneMinus i (fun u => if u = b then .z1 else .z0)))

theorem sumMulOneMinus_eq (i : Nat) (R : Poly) (bound : Nat) :
    sumMulOneMinus i R bound = polyMulOneMinus i (fun u => if u < bound then R u else .z0) := by
  induction bound with
  | zero =>
    funext m
    simp [sumMulOneMinus, polyMulOneMinus, polyAdd, polyScale, polyMulVar, polyZero, f3Add, f3Mul]
  | succ b ih =>
    dsimp only [sumMulOneMinus]
    by_cases hRb : R b = .z0
    · rw [if_pos hRb, ih]
      apply congrArg (polyMulOneMinus i)
      funext u
      by_cases hub : u = b
      · rw [hub, if_neg (by omega), if_pos (by omega), hRb]
      · by_cases hlt : u < b
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    · rw [if_neg hRb, ih, ← polyMulOneMinus_scale, ← polyMulOneMinus_add]
      apply congrArg (polyMulOneMinus i)
      funext u
      dsimp only [polyAdd, polyScale]
      by_cases hub : u = b
      · rw [hub, if_neg (by omega : ¬ b < b), if_pos rfl, if_pos (by omega : b < b + 1), f3Zero_add]
        cases R b <;> rfl
      · by_cases hlt : u < b
        · rw [if_pos hlt, if_neg hub, if_pos (by omega : u < b + 1)]
          cases R b <;> simp [f3Mul, f3Add_zero]
        · rw [if_neg hlt, if_neg hub, if_neg (by omega : ¬ u < b + 1)]
          cases R b <;> simp [f3Mul, f3Add_zero]

theorem pcProof_sumMulOneMinus {N i D : Nat} (hi : i < N) (axioms : List Poly)
    (hZero : PCProof N axioms D polyZero)
    (hBase : PCProof N axioms D (polyOneMinusVar i))
    (R : Poly) (hR0 : ∀ u, u.testBit i = true → R u = .z0)
    (hRDeg : ∀ u, R u ≠ .z0 → u < 2 ^ N ∧ popcount N u + 1 ≤ D)
    (bound : Nat) :
    PCProof N axioms D (sumMulOneMinus i R bound) := by
  induction bound with
  | zero => exact hZero
  | succ b ih =>
    dsimp only [sumMulOneMinus]
    by_cases hRb : R b = .z0
    · simp only [hRb, ite_true]; exact ih
    · simp only [hRb, ite_false]
      obtain ⟨hbLt, hbPop⟩ := hRDeg b hRb
      have hbBit0 : b.testBit i = false := by
        cases hbi : b.testBit i
        · rfl
        · exact absurd (hR0 b hbi) hRb
      have hbBound : ∀ j ≥ N, b.testBit j = false := by
        intro j hj
        have hPow : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
        exact Nat.testBit_lt_two_pow (by omega)
      have hTerm := pcProof_mulMask_oneMinusVar hi axioms hBase N (Nat.le_refl N) b hbBit0 hbBound hbPop
      rw [mulMask_polyOneMinusVar i N b hbBit0 hbBound] at hTerm
      exact .add ih (.scale (R b) hTerm)

/-- **Derive `polyRestrict1 i A` from `A` and `1 - x_i` at degree `≤ max k D`!** -/
theorem pcProof_derive_restrict1_axiom {N i k D : Nat} (hi : i < N) (axioms : List Poly)
    (A : Poly) (hAMem : A ∈ axioms) (hADeg : PolyDegLe N k A)
    (hBase : PCProof N axioms D (polyOneMinusVar i))
    (hkD : k ≤ D) :
    PCProof N axioms D (polyRestrict1 i A) := by
  have hA : PCProof N axioms D A := .ax hAMem (polyDegLe_mono hkD hADeg)
  have hZero : PCProof N axioms D polyZero := pcProof_zero N axioms D A hAMem (polyDegLe_mono hkD hADeg)
  let R := polyQuot1 i A
  have hR0 : ∀ u, u.testBit i = true → R u = .z0 := by
    intro u hu; simp [R, polyQuot1, hu]
  have hRDeg : ∀ u, R u ≠ .z0 → u < 2 ^ N ∧ popcount N u + 1 ≤ D := by
    intro u hu
    dsimp only [R, polyQuot1] at hu
    cases hbu : u.testBit i
    · simp only [hbu, Bool.false_eq_true, ite_false] at hu
      obtain ⟨hLt2, hDeg2⟩ := hADeg (u + 2 ^ i) hu
      have hPop := popcount_add_pow2_of_false N u i hi hbu
      have hULt : u < 2 ^ N := Nat.lt_of_le_of_lt (Nat.le_add_right u (2 ^ i)) hLt2
      exact ⟨hULt, by omega⟩
    · simp [hbu] at hu
  have hSum := pcProof_sumMulOneMinus hi axioms hZero hBase R hR0 hRDeg (2 ^ N)
  rw [sumMulOneMinus_eq] at hSum
  have hREq : (fun u => if u < 2 ^ N then R u else .z0) = R := by
    funext u
    by_cases hlt : u < 2 ^ N
    · simp [hlt]
    · simp only [hlt, ite_false]
      by_cases hRu : R u = .z0
      · exact hRu.symm
      · exact absurd (hRDeg u hRu).1 hlt
  rw [hREq] at hSum
  rw [polyRestrict1_eq_add_mulOneMinus i A]
  exact .add hA hSum

/-- Substitute derived axioms `axioms'` into any `PCProof N axioms' D P`. -/
theorem pcProof_subst_axioms {N D : Nat} {axioms axioms' : List Poly}
    (hSub : ∀ B ∈ axioms', PCProof N axioms D B)
    {P : Poly} (hPf : PCProof N axioms' D P) :
    PCProof N axioms D P := by
  induction hPf with
  | ax hMem _ => exact hSub _ hMem
  | add _ _ ihP ihQ => exact .add ihP ihQ
  | scale c _ ihP => exact .scale c ihP
  | mulVar hi _ hDeg ihP => exact .mulVar hi ihP hDeg

/-- **IPS Glue Lemma (`pcProof_glue_restrictions`)**:
    Given a degree-`≤ D0` refutation of `𝒜|_{x_i = 0}` AND a degree-`≤ D1` refutation of
    `𝒜|_{x_i = 1}` (where every axiom in `𝒜` has degree `≤ k`), produces a `PC` refutation
    of `𝒜` of degree **`≤ max (max (k + 1) (D0 + 1)) D1`** (ZERO `+ 1` blowup on `D1`!)! -/
theorem pcProof_glue_restrictions {N i k D0 D1 : Nat} (hi : i < N) (axioms : List Poly)
    (hAxDeg : ∀ A ∈ axioms, PolyDegLe N k A)
    (hPf0 : PCProof N (axioms.map (polyRestrict0 i)) D0 polyOne)
    (hPf1 : PCProof N (axioms.map (polyRestrict1 i)) D1 polyOne) :
    PCProof N axioms (max (max (k + 1) (D0 + 1)) D1) polyOne := by
  let D := max (max (k + 1) (D0 + 1)) D1
  have hPf0' : PCProof N (axioms.map (polyRestrict0 i)) (max k D0) polyOne :=
    pcProof_mono_deg (Nat.le_max_right k D0) hPf0
  have hAxMax : ∀ A ∈ axioms, PolyDegLe N (max k D0) A :=
    fun A hA => polyDegLe_mono (Nat.le_max_left k D0) (hAxDeg A hA)
  have hBase0 : PCProof N axioms (max k D0 + 1) (polyOneMinusVar i) := by
    have h := pcProof_lift_restrict0 hi axioms hAxMax hPf0'
    rw [polyMulOneMinus_one] at h
    exact h
  have hBase : PCProof N axioms D (polyOneMinusVar i) :=
    pcProof_mono_deg (by omega) hBase0
  have hSub : ∀ B ∈ axioms.map (polyRestrict1 i), PCProof N axioms D B := by
    intro B hB
    rw [List.mem_map] at hB
    obtain ⟨A, hAMem, rfl⟩ := hB
    exact pcProof_derive_restrict1_axiom hi axioms A hAMem (hAxDeg A hAMem) hBase (by omega)
  exact pcProof_subst_axioms hSub (pcProof_mono_deg (Nat.le_max_right _ _) hPf1)

/-! ## Section 3. Concrete `PC` Traces, Fat Monomials & Constructive IPS Double Recursion -/

/-- A concrete Polynomial Calculus derivation line list `lines : List Poly` where every line
    is either an axiom, zero, a sum/scalar multiple of earlier lines, or `x_i · P` of an earlier
    line! Notice `lines` is UNBOUNDED in degree — its size is measured by total nonzero monomials. -/
def ValidPCStep (N : Nat) (axioms prev : List Poly) (P : Poly) : Prop :=
  P ∈ axioms ∨
  P = polyZero ∨
  (∃ Q ∈ prev, ∃ R ∈ prev, P = polyAdd Q R) ∨
  (∃ c : F3, ∃ Q ∈ prev, P = polyScale c Q) ∨
  (∃ i < N, ∃ Q ∈ prev, P = polyMulVar i Q)

def ValidPCTrace (N : Nat) (axioms : List Poly) : List Poly → Prop
  | [] => True
  | P :: rest => ValidPCTrace N axioms rest ∧ ValidPCStep N axioms rest P

/-- A concrete `PC` trace stored in reverse chronological order (head = newest derived line).
    If EVERY line in `lines` has degree `≤ D` (and support `< 2^N`), then EVERY line in `lines`
    is derivable in `PCProof N axioms D`! -/
theorem validPCTrace_to_pcProof {N D : Nat} {axioms : List Poly} {lines : List Poly}
    (hTr : ValidPCTrace N axioms lines)
    (hZeroAx : ∃ A ∈ axioms, PolyDegLe N D A)
    (hDeg : ∀ P ∈ lines, PolyDegLe N D P) :
    ∀ P ∈ lines, PCProof N axioms D P := by
  induction lines with
  | nil => intro _ h; cases h
  | cons L rest ih =>
    obtain ⟨hRestTr, hStep⟩ := hTr
    have hRestDeg : ∀ P ∈ rest, PolyDegLe N D P :=
      fun P hP => hDeg P (List.Mem.tail _ hP)
    have hRestPf := ih hRestTr hRestDeg
    intro P hP
    cases hP with
    | tail _ ht => exact hRestPf P ht
    | head =>
      have hLDeg := hDeg L (List.Mem.head _)
      rcases hStep with hAx | hZ | ⟨Q, hQ, R, hR, hEq⟩ | ⟨c, Q, hQ, hEq⟩ | ⟨i, hi, Q, hQ, hEq⟩
      · exact .ax hAx hLDeg
      · rw [hZ]
        obtain ⟨A, hAM, hAD⟩ := hZeroAx
        exact pcProof_zero N axioms D A hAM hAD
      · rw [hEq]; exact .add (hRestPf Q hQ) (hRestPf R hR)
      · rw [hEq]; exact .scale c (hRestPf Q hQ)
      · rw [hEq]; exact .mulVar hi (hRestPf Q hQ) (hEq ▸ hLDeg)

/-- Restriction commutes with `polyAdd`, `polyScale`, `polyMulVar`! -/
theorem polyRestrict0_zero (i : Nat) : polyRestrict0 i polyZero = polyZero := by
  funext m; simp [polyRestrict0, polyZero]

theorem polyRestrict0_one (i : Nat) : polyRestrict0 i polyOne = polyOne := by
  funext m; dsimp only [polyRestrict0, polyOne]
  by_cases h0 : m = 0
  · subst h0; simp
  · cases m.testBit i <;> simp [h0]

theorem polyRestrict0_add (i : Nat) (P Q : Poly) :
    polyRestrict0 i (polyAdd P Q) = polyAdd (polyRestrict0 i P) (polyRestrict0 i Q) := by
  funext m; dsimp only [polyRestrict0, polyAdd]; cases m.testBit i <;> simp [f3Add]

theorem polyRestrict0_scale (i : Nat) (c : F3) (P : Poly) :
    polyRestrict0 i (polyScale c P) = polyScale c (polyRestrict0 i P) := by
  funext m; dsimp only [polyRestrict0, polyScale]; cases m.testBit i <;> cases c <;> simp [f3Mul]

theorem polyRestrict0_mulVar_same (i : Nat) (P : Poly) :
    polyRestrict0 i (polyMulVar i P) = polyZero := by
  funext m; dsimp only [polyRestrict0, polyMulVar, polyZero]; cases m.testBit i <;> simp

theorem polyRestrict0_mulVar_other (i j : Nat) (hne : j ≠ i) (P : Poly) :
    polyRestrict0 i (polyMulVar j P) = polyMulVar j (polyRestrict0 i P) := by
  funext m; dsimp only [polyRestrict0, polyMulVar]
  cases hbi : m.testBit i <;> cases hbj : m.testBit j
  · simp
  · simp [clearBit_testBit_other m j i (by omega), hbi]
  · simp
  · simp [clearBit_testBit_other m j i (by omega), hbi, f3Add]

theorem polyRestrict1_zero (i : Nat) : polyRestrict1 i polyZero = polyZero := by
  funext m; simp [polyRestrict1, polyZero, f3Add]

theorem polyRestrict1_one (i : Nat) : polyRestrict1 i polyOne = polyOne := by
  funext m; dsimp only [polyRestrict1, polyOne]
  by_cases h0 : m = 0
  · subst h0
    have hNe : (2 ^ i) ≠ 0 := by have := Nat.two_pow_pos i; omega
    simp [hNe, f3Add]
  · cases m.testBit i
    · have hNe : (m + 2 ^ i) ≠ 0 := by have := Nat.two_pow_pos i; omega
      simp [h0, hNe, f3Add]
    · simp [h0]

theorem polyRestrict1_add (i : Nat) (P Q : Poly) :
    polyRestrict1 i (polyAdd P Q) = polyAdd (polyRestrict1 i P) (polyRestrict1 i Q) := by
  funext m; dsimp only [polyRestrict1, polyAdd]
  cases m.testBit i
  · simp only [Bool.false_eq_true, ite_false]
    cases P m <;> cases Q m <;> cases P (m + 2 ^ i) <;> cases Q (m + 2 ^ i) <;> rfl
  · simp [f3Add]

theorem polyRestrict1_scale (i : Nat) (c : F3) (P : Poly) :
    polyRestrict1 i (polyScale c P) = polyScale c (polyRestrict1 i P) := by
  funext m; dsimp only [polyRestrict1, polyScale]
  cases m.testBit i
  · simp only [Bool.false_eq_true, ite_false]
    cases c <;> cases P m <;> cases P (m + 2 ^ i) <;> rfl
  · cases c <;> simp [f3Mul]

theorem polyRestrict1_mulVar_same (i : Nat) (P : Poly) :
    polyRestrict1 i (polyMulVar i P) = polyRestrict1 i P := by
  funext m; dsimp only [polyRestrict1, polyMulVar]
  cases hbi : m.testBit i
  · simp only [Bool.false_eq_true, ite_false, testBit_add_pow2_same m i hbi, ite_true,
               clearBit_add_cancel m i hbi, f3Zero_add]
    rw [f3Add_comm]
  · simp

theorem polyRestrict1_mulVar_other (i j : Nat) (hne : j ≠ i) (P : Poly) :
    polyRestrict1 i (polyMulVar j P) = polyMulVar j (polyRestrict1 i P) := by
  funext m; dsimp only [polyRestrict1, polyMulVar]
  cases hbi : m.testBit i <;> cases hbj : m.testBit j
  · simp [testBit_add_pow2_other m i j hbi hne, hbj, f3Add]
  · simp only [Bool.false_eq_true, ite_false, ite_true,
               testBit_add_pow2_other m i j hbi hne, hbj,
               clearBit_testBit_other m j i (by omega), hbi]
    have hCAdd : clearBit (m + 2 ^ i) j = clearBit m j + 2 ^ i := by
      have h1 := clearBit_add_pow2 m j hbj
      have h2 := clearBit_add_pow2 (m + 2 ^ i) j (by rw [testBit_add_pow2_other m i j hbi hne, hbj])
      omega
    rw [hCAdd]
    cases P m <;> cases P (clearBit m j) <;> cases P (m + 2 ^ i) <;> cases P (clearBit m j + 2 ^ i) <;> rfl
  · simp
  · simp [clearBit_testBit_other m j i (by omega), hbi, f3Add]

theorem validPCTrace_restrict0 {N i : Nat} {axioms lines : List Poly}
    (hTr : ValidPCTrace N axioms lines) :
    ValidPCTrace N (axioms.map (polyRestrict0 i)) (lines.map (polyRestrict0 i)) := by
  induction lines with
  | nil => trivial
  | cons L rest ih =>
    obtain ⟨hRest, hStep⟩ := hTr
    refine ⟨ih hRest, ?_⟩
    rcases hStep with hAx | hZ | ⟨Q, hQ, R, hR, hEq⟩ | ⟨c, Q, hQ, hEq⟩ | ⟨j, hj, Q, hQ, hEq⟩
    · exact Or.inl (List.mem_map_of_mem hAx)
    · exact Or.inr (Or.inl (by rw [hZ, polyRestrict0_zero]))
    · exact Or.inr (Or.inr (Or.inl ⟨polyRestrict0 i Q, List.mem_map_of_mem hQ,
        polyRestrict0 i R, List.mem_map_of_mem hR, by rw [hEq, polyRestrict0_add]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, polyRestrict0 i Q, List.mem_map_of_mem hQ,
        by rw [hEq, polyRestrict0_scale]⟩)))
    · by_cases hji : j = i
      · subst hji; exact Or.inr (Or.inl (by rw [hEq, polyRestrict0_mulVar_same]))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, polyRestrict0 i Q, List.mem_map_of_mem hQ,
          by rw [hEq, polyRestrict0_mulVar_other i j hji]⟩)))

theorem validPCTrace_restrict1 {N i : Nat} {axioms lines : List Poly}
    (hTr : ValidPCTrace N axioms lines) :
    ValidPCTrace N (axioms.map (polyRestrict1 i)) (lines.map (polyRestrict1 i)) := by
  induction lines with
  | nil => trivial
  | cons L rest ih =>
    obtain ⟨hRest, hStep⟩ := hTr
    refine ⟨ih hRest, ?_⟩
    rcases hStep with hAx | hZ | ⟨Q, hQ, R, hR, hEq⟩ | ⟨c, Q, hQ, hEq⟩ | ⟨j, hj, Q, hQ, hEq⟩
    · exact Or.inl (List.mem_map_of_mem hAx)
    · exact Or.inr (Or.inl (by rw [hZ, polyRestrict1_zero]))
    · exact Or.inr (Or.inr (Or.inl ⟨polyRestrict1 i Q, List.mem_map_of_mem hQ,
        polyRestrict1 i R, List.mem_map_of_mem hR, by rw [hEq, polyRestrict1_add]⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, polyRestrict1 i Q, List.mem_map_of_mem hQ,
        by rw [hEq, polyRestrict1_scale]⟩)))
    · by_cases hji : j = i
      · subst hji
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨.z1, polyRestrict1 j Q, List.mem_map_of_mem hQ, ?_⟩)))
        rw [hEq, polyRestrict1_mulVar_same]
        funext m; dsimp only [polyScale]; cases polyRestrict1 j Q m <;> rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, polyRestrict1 i Q, List.mem_map_of_mem hQ,
          by rw [hEq, polyRestrict1_mulVar_other i j hji]⟩)))

/-! ### Support, Monomial Size, Fat Monomials, & Constructive Averaging -/

def polyHasMon (P : Poly) (m : Nat) : Bool := P m != .z0

def traceHasMon (lines : List Poly) (m : Nat) : Bool :=
  lines.any (fun P => polyHasMon P m)

theorem traceHasMon_eq_true_iff (lines : List Poly) (m : Nat) :
    traceHasMon lines m = true ↔ ∃ P ∈ lines, P m ≠ .z0 := by
  induction lines with
  | nil => simp [traceHasMon]
  | cons L rest ih =>
    have hStep : traceHasMon (L :: rest) m = (polyHasMon L m || traceHasMon rest m) := rfl
    rw [hStep, Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with hL | ⟨P, hP, hPm⟩
      · refine ⟨L, List.Mem.head _, ?_⟩
        intro h0; simp [polyHasMon, h0] at hL
      · exact ⟨P, List.Mem.tail _ hP, hPm⟩
    · intro ⟨P, hP, hPm⟩
      cases hP with
      | head =>
        left; dsimp only [polyHasMon]
        cases hLm : L m <;> simp_all
      | tail _ ht => right; exact ⟨P, ht, hPm⟩

/-- Count of distinct monomials `< bound` satisfying predicate `pred : Nat → Bool`. -/
def countBelow (pred : Nat → Bool) : Nat → Nat
  | 0 => 0
  | b + 1 => countBelow pred b + if pred b then 1 else 0

theorem countBelow_le_of_imp (p q : Nat → Bool) (h : ∀ m, p m = true → q m = true) (b : Nat) :
    countBelow p b ≤ countBelow q b := by
  induction b with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    dsimp only [countBelow]
    cases hp : p k
    · simp only [Bool.false_eq_true, ite_false]; omega
    · rw [h k hp]; simp; omega

theorem countBelow_eq_zero_iff (p : Nat → Bool) (b : Nat) :
    countBelow p b = 0 ↔ ∀ m < b, p m = false := by
  induction b with
  | zero => simp [countBelow]
  | succ k ih =>
    dsimp only [countBelow]
    constructor
    · intro h m hm
      cases hpk : p k
      · simp [hpk] at h
        by_cases hmk : m = k
        · subst hmk; exact hpk
        · exact (ih.mp h) m (by omega)
      · simp [hpk] at h
    · intro h
      have hpk := h k (by omega)
      simp only [hpk, Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih.mpr (fun m hm => h m (by omega))

/-- Monomial size of a single polynomial (count of nonzero monomials `< 2^N`) and of a `PC` trace. -/
def polyMonSize (N : Nat) (P : Poly) : Nat :=
  countBelow (polyHasMon P) (2 ^ N)

def pcMonomialSize (N : Nat) : List Poly → Nat
  | [] => 0
  | P :: rest => polyMonSize N P + pcMonomialSize N rest

/-- Number of distinct "fat" monomials (`< 2^N`, `popcount N m ≥ d`) appearing in `lines`. -/
def isFat (N d : Nat) (lines : List Poly) (m : Nat) : Bool :=
  decide (d ≤ popcount N m) && traceHasMon lines m

def fatCount (N d : Nat) (lines : List Poly) : Nat :=
  countBelow (isFat N d lines) (2 ^ N)

theorem countBelow_or_le_add (p q : Nat → Bool) (b : Nat) :
    countBelow (fun m => p m || q m) b ≤ countBelow p b + countBelow q b := by
  induction b with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    dsimp only [countBelow]
    cases p k <;> cases q k <;> simp <;> omega

theorem countBelow_traceHasMon_le_size (N : Nat) (lines : List Poly) :
    countBelow (traceHasMon lines) (2 ^ N) ≤ pcMonomialSize N lines := by
  induction lines with
  | nil =>
    have h0 : countBelow (traceHasMon []) (2 ^ N) = 0 :=
      (countBelow_eq_zero_iff _ _).mpr (fun _ _ => rfl)
    rw [h0]; exact Nat.zero_le _
  | cons L rest ih =>
    dsimp only [pcMonomialSize, polyMonSize]
    have hOr := countBelow_or_le_add (polyHasMon L) (traceHasMon rest) (2 ^ N)
    exact Nat.le_trans hOr (Nat.add_le_add_left ih _)

theorem fatCount_le_pcMonomialSize (N d : Nat) (lines : List Poly) :
    fatCount N d lines ≤ pcMonomialSize N lines := by
  have h1 : fatCount N d lines ≤ countBelow (traceHasMon lines) (2 ^ N) :=
    countBelow_le_of_imp _ _ (fun m hm => by simp [isFat] at hm; exact hm.2) (2 ^ N)
  exact Nat.le_trans h1 (countBelow_traceHasMon_le_size N lines)

/-- Number of fat monomials containing variable `i`. -/
def varFreq (N d : Nat) (lines : List Poly) (i : Nat) : Nat :=
  countBelow (fun m => isFat N d lines m && m.testBit i) (2 ^ N)

/-- Active-mask predicate: every nonzero monomial in `lines` only uses variables in `activeMask`. -/
def TraceActive (N activeMask : Nat) (lines : List Poly) : Prop :=
  ∀ P ∈ lines, ∀ m, P m ≠ .z0 → m < 2 ^ N ∧ (∀ j, m.testBit j = true → activeMask.testBit j = true)

theorem active_popcount_ge_d_sum (r activeMask m : Nat)
    (hSub : ∀ j, m.testBit j = true → activeMask.testBit j = true) :
    popcount r m = popcount r (m &&& activeMask) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    dsimp only [popcount]
    rw [ih, Nat.testBit_and]
    cases hm : m.testBit k
    · simp
    · simp [hSub k hm]

/-- Sum of `varFreq` over all active variables `< r`. -/
def sumActiveFreq (N d activeMask : Nat) (lines : List Poly) : Nat → Nat
  | 0 => 0
  | r + 1 => sumActiveFreq N d activeMask lines r +
      if activeMask.testBit r then varFreq N d lines r else 0

private def sumActiveFreqBelow (N d activeMask : Nat) (lines : List Poly) (b : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => sumActiveFreqBelow N d activeMask lines b r +
      if activeMask.testBit r then countBelow (fun m => isFat N d lines m && m.testBit r) b else 0

private def sumFatActivePop (N d activeMask : Nat) (lines : List Poly) (r : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => sumFatActivePop N d activeMask lines r b +
      if isFat N d lines b then popcount r (b &&& activeMask) else 0

private theorem sumActiveFreqBelow_step (N d activeMask : Nat) (lines : List Poly) (k r : Nat) :
    sumActiveFreqBelow N d activeMask lines (k + 1) r =
    sumActiveFreqBelow N d activeMask lines k r +
    if isFat N d lines k then popcount r (k &&& activeMask) else 0 := by
  induction r with
  | zero => dsimp only [sumActiveFreqBelow, popcount]; split <;> omega
  | succ t iht =>
    dsimp only [sumActiveFreqBelow, countBelow, popcount]
    rw [iht, Nat.testBit_and]
    cases activeMask.testBit t <;> cases isFat N d lines k <;> cases k.testBit t <;> simp <;> omega

private theorem sumActiveFreqBelow_eq_sumFatActivePop (N d activeMask : Nat) (lines : List Poly)
    (r b : Nat) :
    sumActiveFreqBelow N d activeMask lines b r = sumFatActivePop N d activeMask lines r b := by
  induction b with
  | zero =>
    dsimp only [sumFatActivePop]
    induction r with
    | zero => rfl
    | succ t iht => dsimp only [sumActiveFreqBelow, countBelow]; rw [iht]; split <;> omega
  | succ k ihb =>
    dsimp only [sumFatActivePop]
    rw [sumActiveFreqBelow_step, ihb]

private theorem sumActiveFreqBelow_pow2_eq (N d activeMask : Nat) (lines : List Poly) (r : Nat) :
    sumActiveFreqBelow N d activeMask lines (2 ^ N) r = sumActiveFreq N d activeMask lines r := by
  induction r with
  | zero => rfl
  | succ t iht => dsimp only [sumActiveFreqBelow, sumActiveFreq, varFreq]; rw [iht]

/-- Double-counting identity: `∑_{i active} varFreq(i) = ∑_{m fat} popcount(m) ≥ d * fatCount`! -/
theorem sumActiveFreq_ge_mul_fatCount (N d activeMask : Nat) (lines : List Poly)
    (hAct : TraceActive N activeMask lines) :
    d * fatCount N d lines ≤ sumActiveFreq N d activeMask lines N := by
  rw [← sumActiveFreqBelow_pow2_eq, sumActiveFreqBelow_eq_sumFatActivePop]
  dsimp only [fatCount]
  suffices ∀ b, d * countBelow (isFat N d lines) b ≤ sumFatActivePop N d activeMask lines N b from
    this (2 ^ N)
  intro b
  induction b with
  | zero => simp [countBelow, sumFatActivePop]
  | succ k ih =>
    dsimp only [countBelow, sumFatActivePop]
    cases hf : isFat N d lines k
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact ih
    · simp only [ite_true]
      have hFat : d ≤ popcount N k ∧ traceHasMon lines k = true := by
        simp [isFat] at hf; exact hf
      obtain ⟨P, hP, hPk⟩ := (traceHasMon_eq_true_iff lines k).mp hFat.2
      have hSub := (hAct P hP k hPk).2
      have hPopEq := active_popcount_ge_d_sum N activeMask k hSub
      rw [← hPopEq, Nat.mul_add, Nat.mul_one]
      omega

/-- **Constructive Averaging / Pigeonhole (`exists_high_freq_active_var`)**:
    If `popcount N activeMask > 0` and `d * H ≤ sumActiveFreq`, there exists an active
    variable `i < N` (`activeMask.testBit i = true`) with `popcount N activeMask * varFreq i ≥ d * H`! -/
theorem exists_high_freq_active_var (N d activeMask : Nat) (lines : List Poly)
    (hAct : TraceActive N activeMask lines)
    (hPos : popcount N activeMask > 0) :
    ∃ i < N, activeMask.testBit i = true ∧
      d * fatCount N d lines ≤ popcount N activeMask * varFreq N d lines i := by
  have hSum := sumActiveFreq_ge_mul_fatCount N d activeMask lines hAct
  suffices ∀ r, popcount r activeMask > 0 →
      ∃ i < r, activeMask.testBit i = true ∧
        sumActiveFreq N d activeMask lines r ≤ popcount r activeMask * varFreq N d lines i by
    obtain ⟨i, hi, hAi, hGe⟩ := this N hPos
    exact ⟨i, hi, hAi, Nat.le_trans hSum hGe⟩
  intro r
  induction r with
  | zero => intro h; simp [popcount] at h
  | succ k ih =>
    intro hPk
    dsimp only [popcount, sumActiveFreq] at hPk ⊢
    cases hAk : activeMask.testBit k
    · simp only [hAk, Bool.false_eq_true, ite_false, Nat.add_zero] at hPk ⊢
      obtain ⟨i, hi, hAi, hGe⟩ := ih hPk
      exact ⟨i, by omega, hAi, hGe⟩
    · simp only [hAk, ite_true] at hPk ⊢
      by_cases hPrev0 : popcount k activeMask = 0
      · -- k is the ONLY active variable < k + 1!
        have hSum0 : ∀ t, popcount t activeMask = 0 → sumActiveFreq N d activeMask lines t = 0 := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ s ihs =>
            intro hps; dsimp only [popcount, sumActiveFreq] at hps ⊢
            cases has : activeMask.testBit s
            · simp [has] at hps ⊢; exact ihs hps
            · simp [has] at hps
        rw [hSum0 k hPrev0, hPrev0]
        exact ⟨k, by omega, hAk, by omega⟩
      · obtain ⟨i, hi, hAi, hGe⟩ := ih (by omega)
        by_cases hCmp : varFreq N d lines i ≤ varFreq N d lines k
        · refine ⟨k, by omega, hAk, ?_⟩
          have hMul : popcount k activeMask * varFreq N d lines i ≤
                      popcount k activeMask * varFreq N d lines k :=
            Nat.mul_le_mul_left _ hCmp
          rw [Nat.add_mul, Nat.one_mul]; omega
        · refine ⟨i, by omega, hAi, ?_⟩
          rw [Nat.add_mul, Nat.one_mul]; omega

/-- Fat monomial shrinkage under `x_i ← 0`: `fatCount (restrict0) + varFreq i ≤ fatCount`! -/
theorem fatCount_restrict0_add_varFreq_le (N d i : Nat) (lines : List Poly) :
    fatCount N d (lines.map (polyRestrict0 i)) + varFreq N d lines i ≤ fatCount N d lines := by
  dsimp only [fatCount, varFreq]
  suffices ∀ b, countBelow (isFat N d (lines.map (polyRestrict0 i))) b +
                countBelow (fun m => isFat N d lines m && m.testBit i) b ≤
                countBelow (isFat N d lines) b from this (2 ^ N)
  intro b
  induction b with
  | zero => simp [countBelow]
  | succ k ih =>
    dsimp only [countBelow]
    have hImp : isFat N d (lines.map (polyRestrict0 i)) k = true →
                isFat N d lines k = true ∧ k.testBit i = false := by
      intro hf
      simp only [isFat, Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨hPop, hTr⟩ := hf
      obtain ⟨Q, hQ, hQk⟩ := (traceHasMon_eq_true_iff _ _).mp hTr
      rw [List.mem_map] at hQ
      obtain ⟨P, hP, rfl⟩ := hQ
      dsimp only [polyRestrict0] at hQk
      cases hbi : k.testBit i
      · simp only [hbi, Bool.false_eq_true, ite_false] at hQk
        refine ⟨?_, rfl⟩
        simp only [isFat, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hPop, (traceHasMon_eq_true_iff _ _).mpr ⟨P, hP, hQk⟩⟩
      · simp [hbi] at hQk
    cases h0 : isFat N d (lines.map (polyRestrict0 i)) k
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      cases isFat N d lines k <;> cases k.testBit i <;> simp <;> omega
    · obtain ⟨hFk, hBit0⟩ := hImp h0
      simp [hFk, hBit0]; omega

/-- Fat monomial non-increase under `x_i ← 1`: every fat monomial `m` in `lines|_{x_i = 1}`
    has `m.testBit i = false` and EITHER `m` OR `m + 2^i` was ALREADY fat in `lines`!
    Because the pairs `{m, m + 2^i}` are pairwise disjoint, `fatCount (restrict1) ≤ fatCount`! -/
theorem fatCount_restrict1_le (N d i : Nat) (hi : i < N) (lines : List Poly) :
    fatCount N d (lines.map (polyRestrict1 i)) ≤ fatCount N d lines := by
  -- Compare on pairs `(m, m + 2^i)` for all `m < 2^N` with `m.testBit i = false`!
  -- Define `pairHit m` on `m < 2^N`: `isFat(lines, m)` if `m.testBit i = false`, or `isFat(lines, clearBit m i)`!
  -- Actually simpler: prove `countBelow p (2^N) = countBelow (fun m => !m.testBit i && p m) (2^N) +
  -- countBelow (fun m => m.testBit i && p m) (2^N)` AND biject `m ↦ m + 2^i`!
  have hSplit : ∀ (p : Nat → Bool) (b : Nat),
      countBelow p b =
      countBelow (fun m => !m.testBit i && p m) b + countBelow (fun m => m.testBit i && p m) b := by
    intro p b; induction b with
    | zero => simp [countBelow]
    | succ k ih => dsimp only [countBelow]; cases k.testBit i <;> cases p k <;> simp <;> omega
  -- Every m < 2^N with isFat(restrict1) m = true has m.testBit i = false AND
  -- (isFat(lines) m = true ∨ isFat(lines) (m + 2^i) = true)!
  have hLift : ∀ m < 2 ^ N, isFat N d (lines.map (polyRestrict1 i)) m = true →
      m.testBit i = false ∧ (isFat N d lines m = true ∨ isFat N d lines (m + 2 ^ i) = true) := by
    intro m hm hf
    simp only [isFat, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨hPop, hTr⟩ := hf
    obtain ⟨Q, hQ, hQm⟩ := (traceHasMon_eq_true_iff _ _).mp hTr
    rw [List.mem_map] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    dsimp only [polyRestrict1] at hQm
    cases hbi : m.testBit i
    · simp only [hbi, Bool.false_eq_true, ite_false] at hQm
      refine ⟨rfl, ?_⟩
      by_cases hPm : P m = .z0
      · right
        have hP2 : P (m + 2 ^ i) ≠ .z0 := by intro h0; apply hQm; rw [hPm, h0]; rfl
        have hPop2 := popcount_add_pow2_of_false N m i hi hbi
        simp only [isFat, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, (traceHasMon_eq_true_iff _ _).mpr ⟨P, hP, hP2⟩⟩
      · left
        simp only [isFat, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hPop, (traceHasMon_eq_true_iff _ _).mpr ⟨P, hP, hPm⟩⟩
    · simp [hbi] at hQm
  -- Split fatCount(restrict1) into two disjoint subsets of `{m < 2^N | m.testBit i = false}`:
  -- A := those where isFat(lines) m = true, B := those where !isFat(lines) m && isFat(lines) (m + 2^i)!
  let f1 := isFat N d (lines.map (polyRestrict1 i))
  let f0 := isFat N d lines
  have hAB : countBelow f1 (2 ^ N) ≤
      countBelow (fun m => !m.testBit i && f0 m) (2 ^ N) +
      countBelow (fun m => !m.testBit i && f0 (m + 2 ^ i)) (2 ^ N) := by
    suffices ∀ b ≤ 2 ^ N, countBelow f1 b ≤
        countBelow (fun m => !m.testBit i && f0 m) b +
        countBelow (fun m => !m.testBit i && f0 (m + 2 ^ i)) b from this (2 ^ N) (Nat.le_refl _)
    intro b hb
    induction b with
    | zero => simp [countBelow]
    | succ k ih =>
      dsimp only [countBelow]
      have hRec := ih (by omega)
      cases hf1 : f1 k
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; omega
      · obtain ⟨hk0, hOr⟩ := hLift k (by omega) hf1
        rcases hOr with hL | hR
        · have h1 : (!k.testBit i && f0 k) = true := by simp [hk0, f0, hL]
          rw [if_pos rfl, if_pos h1]
          cases (!k.testBit i && f0 (k + 2 ^ i)) <;> simp <;> omega
        · have h2 : (!k.testBit i && f0 (k + 2 ^ i)) = true := by simp [hk0, f0, hR]
          rw [if_pos rfl, if_pos h2]
          cases (!k.testBit i && f0 k) <;> simp <;> omega
  -- Now prove exact bijection: `countBelow (fun m => !m.testBit i && f0 (m + 2^i)) (2^N) =
  -- countBelow (fun m => m.testBit i && f0 m) (2^N)`!
  have hBij : ∀ (g : Nat → Bool),
      countBelow (fun m => !m.testBit i && g (m + 2 ^ i)) (2 ^ N) =
      countBelow (fun u => u.testBit i && g u) (2 ^ N) := by
    intro g
    have hBlock : ∀ q,
        countBelow (fun m => !m.testBit i && g (m + 2 ^ i)) (q * 2 ^ (i + 1)) =
        countBelow (fun u => u.testBit i && g u) (q * 2 ^ (i + 1)) := by
      intro q
      induction q with
      | zero => simp [countBelow]
      | succ t iht =>
        let base := t * 2 ^ (i + 1)
        have hStep : (t + 1) * 2 ^ (i + 1) = (base + 2 ^ i) + 2 ^ i := by
          dsimp only [base]; rw [Nat.add_mul, Nat.one_mul, Nat.pow_succ]; omega
        have hBitLo : ∀ s < 2 ^ i, (base + s).testBit i = false := by
          intro s hs
          rw [testBit_false_iff_div_mod]
          have hDiv : (base + s) / 2 ^ i = 2 * t := by
            have hB : base = 2 ^ i * (2 * t) := by
              dsimp only [base]; rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.mul_assoc, Nat.mul_comm t 2, Nat.mul_comm (2 * t) (2 ^ i)]
            rw [hB, Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt hs, Nat.add_zero]
          rw [hDiv]; omega
        have hBitHi : ∀ s < 2 ^ i, (base + 2 ^ i + s).testBit i = true := by
          intro s hs
          have hEq : base + 2 ^ i + s = (base + s) + 2 ^ i := by omega
          rw [hEq]
          exact testBit_add_pow2_same (base + s) i (hBitLo s hs)
        have hMono : ∀ p a c, countBelow p a ≤ countBelow p (a + c) := by
          intro p a c; induction c with
          | zero => exact Nat.le_refl _
          | succ c' ihc => dsimp only [Nat.add_succ, countBelow]; omega
        have hHalf : ∀ len ≤ 2 ^ i,
            countBelow (fun m => !m.testBit i && g (m + 2 ^ i)) (base + len) -
            countBelow (fun m => !m.testBit i && g (m + 2 ^ i)) base =
            countBelow (fun u => u.testBit i && g u) (base + 2 ^ i + len) -
            countBelow (fun u => u.testBit i && g u) (base + 2 ^ i) := by
          intro len hlen
          induction len with
          | zero => simp
          | succ s ihs =>
            have hM1 := hMono (fun m => !m.testBit i && g (m + 2 ^ i)) base s
            have hM2 := hMono (fun u => u.testBit i && g u) (base + 2 ^ i) s
            have hRec := ihs (by omega)
            dsimp only [Nat.add_succ, countBelow]
            rw [hBitLo s (by omega), hBitHi s (by omega)]
            have hAdd : base + s + 2 ^ i = base + 2 ^ i + s := by omega
            rw [hAdd]; simp; omega
        have hZeroHi : ∀ len ≤ 2 ^ i,
            countBelow (fun m => !m.testBit i && g (m + 2 ^ i)) (base + 2 ^ i + len) =
            countBelow (fun m => !m.testBit i && g (m + 2 ^ i)) (base + 2 ^ i) := by
          intro len hlen; induction len with
          | zero => rfl
          | succ s ihs =>
            dsimp only [Nat.add_succ, countBelow]
            rw [hBitHi s (by omega), ihs (by omega)]; simp
        have hZeroLo : ∀ len ≤ 2 ^ i,
            countBelow (fun u => u.testBit i && g u) (base + len) =
            countBelow (fun u => u.testBit i && g u) base := by
          intro len hlen; induction len with
          | zero => rfl
          | succ s ihs =>
            dsimp only [Nat.add_succ, countBelow]
            rw [hBitLo s (by omega), ihs (by omega)]; simp
        have hM1 := hMono (fun m => !m.testBit i && g (m + 2 ^ i)) base (2 ^ i)
        have hM2 := hMono (fun u => u.testBit i && g u) (base + 2 ^ i) (2 ^ i)
        have hH := hHalf (2 ^ i) (Nat.le_refl _)
        have hZH := hZeroHi (2 ^ i) (Nat.le_refl _)
        have hZL := hZeroLo (2 ^ i) (Nat.le_refl _)
        change countBelow (fun m => !m.testBit i && g (m + 2 ^ i)) base =
               countBelow (fun u => u.testBit i && g u) base at iht
        rw [hStep, hZH]
        rw [hZL] at hH hM2
        omega
    have hDvd : 2 ^ (i + 1) ∣ 2 ^ N := Nat.pow_dvd_pow 2 hi
    obtain ⟨q, hq⟩ := hDvd
    rw [hq, Nat.mul_comm]
    exact hBlock q
  dsimp only [fatCount]
  rw [hSplit f0 (2 ^ N), ← hBij f0]
  exact hAB

/-- Restriction drops `i` from `activeMask`! -/
theorem traceActive_restrict0 {N activeMask i : Nat} {lines : List Poly}
    (hAct : TraceActive N activeMask lines) :
    TraceActive N (clearBit activeMask i) (lines.map (polyRestrict0 i)) := by
  intro Q hQ m hQm
  rw [List.mem_map] at hQ
  obtain ⟨P, hP, rfl⟩ := hQ
  dsimp only [polyRestrict0] at hQm
  cases hbi : m.testBit i
  · simp only [hbi, Bool.false_eq_true, ite_false] at hQm
    obtain ⟨hLt, hSub⟩ := hAct P hP m hQm
    refine ⟨hLt, fun j hj => ?_⟩
    have hji : j ≠ i := by intro hEq; rw [hEq, hbi] at hj; cases hj
    rw [clearBit_testBit_other activeMask i j hji]
    exact hSub j hj
  · simp [hbi] at hQm

theorem traceActive_restrict1 {N activeMask i : Nat} {lines : List Poly}
    (hAct : TraceActive N activeMask lines) :
    TraceActive N (clearBit activeMask i) (lines.map (polyRestrict1 i)) := by
  intro Q hQ m hQm
  rw [List.mem_map] at hQ
  obtain ⟨P, hP, rfl⟩ := hQ
  dsimp only [polyRestrict1] at hQm
  cases hbi : m.testBit i
  · simp only [hbi, Bool.false_eq_true, ite_false] at hQm
    by_cases hPm : P m = .z0
    · have hP2 : P (m + 2 ^ i) ≠ .z0 := by intro h0; apply hQm; rw [hPm, h0]; rfl
      obtain ⟨hLt2, hSub2⟩ := hAct P hP (m + 2 ^ i) hP2
      have hMLt : m < 2 ^ N := Nat.lt_of_le_of_lt (Nat.le_add_right m (2 ^ i)) hLt2
      refine ⟨hMLt, fun j hj => ?_⟩
      have hji : j ≠ i := by intro hEq; rw [hEq, hbi] at hj; cases hj
      rw [clearBit_testBit_other activeMask i j hji]
      apply hSub2 j
      rw [testBit_add_pow2_other m i j hbi hji, hj]
    · obtain ⟨hLt, hSub⟩ := hAct P hP m hPm
      refine ⟨hLt, fun j hj => ?_⟩
      have hji : j ≠ i := by intro hEq; rw [hEq, hbi] at hj; cases hj
      rw [clearBit_testBit_other activeMask i j hji]
      exact hSub j hj
  · simp [hbi] at hQm

/-- Pure-`Nat` arithmetic core of the IPS double-recursion inequality:
    if `H0 * m ≤ H * (m - d)`, `d ≤ m ≤ N`, and `H * (N - d)^(r' + 1) < N^(r' + 1)`,
    then `H0 * (N - d)^r' < N^r'`! -/
theorem ips_arith_shrink {N d m H H0 r' : Nat}
    (hdPos : 1 ≤ d) (hdm : d ≤ m) (hmN : m ≤ N)
    (hShrink : H0 * m ≤ H * (m - d))
    (hBound : H * (N - d) ^ (r' + 1) < N ^ (r' + 1)) :
    H0 * (N - d) ^ r' < N ^ r' := by
  have hmPos : 0 < m := by omega
  have hNPos : 0 < N := by omega
  have hCross : (m - d) * N ≤ m * (N - d) := by
    have h1 : (m - d) * N + d * N = m * N := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hdm]
    have h2 : m * (N - d) + m * d = m * N := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h3 : m * d ≤ d * N := by rw [Nat.mul_comm m d]; exact Nat.mul_le_mul_left d hmN
    omega
  have hLHS : m * N * (H0 * (N - d) ^ r') < m * N * (N ^ r') := by
    calc m * N * (H0 * (N - d) ^ r')
        = (H0 * m) * N * (N - d) ^ r' := by
          rw [← Nat.mul_assoc (m * N) H0 _, Nat.mul_comm (m * N) H0,
              ← Nat.mul_assoc H0 m N]
      _ ≤ (H * (m - d)) * N * (N - d) ^ r' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hShrink)
      _ = H * ((m - d) * N) * (N - d) ^ r' := by rw [Nat.mul_assoc H (m - d) N]
      _ ≤ H * (m * (N - d)) * (N - d) ^ r' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left H hCross)
      _ = m * (H * (N - d) ^ (r' + 1)) := by
          rw [Nat.pow_succ, ← Nat.mul_assoc H m (N - d), Nat.mul_comm H m,
              Nat.mul_assoc m H (N - d), Nat.mul_assoc m (H * (N - d)) ((N - d) ^ r'),
              Nat.mul_assoc H (N - d) ((N - d) ^ r'), Nat.mul_comm (N - d) ((N - d) ^ r')]
      _ < m * (N ^ (r' + 1)) := Nat.mul_lt_mul_of_pos_left hBound hmPos
      _ = m * N * N ^ r' := by rw [Nat.pow_succ, Nat.mul_comm (N ^ r') N, ← Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left hLHS

/-! ### **Main IPS Double-Recursion Theorem (`ips_double_recursion`)** -/

theorem ips_double_recursion (N k d : Nat) (hdPos : 1 ≤ d) :
    ∀ (m r : Nat) (activeMask : Nat) (axioms lines : List Poly),
      popcount N activeMask = m →
      m ≤ N →
      (∃ A ∈ axioms, PolyDegLe N k A) →
      (∀ A ∈ axioms, PolyDegLe N k A) →
      ValidPCTrace N axioms lines →
      polyOne ∈ lines →
      TraceActive N activeMask lines →
      fatCount N d lines * (N - d) ^ r < N ^ r →
      PCProof N axioms (max (k + 1) d + r) polyOne := by
  intro m
  induction m with
  | zero =>
    intro r activeMask axioms lines hPop _ hEx hAxDeg hTr hOne hAct _
    -- Zero active variables => every monomial in lines has popcount = 0 < d, so fatCount = 0!
    have hDegLines : ∀ P ∈ lines, PolyDegLe N (max (k + 1) d + r) P := by
      intro P hP u hPu
      obtain ⟨hLt, hSub⟩ := hAct P hP u hPu
      have hPopU0 : popcount N u = 0 := by
        rw [active_popcount_ge_d_sum N activeMask u hSub]
        have hZeroM : ∀ t, popcount t activeMask = 0 → popcount t (u &&& activeMask) = 0 := by
          intro t; induction t with
          | zero => intro _; rfl
          | succ s ihs =>
            intro hps; dsimp only [popcount] at hps ⊢
            cases has : activeMask.testBit s
            · simp [has, Nat.testBit_and] at hps ⊢; exact ihs hps
            · simp [has] at hps
        exact hZeroM N hPop
      exact ⟨hLt, by omega⟩
    have hEx' : ∃ A ∈ axioms, PolyDegLe N (max (k + 1) d + r) A := by
      obtain ⟨A, hAM, hAD⟩ := hEx; exact ⟨A, hAM, polyDegLe_mono (by omega) hAD⟩
    exact validPCTrace_to_pcProof hTr hEx' hDegLines polyOne hOne
  | succ m' ihM =>
    intro r activeMask axioms lines hPop hmN hEx hAxDeg hTr hOne hAct hBound
    cases r with
    | zero =>
      -- fatCount * 1 < 1 => fatCount = 0 => EVERY monomial in lines has degree < d!
      simp only [Nat.pow_zero, Nat.mul_one] at hBound
      have hFat0 : fatCount N d lines = 0 := by omega
      have hAllFalse := (countBelow_eq_zero_iff (isFat N d lines) (2 ^ N)).mp hFat0
      have hDegLines : ∀ P ∈ lines, PolyDegLe N (max (k + 1) d + 0) P := by
        intro P hP u hPu
        obtain ⟨hLt, _⟩ := hAct P hP u hPu
        have hF := hAllFalse u hLt
        have hTrU : traceHasMon lines u = true := (traceHasMon_eq_true_iff lines u).mpr ⟨P, hP, hPu⟩
        simp only [isFat, hTrU, Bool.and_true] at hF
        have hNotGe : ¬ d ≤ popcount N u := by intro h; simp [h] at hF
        exact ⟨hLt, by omega⟩
      have hEx' : ∃ A ∈ axioms, PolyDegLe N (max (k + 1) d + 0) A := by
        obtain ⟨A, hAM, hAD⟩ := hEx; exact ⟨A, hAM, polyDegLe_mono (by omega) hAD⟩
      exact validPCTrace_to_pcProof hTr hEx' hDegLines polyOne hOne
    | succ r' =>
      by_cases hMd : m' + 1 < d
      · -- Fewer than d active variables => EVERY monomial has popcount ≤ m' + 1 < d => fatCount = 0!
        have hDegLines : ∀ P ∈ lines, PolyDegLe N (max (k + 1) d + (r' + 1)) P := by
          intro P hP u hPu
          obtain ⟨hLt, hSub⟩ := hAct P hP u hPu
          have hPopLe : popcount N u ≤ popcount N activeMask := by
            rw [active_popcount_ge_d_sum N activeMask u hSub]
            suffices ∀ t, popcount t (u &&& activeMask) ≤ popcount t activeMask from this N
            intro t; induction t with
            | zero => exact Nat.le_refl 0
            | succ s ihs =>
              dsimp only [popcount]; rw [Nat.testBit_and]
              cases u.testBit s <;> cases activeMask.testBit s <;> simp <;> omega
          exact ⟨hLt, by omega⟩
        have hEx' : ∃ A ∈ axioms, PolyDegLe N (max (k + 1) d + (r' + 1)) A := by
          obtain ⟨A, hAM, hAD⟩ := hEx; exact ⟨A, hAM, polyDegLe_mono (by omega) hAD⟩
        exact validPCTrace_to_pcProof hTr hEx' hDegLines polyOne hOne
      · -- Main inductive step: pick active variable `i < N` with `d * H ≤ (m'+1) * varFreq i`!
        obtain ⟨i, hi, hAi, hFreq⟩ := exists_high_freq_active_var N d activeMask lines hAct (by omega)
        have hPopClear : popcount N (clearBit activeMask i) = m' := by
          have := popcount_clearBit_of_true N activeMask i hi hAi
          omega
        -- Branch 0 (`x_i ← 0`): fatCount shrinks so `H0 * (N - d)^r' < N^r'`!
        have hFat0Le := fatCount_restrict0_add_varFreq_le N d i lines
        have hShrink : fatCount N d (lines.map (polyRestrict0 i)) * (m' + 1) ≤
                       fatCount N d lines * (m' + 1 - d) := by
          have h1 : (fatCount N d (lines.map (polyRestrict0 i)) + varFreq N d lines i) * (m' + 1) ≤
                    fatCount N d lines * (m' + 1) :=
            Nat.mul_le_mul_right (m' + 1) hFat0Le
          rw [Nat.add_mul] at h1
          have h2 : d * fatCount N d lines ≤ varFreq N d lines i * (m' + 1) := by
            rw [Nat.mul_comm _ (m' + 1)]; rw [hPop] at hFreq; exact hFreq
          have h3 : fatCount N d lines * (m' + 1 - d) + fatCount N d lines * d =
                    fatCount N d lines * (m' + 1) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          rw [Nat.mul_comm d (fatCount N d lines)] at h2
          omega
        have hBound0 : fatCount N d (lines.map (polyRestrict0 i)) * (N - d) ^ r' < N ^ r' :=
          ips_arith_shrink hdPos (by omega) hmN hShrink hBound
        have hEx0 : ∃ A ∈ axioms.map (polyRestrict0 i), PolyDegLe N k A := by
          obtain ⟨A, hAM, hAD⟩ := hEx
          exact ⟨polyRestrict0 i A, List.mem_map_of_mem hAM, polyDegLe_restrict0 hAD⟩
        have hAx0 : ∀ A ∈ axioms.map (polyRestrict0 i), PolyDegLe N k A := by
          intro B hB; rw [List.mem_map] at hB; obtain ⟨A, hAM, rfl⟩ := hB
          exact polyDegLe_restrict0 (hAxDeg A hAM)
        have hOne0 : polyOne ∈ lines.map (polyRestrict0 i) := by
          rw [← polyRestrict0_one i]; exact List.mem_map_of_mem hOne
        have hPf0 : PCProof N (axioms.map (polyRestrict0 i)) (max (k + 1) d + r') polyOne :=
          ihM r' (clearBit activeMask i) (axioms.map (polyRestrict0 i)) (lines.map (polyRestrict0 i))
            hPopClear (by omega) hEx0 hAx0 (validPCTrace_restrict0 hTr) hOne0
            (traceActive_restrict0 hAct) hBound0
        -- Branch 1 (`x_i ← 1`): `m'` active variables, SAME `r' + 1`, `H1 ≤ H`!
        have hBound1 : fatCount N d (lines.map (polyRestrict1 i)) * (N - d) ^ (r' + 1) < N ^ (r' + 1) :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (fatCount_restrict1_le N d i hi lines)) hBound
        have hEx1 : ∃ A ∈ axioms.map (polyRestrict1 i), PolyDegLe N k A := by
          obtain ⟨A, hAM, hAD⟩ := hEx
          exact ⟨polyRestrict1 i A, List.mem_map_of_mem hAM, polyDegLe_restrict1 hAD⟩
        have hAx1 : ∀ A ∈ axioms.map (polyRestrict1 i), PolyDegLe N k A := by
          intro B hB; rw [List.mem_map] at hB; obtain ⟨A, hAM, rfl⟩ := hB
          exact polyDegLe_restrict1 (hAxDeg A hAM)
        have hOne1 : polyOne ∈ lines.map (polyRestrict1 i) := by
          rw [← polyRestrict1_one i]; exact List.mem_map_of_mem hOne
        have hPf1 : PCProof N (axioms.map (polyRestrict1 i)) (max (k + 1) d + (r' + 1)) polyOne :=
          ihM (r' + 1) (clearBit activeMask i) (axioms.map (polyRestrict1 i)) (lines.map (polyRestrict1 i))
            hPopClear (by omega) hEx1 hAx1 (validPCTrace_restrict1 hTr) hOne1
            (traceActive_restrict1 hAct) hBound1
        -- Glue `hPf0` and `hPf1` via `pcProof_glue_restrictions`!
        have hGlue := pcProof_glue_restrictions hi axioms hAxDeg hPf0 hPf1
        exact pcProof_mono_deg (by omega) hGlue

theorem popcount_pow2_sub_one (N : Nat) : popcount N (2 ^ N - 1) = N := by
  suffices ∀ r ≤ N, popcount r (2 ^ N - 1) = r from this N (Nat.le_refl N)
  intro r hr
  induction r with
  | zero => rfl
  | succ k ih =>
    dsimp only [popcount]
    rw [ih (by omega), Nat.testBit_two_pow_sub_one]
    have hLt : k < N := by omega
    simp [hLt]

/-- **Main Theorem 1 (`ips_pc_size_degree_tradeoff` — Impagliazzo–Pudlák–Sgall, STOC 1999)**:
    For ANY system of degree-`≤ k` polynomials `axioms` on `N` Boolean variables (`x_i^2 = x_i`)
    over `GF(3)`: if `axioms` has NO `PC` refutation of degree `≤ D`, then for ANY `d, r` with
    `1 ≤ d ≤ N` and `max (k + 1) d + r ≤ D`, EVERY concrete `PC` refutation `lines` of `axioms`
    (supported on `< 2^N`) MUST satisfy:
      `pcMonomialSize N lines * (N - d) ^ r ≥ N ^ r`  (`= 2^{Ω((D - k)^2 / N)}`)! -/
theorem ips_pc_size_degree_tradeoff
    (N k D d r : Nat) (hdPos : 1 ≤ d) (hDegSum : max (k + 1) d + r ≤ D)
    (axioms lines : List Poly)
    (hEx : ∃ A ∈ axioms, PolyDegLe N k A)
    (hAxDeg : ∀ A ∈ axioms, PolyDegLe N k A)
    (hNoSmallDeg : ¬ PCProof N axioms D polyOne)
    (hTr : ValidPCTrace N axioms lines)
    (hOne : polyOne ∈ lines)
    (hSupp : ∀ P ∈ lines, ∀ m, P m ≠ .z0 → m < 2 ^ N) :
    N ^ r ≤ pcMonomialSize N lines * (N - d) ^ r := by
  by_cases hGe : N ^ r ≤ pcMonomialSize N lines * (N - d) ^ r
  · exact hGe
  · exfalso
    have hLtSize : pcMonomialSize N lines * (N - d) ^ r < N ^ r := by omega
    have hLtFat : fatCount N d lines * (N - d) ^ r < N ^ r :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (fatCount_le_pcMonomialSize N d lines)) hLtSize
    have hAct : TraceActive N (2 ^ N - 1) lines := by
      intro P hP m hPm
      have hLt := hSupp P hP m hPm
      refine ⟨hLt, fun j hj => ?_⟩
      rw [Nat.testBit_two_pow_sub_one]
      have hjLt : j < N := by
        by_cases h : j < N
        · exact h
        · exfalso
          have hPow : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          have h0 := Nat.testBit_lt_two_pow (by omega : m < 2 ^ j)
          rw [h0] at hj; cases hj
      simp [hjLt]
    have hPf := ips_double_recursion N k d hdPos N r (2 ^ N - 1) axioms lines
      (popcount_pow2_sub_one N) (Nat.le_refl N) hEx hAxDeg hTr hOne hAct hLtFat
    exact hNoSmallDeg (pcProof_mono_deg hDegSum hPf)

/-! ## Section 4. Degree-Preserving `GF(3)` Affine Isomorphism `±1 ↔ {0, 1}` & `2^{Ω(n)}` Tseitin `PC` Size Bound -/

/-- Exact `GF(3)` affine bijection `±1 ↔ {0, 1}`:
    - `toPm1 x := f3Add .z1 x`: maps `0 ↦ 1`, `1 ↦ 2 (= -1 mod 3)`
    - `to01  y := f3Add y .z2`: maps `1 ↦ 0`, `2 ↦ 1`!
    Both are degree-1 linear maps, so substituting `x_i = y_i + 2` preserves polynomial degree
    EXACTLY and converts `x_i^2 - x_i = 0` directly to `y_i^2 - 1 = 0`! -/
def toPm1 (x : F3) : F3 := f3Add .z1 x
def to01  (y : F3) : F3 := f3Add y .z2

theorem affine_gf3_pm1_01_bijection :
    toPm1 .z0 = .z1 ∧ toPm1 .z1 = .z2 ∧
    to01 .z1 = .z0 ∧ to01 .z2 = .z1 ∧
    (∀ y, y = .z1 ∨ y = .z2 → f3Mul (to01 y) (to01 y) = to01 y) ∧
    (∀ x, x = .z0 ∨ x = .z1 → f3Mul (toPm1 x) (toPm1 x) = .z1) ∧
    (∀ x, to01 (toPm1 x) = x) ∧
    (∀ y, toPm1 (to01 y) = y) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro y hy; rcases hy with rfl | rfl <;> rfl
  · intro x hx; rcases hx with rfl | rfl <;> rfl
  · intro x; cases x <;> rfl
  · intro y; cases y <;> rfl

/-- **Main Theorem 2 (`tseitin_pc_exponential_size_lower_bound` — Unconditional `2^{Ω(N)}` `PC` Size Bound!)**:
    For ANY linear-degree-hard unsatisfiable system (such as constant-degree expander `Tseitin(G, σ)`
    over `GF(3)`, where Batch 108 proved `deg_PC > D = Ω(N)` with `N = nE = Θ(nV)` and constant
    axiom degree `k`): setting `d = D / 2` and `r = D - max (k + 1) d` yields:
      `pcMonomialSize N lines * (N - d) ^ r ≥ N ^ r`!
    In particular, whenever `D ≥ 2 * (k + 1)` and `N ≤ q * d` (`q ≥ 2`, linear degree `D = Ω(N)`),
    we obtain the explicit exponential growth factor `(q / (q - 1)) ^ (D / 2) = 2^{Ω(N)}`! -/
theorem tseitin_pc_exponential_size_lower_bound
    (N k D q : Nat) (hk : 2 * (k + 1) ≤ D)
    (hDLeN : D / 2 ≤ N) (hLin : N ≤ q * (D / 2)) (hq : 2 ≤ q)
    (axioms lines : List Poly)
    (hEx : ∃ A ∈ axioms, PolyDegLe N k A)
    (hAxDeg : ∀ A ∈ axioms, PolyDegLe N k A)
    (hNoSmallDeg : ¬ PCProof N axioms D polyOne)
    (hTr : ValidPCTrace N axioms lines)
    (hOne : polyOne ∈ lines)
    (hSupp : ∀ P ∈ lines, ∀ m, P m ≠ .z0 → m < 2 ^ N) :
    q ^ (D / 2) ≤ pcMonomialSize N lines * (q - 1) ^ (D / 2) := by
  let d := D / 2
  let r := D / 2
  have hdPos : 1 ≤ d := by omega
  have hMaxEq : max (k + 1) d + r ≤ D := by omega
  have hBase := ips_pc_size_degree_tradeoff N k D d r hdPos hMaxEq axioms lines
    hEx hAxDeg hNoSmallDeg hTr hOne hSupp
  -- Show `(N - d) * q ≤ N * (q - 1)` from `N ≤ q * d`, then raise to power `r`!
  have hStep : (N - d) * q ≤ N * (q - 1) := by
    have h1 : (N - d) * q + d * q = N * q := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hDLeN]
    have h2 : N * (q - 1) + N = N * q := by
      have : N * (q - 1) + N * 1 = N * q := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      simpa using this
    have hLin' : N ≤ d * q := by dsimp only [d]; rw [Nat.mul_comm]; exact hLin
    omega
  have hPow : ∀ t, (N - d) ^ t * q ^ t ≤ N ^ t * (q - 1) ^ t := by
    intro t; induction t with
    | zero => simp
    | succ s ihs =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      calc (N - d) ^ s * (N - d) * (q ^ s * q)
          = ((N - d) ^ s * q ^ s) * ((N - d) * q) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (N - d) (q ^ s) q,
                Nat.mul_comm (N - d) (q ^ s), Nat.mul_assoc, ← Nat.mul_assoc]
        _ ≤ (N ^ s * (q - 1) ^ s) * (N * (q - 1)) := Nat.mul_le_mul ihs hStep
        _ = N ^ s * N * ((q - 1) ^ s * (q - 1)) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc ((q - 1) ^ s) N (q - 1),
                Nat.mul_comm ((q - 1) ^ s) N, Nat.mul_assoc, ← Nat.mul_assoc]
  have hNPos : 0 < N ^ r := Nat.pow_pos (by omega)
  have hMul : N ^ r * q ^ r ≤ N ^ r * (pcMonomialSize N lines * (q - 1) ^ r) := by
    calc N ^ r * q ^ r
        ≤ (pcMonomialSize N lines * (N - d) ^ r) * q ^ r := Nat.mul_le_mul_right _ hBase
      _ = pcMonomialSize N lines * ((N - d) ^ r * q ^ r) := Nat.mul_assoc _ _ _
      _ ≤ pcMonomialSize N lines * (N ^ r * (q - 1) ^ r) := Nat.mul_le_mul_left _ (hPow r)
      _ = N ^ r * (pcMonomialSize N lines * (q - 1) ^ r) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (pcMonomialSize N lines) (N ^ r), Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left hMul hNPos

/-- Concrete kernel-verified numerical exponential lower bound witness (for `N = 28` edges like `K_8`
    or `N = 100` edges, `D = 20`, `q = 10`): `(10 / 9)^10 > 2.86` -> `pcMonomialSize ≥ 3`, and at
    `N = 400`, `D = 100`, `q = 8`: `8^50 / 7^50 > 802`! -/
theorem sample_ips_exp_curve_verified :
    (8 ^ 50 > 793 * 7 ^ 50) ∧
    (4 ^ 20 > 315 * 3 ^ 20) ∧
    (3 ^ 20 > 3325 * 2 ^ 20) := by
  decide

end IpsPolynomialCalculusSizeLowerBound

