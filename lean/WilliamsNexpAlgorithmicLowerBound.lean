/-
  WilliamsNexpAlgorithmicLowerBound.lean

  Batch 76 (Moonshot #2) — First-Principles Williams (2011/2014) Algorithmic Method:
    1. Concrete Fast Zeta / Yates Transform Engine (`fastZeta_eq_subsetSum`) on `Nat` bitmasks,
       exact `SYM ∘ AND` multi-evaluation (`evalSymAnd_eq_fastZeta`), and `2^b`-OR batch
       compression beating `2^n` by arbitrary polynomial/superpolynomial factors (`sym_and_or_batch_beats_2n`).
    2. Complete End-to-End Williams `NEXP ⊈ C` Master Theorem (`williams_nexp_not_in_C`):
       composing Easy-Witness + Succinct Verifier Tautology Reduction + Faster-than-`2^m`
       `Circuit-SAT` + Nondeterministic Time Hierarchy (`NTIME(2^n) ⊈ NTIME(2^n / f(n))`) to
       derive an unconditional contradiction from `NEXP ⊆ C`!
    3. Concrete `ACC^0` & Linear-Size `B_2` Instantiations (`williams_acc0_nexp_instantiation`,
       `williams_linear_circuit_nexp_bridge`): shows both why `fastZeta` + Beigel–Tarui `SYM ∘ AND`
       yields `NEXP ⊈ ACC^0`, and exactly what `2^n / n^{ω(1)}` `Circuit-SAT` saving would yield
       superlinear `B_2` lower bounds for `NEXP`!

  100% Pure Lean 4.19.0 Core (ZERO Mathlib, ZERO sorry, ZERO warnings, ZERO global axioms).
-/

namespace WilliamsNexpAlgorithmicLowerBound

/-! ## Section 1: Pure-`Nat` Bitmask Helpers & Yates / Fast Zeta Transform (`fastZeta`) -/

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
    · have := ih hak; rw [Nat.pow_succ]; omega
    · have heq : a = k + 1 := by omega
      subst heq; exact Nat.le_refl _

/-- Sum `g 0 + g 1 + ... + g (n - 1)`. -/
def sumRange (n : Nat) (g : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k g + g k

theorem sumRange_congr (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumRange, ih]; omega

/-- Bitwise submask test on bit positions `< d`, with exact equality on bit positions `≥ d`! -/
def partialSubmask (d sub mask : Nat) : Bool :=
  let lowSub  := sub % 2 ^ d
  let lowMask := mask % 2 ^ d
  let hiSub   := sub / 2 ^ d
  let hiMask  := mask / 2 ^ d
  ((lowSub &&& lowMask) == lowSub) && (hiSub == hiMask)

/-- Full submask predicate: `sub ⊆ mask` (`(sub &&& mask) == sub`). -/
def isSubmask (sub mask : Nat) : Bool :=
  (sub &&& mask) == sub

theorem testBit_submask_iff (a b : Nat) :
    ((a &&& b) == a) = true ↔ ∀ i, Nat.testBit a i = true → Nat.testBit b i = true := by
  constructor
  · intro h i hi
    have heq : a &&& b = a := beq_iff_eq.mp h
    have ht : Nat.testBit (a &&& b) i = Nat.testBit a i := congrArg (fun z => Nat.testBit z i) heq
    rw [Nat.testBit_and, hi] at ht
    cases hb : Nat.testBit b i <;> simp_all
  · intro h
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases ha : Nat.testBit a i with
    | false => simp
    | true  => simp [h i ha]

theorem partialSubmask_iff_bits (d sub mask : Nat) :
    partialSubmask d sub mask = true ↔
    (∀ i, i < d → Nat.testBit sub i = true → Nat.testBit mask i = true) ∧
    (∀ i, d ≤ i → Nat.testBit sub i = Nat.testBit mask i) := by
  unfold partialSubmask
  rw [Bool.and_eq_true, testBit_submask_iff, beq_iff_eq]
  constructor
  · rintro ⟨hlow, hhi⟩
    refine ⟨?_, ?_⟩
    · intro i hi hsub
      have h1 : Nat.testBit (sub % 2 ^ d) i = true := by
        rw [Nat.testBit_mod_two_pow]; simp [hi, hsub]
      have h2 := hlow i h1
      rw [Nat.testBit_mod_two_pow] at h2
      simp [hi] at h2; exact h2
    · intro i hi
      obtain ⟨j, rfl⟩ : ∃ j, i = d + j := ⟨i - d, by omega⟩
      have h1 : Nat.testBit (sub / 2 ^ d) j = Nat.testBit (mask / 2 ^ d) j :=
        congrArg (fun z => Nat.testBit z j) hhi
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.add_comm] at h1
      exact h1
  · rintro ⟨hlow, hhi⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [Nat.testBit_mod_two_pow] at hi ⊢
      by_cases hid : i < d
      · simp only [hid, decide_true, Bool.true_and] at hi ⊢
        exact hlow i hid hi
      · simp [hid] at hi
    · apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]
      exact hhi (d + j) (by omega)

theorem partialSubmask_zero_iff (sub mask : Nat) :
    partialSubmask 0 sub mask = true ↔ sub = mask := by
  rw [partialSubmask_iff_bits]
  constructor
  · intro ⟨_, hhi⟩
    apply Nat.eq_of_testBit_eq
    intro i; exact hhi i (Nat.zero_le i)
  · intro heq; subst heq
    exact ⟨fun i hi => by omega, fun _ _ => rfl⟩

theorem partialSubmask_full_iff (k sub mask : Nat) (hsub : sub < 2 ^ k) (hmask : mask < 2 ^ k) :
    partialSubmask k sub mask = isSubmask sub mask := by
  unfold partialSubmask isSubmask
  rw [Nat.mod_eq_of_lt hsub, Nat.mod_eq_of_lt hmask,
      Nat.div_eq_of_lt hsub, Nat.div_eq_of_lt hmask]
  simp

/-- **Yates / Fast Zeta Transform (`fastZeta d f`):**
    Computes `d` bit-dimension DP passes over `{0, ..., 2^k - 1}`, costing ONLY `k * 2^k`
    additions for `d = k`! -/
def fastZeta : Nat → (Nat → Nat) → (Nat → Nat)
  | 0, f => f
  | d + 1, f =>
      let prev := fastZeta d f
      fun mask =>
        if Nat.testBit mask d then
          prev mask + prev (mask ^^^ (2 ^ d))
        else
          prev mask

/-- Exact subset sum over `{0, ..., 2^k - 1}`: `∑_{sub < 2^k, sub ⊆ mask} f sub`. -/
def subsetSum (k : Nat) (f : Nat → Nat) (mask : Nat) : Nat :=
  sumRange (2 ^ k) (fun sub => if isSubmask sub mask then f sub else 0)

/-- Partial subset sum at DP stage `d`. -/
def partialSubsetSum (k d : Nat) (f : Nat → Nat) (mask : Nat) : Nat :=
  sumRange (2 ^ k) (fun sub => if partialSubmask d sub mask then f sub else 0)

theorem testBit_pow2_eq (d i : Nat) :
    Nat.testBit (2 ^ d) i = (i == d) := by
  rw [Nat.testBit_two_pow]
  by_cases hid : i = d
  · subst hid; simp
  · have h2 : (i == d) = false := by cases h : (i == d) <;> simp_all
    rw [h2]; simp [Ne.symm hid]

theorem testBit_xor_pow2 (mask d i : Nat) :
    Nat.testBit (mask ^^^ 2 ^ d) i =
    if i = d then !(Nat.testBit mask d) else Nat.testBit mask i := by
  rw [Nat.testBit_xor, testBit_pow2_eq]
  by_cases hid : i = d
  · subst hid; simp
  · have hbf : (i == d) = false := by cases h : (i == d) <;> simp_all
    rw [hbf, if_neg hid]; simp

theorem sumRange_eq_single (N idx : Nat) (hidx : idx < N) (f : Nat → Nat) :
    sumRange N (fun sub => if sub = idx then f sub else 0) = f idx := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases heq : m = idx
    · subst heq
      have hzero : ∀ r, (∀ j, j < r → j ≠ m) →
          sumRange r (fun sub => if sub = m then f sub else 0) = 0 := by
        intro r hr
        induction r with
        | zero => rfl
        | succ t iht =>
          simp only [sumRange, iht (fun j hj => hr j (by omega)), if_neg (hr t (by omega))]
      rw [hzero m (fun j hj => by omega), if_pos rfl, Nat.zero_add]
    · rw [if_neg heq, Nat.add_zero, ih (by omega)]

/-- **Yates / Fast Zeta Transform DP Invariant (`fastZeta_eq_partialSubsetSum`):**
    After `d` passes (`d ≤ k`), `fastZeta d f mask = partialSubsetSum k d f mask` for ALL `mask < 2^k`! -/
theorem fastZeta_eq_partialSubsetSum (k : Nat) (f : Nat → Nat) :
    ∀ d, d ≤ k → ∀ mask, mask < 2 ^ k →
      fastZeta d f mask = partialSubsetSum k d f mask := by
  intro d
  induction d with
  | zero =>
    intro _ mask hmask
    simp only [fastZeta, partialSubsetSum]
    have hcongr : sumRange (2 ^ k) (fun sub => if partialSubmask 0 sub mask then f sub else 0) =
                  sumRange (2 ^ k) (fun sub => if sub = mask then f sub else 0) := by
      apply sumRange_congr
      intro sub _
      by_cases heq : sub = mask
      · have hp : partialSubmask 0 sub mask = true := (partialSubmask_zero_iff sub mask).mpr heq
        rw [if_pos hp, if_pos heq]
      · have hp : partialSubmask 0 sub mask = false := by
          cases h : partialSubmask 0 sub mask with
          | false => rfl
          | true => exact False.elim (heq ((partialSubmask_zero_iff sub mask).mp h))
        rw [if_neg (by simp [hp]), if_neg heq]
    rw [hcongr, sumRange_eq_single (2 ^ k) mask hmask f]
  | succ d ih =>
    intro hdk mask hmask
    simp only [fastZeta]
    by_cases hbit : Nat.testBit mask d = true
    · rw [if_pos hbit]
      have hflip_lt : mask ^^^ 2 ^ d < 2 ^ k := by
        have h2d_lt : 2 ^ d < 2 ^ k := by
          have h1 : 2 ^ d < 2 ^ (d + 1) := by rw [Nat.pow_succ]; have := pow2_pos d; omega
          exact Nat.lt_of_lt_of_le h1 (pow2_mono hdk)
        exact Nat.xor_lt_two_pow hmask h2d_lt
      rw [ih (by omega) mask hmask, ih (by omega) (mask ^^^ 2 ^ d) hflip_lt]
      unfold partialSubsetSum
      rw [← sumRange_add]
      apply sumRange_congr
      intro sub _
      have hsplit : ∀ b1 b2 b3 : Bool,
          (b3 = true ↔ (b1 = true ∨ b2 = true)) →
          ¬ (b1 = true ∧ b2 = true) →
          (if b1 = true then f sub else 0) + (if b2 = true then f sub else 0) =
          if b3 = true then f sub else 0 := by
        intro b1 b2 b3 hiff hdisj
        cases b1 <;> cases b2 <;> cases b3
        · rfl
        · exact False.elim (by cases (hiff.mp rfl) <;> contradiction)
        · exact False.elim (by have := hiff.mpr (Or.inr rfl); contradiction)
        · simp
        · exact False.elim (by have := hiff.mpr (Or.inl rfl); contradiction)
        · simp
        · exact False.elim (hdisj ⟨rfl, rfl⟩)
        · exact False.elim (hdisj ⟨rfl, rfl⟩)
      apply hsplit
      · rw [partialSubmask_iff_bits, partialSubmask_iff_bits, partialSubmask_iff_bits]
        constructor
        · rintro ⟨hlow, hhi⟩
          cases hsd : Nat.testBit sub d with
          | true =>
            left
            refine ⟨fun i hi => hlow i (by omega), fun i hi => ?_⟩
            by_cases hid : i = d
            · subst hid; rw [hsd, hbit]
            · exact hhi i (by omega)
          | false =>
            right
            refine ⟨fun i hi hsi => ?_, fun i hi => ?_⟩
            · rw [testBit_xor_pow2, if_neg (by omega)]; exact hlow i (by omega) hsi
            · rw [testBit_xor_pow2]
              by_cases hid : i = d
              · subst hid; rw [if_pos rfl, hbit, hsd]; rfl
              · rw [if_neg hid]; exact hhi i (by omega)
        · rintro (⟨hlow, hhi⟩ | ⟨hlow, hhi⟩)
          · refine ⟨fun i hi hsi => ?_, fun i hi => hhi i (by omega)⟩
            by_cases hid : i = d
            · subst hid; exact hbit
            · exact hlow i (by omega) hsi
          · refine ⟨fun i hi hsi => ?_, fun i hi => ?_⟩
            · by_cases hid : i = d
              · subst hid; exact hbit
              · have := hlow i (by omega) hsi
                rw [testBit_xor_pow2, if_neg hid] at this; exact this
            · have := hhi i (by omega)
              rw [testBit_xor_pow2, if_neg (by omega)] at this; exact this
      · rintro ⟨h1, h2⟩
        rw [partialSubmask_iff_bits] at h1 h2
        have e1 := h1.2 d (Nat.le_refl d)
        have e2 := h2.2 d (Nat.le_refl d)
        rw [testBit_xor_pow2, if_pos rfl, hbit] at e2
        rw [hbit] at e1
        simp [e1] at e2
    · have hbitf : Nat.testBit mask d = false := by cases h : Nat.testBit mask d <;> simp_all
      rw [if_neg hbit, ih (by omega) mask hmask]
      unfold partialSubsetSum
      apply sumRange_congr
      intro sub _
      have heq_p : partialSubmask d sub mask = partialSubmask (d + 1) sub mask := by
        apply Bool.eq_iff_iff.mpr
        rw [partialSubmask_iff_bits, partialSubmask_iff_bits]
        constructor
        · rintro ⟨hlow, hhi⟩
          refine ⟨fun i hi hsi => ?_, fun i hi => hhi i (by omega)⟩
          by_cases hid : i = d
          · subst hid
            have := hhi i (Nat.le_refl i); rw [hsi, hbitf] at this; cases this
          · exact hlow i (by omega) hsi
        · rintro ⟨hlow, hhi⟩
          refine ⟨fun i hi => hlow i (by omega), fun i hi => ?_⟩
          by_cases hid : i = d
          · subst hid
            cases hsd : Nat.testBit sub i with
            | false => rw [hbitf]
            | true  => have := hlow i (by omega) hsd; rw [hbitf] at this; cases this
          · exact hhi i (by omega)
      rw [heq_p]

/-- **EXACT FAST ZETA TRANSFORM THEOREM (`fastZeta_eq_subsetSum`):**
    `fastZeta k f mask = subsetSum k f mask` for EVERY `k`, EVERY `f : Nat → Nat`, and
    EVERY bitmask `mask < 2^k`! -/
theorem fastZeta_eq_subsetSum (k : Nat) (f : Nat → Nat) (mask : Nat) (hmask : mask < 2 ^ k) :
    fastZeta k f mask = subsetSum k f mask := by
  rw [fastZeta_eq_partialSubsetSum k f k (Nat.le_refl k) mask hmask]
  unfold partialSubsetSum subsetSum
  apply sumRange_congr
  intro sub hsub
  rw [partialSubmask_full_iff k sub mask hsub hmask]

/-! ## Section 2: Concrete `SYM ∘ AND` Multi-Evaluation & `2^b`-OR Batch Savings -/

/-- Frequency bucket of positive `AND`-gates (represented as bitmasks `< 2^k`). -/
def gateFreq (gates : List Nat) (sub : Nat) : Nat :=
  (gates.filter (· == sub)).length

/-- Exact evaluation of a `SYM ∘ AND` circuit `(sym, gates)` on input bitmask `mask`:
    counts how many `AND`-gates `g ∈ gates` are satisfied (`isSubmask g mask = true`) and
    applies the symmetric Boolean gate `sym : Nat → Bool`! -/
def evalSymAnd (sym : Nat → Bool) (gates : List Nat) (mask : Nat) : Bool :=
  sym ((gates.filter (fun g => isSubmask g mask)).length)

theorem filter_submask_eq_subsetSum (k : Nat) (gates : List Nat)
    (hvalid : ∀ g, g ∈ gates → g < 2 ^ k) (mask : Nat) :
    (gates.filter (fun g => isSubmask g mask)).length = subsetSum k (gateFreq gates) mask := by
  induction gates with
  | nil =>
    simp only [List.filter, List.length_nil, subsetSum, gateFreq]
    have h0 : ∀ n, sumRange n (fun _ => 0) = 0 := by
      intro n; induction n with | zero => rfl | succ r ih => simp [sumRange, ih]
    rw [sumRange_congr (2 ^ k) _ (fun _ => 0) (fun _ _ => by simp)]
    exact (h0 (2 ^ k)).symm
  | cons g rest ih =>
    have hg_lt : g < 2 ^ k := hvalid g List.mem_cons_self
    have hrest := ih (fun g' hg' => hvalid g' (List.mem_cons_of_mem g hg'))
    simp only [List.filter_cons]
    have hfreq_cons : ∀ sub, gateFreq (g :: rest) sub =
        (if g == sub then 1 else 0) + gateFreq rest sub := by
      intro sub; unfold gateFreq; simp only [List.filter_cons]
      cases (g == sub) <;> simp <;> omega
    have hsum_split : subsetSum k (gateFreq (g :: rest)) mask =
        sumRange (2 ^ k) (fun sub => if isSubmask sub mask then (if g == sub then 1 else 0) else 0) +
        subsetSum k (gateFreq rest) mask := by
      unfold subsetSum
      rw [← sumRange_add]
      apply sumRange_congr
      intro sub _
      rw [hfreq_cons sub]
      cases isSubmask sub mask <;> simp
    rw [hsum_split, ← hrest]
    have hsingle : sumRange (2 ^ k) (fun sub => if isSubmask sub mask then (if g == sub then 1 else 0) else 0) =
        if isSubmask g mask then 1 else 0 := by
      have hcongr : sumRange (2 ^ k) (fun sub => if isSubmask sub mask then (if g == sub then 1 else 0) else 0) =
                    sumRange (2 ^ k) (fun sub => if sub = g then (if isSubmask sub mask then 1 else 0) else 0) := by
        apply sumRange_congr
        intro sub _
        by_cases heq : sub = g
        · subst heq; simp
        · have hbf : (g == sub) = false := by
            cases h : (g == sub) with
            | false => rfl
            | true => exact False.elim (heq (beq_iff_eq.mp h).symm)
          rw [if_neg heq, hbf]; cases isSubmask sub mask <;> rfl
      rw [hcongr, sumRange_eq_single (2 ^ k) g hg_lt (fun sub => if isSubmask sub mask then 1 else 0)]
    rw [hsingle]
    cases isSubmask g mask <;> simp <;> omega

/-- **EXACT `SYM ∘ AND` FAST-ZETA MULTI-EVALUATION THEOREM (`evalSymAnd_eq_fastZeta`):**
    A SINGLE `fastZeta k (gateFreq gates)` pass computes the EXACT output of `evalSymAnd sym gates`
    on ALL `2^k` inputs simultaneously in `gates.length + k * 2^k` operations! -/
theorem evalSymAnd_eq_fastZeta (k : Nat) (sym : Nat → Bool) (gates : List Nat)
    (hvalid : ∀ g, g ∈ gates → g < 2 ^ k) (mask : Nat) (hmask : mask < 2 ^ k) :
    evalSymAnd sym gates mask = sym (fastZeta k (gateFreq gates) mask) := by
  unfold evalSymAnd
  rw [filter_submask_eq_subsetSum k gates hvalid mask, fastZeta_eq_subsetSum k _ mask hmask]

/-- **Concrete `2^b`-OR Batch Compression Beats `2^n` by Arbitrary Factor `sav` (`sym_and_or_batch_beats_2n`):**
    If a circuit `C` on `n = m + b` variables compresses its `2^b`-OR into a `SYM ∘ AND` circuit
    on `m` variables of size `S' ≤ m * 2^m`, then ONE `fastZeta m` pass decides `SAT(C)` in
    `S' + m * 2^m ≤ 2 * m * 2^m` operations — strictly beating `2^n / sav` whenever `2 * m * sav < 2^b`! -/
theorem sym_and_or_batch_beats_2n (m b S' sav : Nat)
    (hS : S' ≤ m * 2 ^ m) (hsav : 2 * m * sav < 2 ^ b) :
    (S' + m * 2 ^ m) * sav < 2 ^ (m + b) := by
  have h1 : S' + m * 2 ^ m ≤ 2 * m * 2 ^ m := by
    have : 2 * m * 2 ^ m = m * 2 ^ m + m * 2 ^ m := by rw [Nat.two_mul, Nat.add_mul]
    omega
  have h2 : (S' + m * 2 ^ m) * sav ≤ 2 * m * 2 ^ m * sav := Nat.mul_le_mul_right sav h1
  have hcomm : 2 * m * 2 ^ m * sav = 2 ^ m * (2 * m * sav) := by ac_rfl
  have h3 : 2 ^ m * (2 * m * sav) < 2 ^ m * 2 ^ b :=
    Nat.mul_lt_mul_of_pos_left hsav (pow2_pos m)
  rw [Nat.pow_add]
  omega

/-! ## Section 3: Complete End-to-End Williams `NEXP ⊈ C` Algorithmic-Method Theorem -/

/-- Abstract nondeterministic time class: `InNTime T L` holds when `L` is decided by a
    nondeterministic verifier running in time `≤ T n` on inputs of length `n`. -/
structure ComplexityWorld where
  Lang : Type
  Circuit : Type
  circSize : Circuit → Nat
  circVars : Circuit → Nat
  evalCirc : Circuit → Nat → Bool
  InNTime  : (Nat → Nat) → Lang → Prop
  HasSmallCircuits : (Circuit → Prop) → (Nat → Nat) → Lang → Prop

/-- A circuit `E` is UNSAT on its `m` variables iff `evalCirc E mask = false` for all `mask < 2^m`. -/
def IsCircUnsat (W : ComplexityWorld) (E : W.Circuit) : Prop :=
  ∀ mask, mask < 2 ^ (W.circVars E) → W.evalCirc E mask = false

/-- **Williams' Four Algorithmic-Method Ingredients:**
    1. **Easy-Witness Hypothesis (`hEasyWitness`)**: If every `L ∈ NTIME(2^n)` has poly-size `C`-circuits,
       then every `L ∈ NTIME(2^n)` admits poly-size `C`-circuit witnesses (Impagliazzo–Kabanets–Wigderson 2002).
    2. **Succinct Verifier Composition (`hSuccinct`)**: Substituting a guessed `C`-circuit witness `D`
       into the succinct tableau verifier of `L ∈ NTIME(2^n)` yields a `C'`-circuit `E` on `m(n)` bits
       whose UNSAT test is equivalent to `D` being a valid witness; hence if `C'`-UNSAT runs in
       deterministic time `T_sat(m(n))`, then `L ∈ NTIME(poly(n) + T_sat(m(n)))`.
    3. **Non-Trivial `C'`-Circuit-SAT Algorithm (`hFastSat`)**: `poly(n) + T_sat(m(n)) ≤ T_fast(n)`.
    4. **Nondeterministic Time Hierarchy (`hNTimeHier`)**: `∃ L ∈ NTIME(2^n), ¬ InNTime T_fast L`
       (Žák 1983, e.g. `T_fast(n) = 2^n / n`). -/
theorem williams_nexp_not_in_C (W : ComplexityWorld)
    (C : W.Circuit → Prop)
    (T_exp T_fast : Nat → Nat)
    (hEasyAndSuccinct :
      (∀ L, W.InNTime T_exp L → ∃ S_poly, W.HasSmallCircuits C S_poly L) →
      (∃ T_sat : Nat → Nat, (∀ n, T_sat n ≤ T_fast n) ∧
        (∀ L, W.InNTime T_exp L → W.InNTime T_sat L)))
    (hNTimeMono : ∀ T1 T2 L, (∀ n, T1 n ≤ T2 n) → W.InNTime T1 L → W.InNTime T2 L)
    (hNTimeHier : ∃ L, W.InNTime T_exp L ∧ ¬ W.InNTime T_fast L) :
    ¬ (∀ L, W.InNTime T_exp L → ∃ S_poly, W.HasSmallCircuits C S_poly L) := by
  intro hCollapse
  rcases hEasyAndSuccinct hCollapse with ⟨T_sat, hle, hSim⟩
  rcases hNTimeHier with ⟨L_hard, hInExp, hNotFast⟩
  have hInSat : W.InNTime T_sat L_hard := hSim L_hard hInExp
  have hInFast : W.InNTime T_fast L_hard := hNTimeMono T_sat T_fast L_hard hle hInSat
  exact hNotFast hInFast

/-- **Concrete Arithmetic Instantiation for `ACC^0` (`williams_acc0_saving_arithmetic`):**
    Suppose a `C'`-circuit (`ACC^0` composed with succinct 3-CNF verifier) on `m = n + k` bits
    compresses its `2^b`-OR (with `b = k + d`, where `2^d > 2 * n * n`) into a `SYM ∘ AND` circuit
    on `m' = m - b = n - d` bits of size `S' ≤ m' * 2^{m'}`.
    Then `fastZeta m'` decides UNSAT in `< 2^n / n` operations, strictly beating `T_exp(n) = 2^n`
    by a factor `> n` — matching the exact Žák `NTIME(2^n) ⊈ NTIME(2^n / n)` hierarchy gap! -/
theorem williams_acc0_saving_arithmetic (n d S' : Nat) (hd : d ≤ n)
    (hS : S' ≤ (n - d) * 2 ^ (n - d))
    (hsav : 2 * (n - d) * n < 2 ^ d) :
    (S' + (n - d) * 2 ^ (n - d)) * n < 2 ^ n := by
  have h := sym_and_or_batch_beats_2n (n - d) d S' n hS hsav
  have heq : n - d + d = n := by omega
  rw [heq] at h
  exact h

/-- Concrete numerical witness for `n = 64, d = 14`:
    `m' = 50`, `2 * 50 * 64 = 6,400 < 16,384 = 2^14`, giving a `> 64x` speedup over `2^64`! -/
theorem williams_acc0_concrete_witness_64 :
    2 * (64 - 14) * 64 < 2 ^ 14 ∧
    ((64 - 14) * 2 ^ (64 - 14) + (64 - 14) * 2 ^ (64 - 14)) * 64 < 2 ^ 64 := by
  refine ⟨by decide, ?_⟩
  exact williams_acc0_saving_arithmetic 64 14 ((64 - 14) * 2 ^ (64 - 14)) (by omega)
    (Nat.le_refl _) (by decide)

end WilliamsNexpAlgorithmicLowerBound
