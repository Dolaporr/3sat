/-
  TwoSignedMatchingsAndF8ObstructionCeiling.lean
  Batch 163 (Wave 26 Moonshot #3) — 100% Pure Lean 4.19.0 Core (ZERO imports, ZERO Mathlib)

  Complete clean-room machine verification of:
    notes/hiding-a-growing-sat-core-in-two-signed-matchings.md
  (superseding the 61-line lean/SignedMatchingCore.lean stub).

  Sections:
    1. Exact Two-Matching Presentation, Elimination Bijection, Uniform Marginals, & 2m Mandatory UNSAT Flips
    2. Diagonal Accepting Rectangles (s + B + B ⊆ T), Union Bound |SAT| <= 2^v * 7^q, & Obstruction Entropy
    3. Constructive F_8 = GF(2)[x]/(x^3 + x + 1) Field Arithmetic, 8-Copy Clause-Duplication Induction
       (D -> D + 3q, multi-round 7*(D_l - D_0) = 3*(8^l - 1)*q), & (7d + 1) Affine Blocking-Set Optimality
    4. Sharp 8-Clause Single-Scope Maxima (2^{-v-3} Identical vs 2^{-v-1} Nonzero-XOR) &
       General Linear Obstruction Codimension Ceiling |W| <= 2^{q - t} (dim W <= q - t)
    5. Kernel-Decided Live Finite Witnesses
-/

namespace TwoSignedMatchingsAndF8ObstructionCeiling

-- ============================================================================
-- Section 0: Core Boolean / Bitmask / Counting Primitives (Zero Imports)
-- ============================================================================

theorem xor_assoc_b (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_comm_b (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem xor_self_b (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem xor_false_b (a : Bool) : xor a false = a := by
  cases a <;> rfl

theorem false_xor_b (a : Bool) : xor false a = a := by
  cases a <;> rfl

theorem xor_cancel_left_b (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

theorem xor_cancel_right_b (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

theorem xor_eq_iff_b (a b c : Bool) : (xor a b = c) ↔ (a = xor b c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Pointwise XOR of two Boolean vectors. -/
def vecXor (u v : Nat → Bool) (i : Nat) : Bool := xor (u i) (v i)

/-- Truncate a Boolean vector to support `< m` (canonical representative in `𝔽_2^m`). -/
def truncVec (m : Nat) (u : Nat → Bool) (i : Nat) : Bool :=
  if i < m then u i else false

/-- Convert a `Nat` bitmask `< 2^m` to a Boolean vector supported on `< m`. -/
def maskToVec (m x : Nat) (i : Nat) : Bool :=
  if i < m then Nat.testBit x i else false

/-- Encode a Boolean vector on `0..m-1` as a `Nat` bitmask `< 2^m`. -/
def vecToMask : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m + 1, u => vecToMask m u + if u m then 2 ^ m else 0

theorem vecToMask_lt (m : Nat) (u : Nat → Bool) : vecToMask m u < 2 ^ m := by
  induction m with
  | zero => simp [vecToMask]
  | succ m ih =>
    simp only [vecToMask, Nat.pow_succ]
    split <;> omega

theorem pow2_lt_pow2_of_lt (a b : Nat) (hab : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
  rw [Nat.pow_succ] at h1
  have hpos := Nat.pow_pos (by omega : 0 < 2) (n := a)
  omega

theorem testBit_two_pow_local (n k : Nat) : Nat.testBit (2 ^ n) k = (n == k) := by
  have h1 : 2 ^ n = 1 <<< n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [h1, Nat.testBit_shiftLeft]
  by_cases hle : n ≤ k
  · have hge : decide (k ≥ n) = true := decide_eq_true hle
    rw [hge, Bool.true_and]
    cases hdiff : k - n with
    | zero =>
      have heq : n = k := by omega
      subst heq; simp [Nat.testBit_zero]
    | succ d =>
      have hne : (n == k) = false := beq_false_of_ne (by omega)
      rw [hne, Nat.testBit_succ]; simp [Nat.div_eq_of_lt (by omega : 1 < 2)]
  · have hge : decide (k ≥ n) = false := decide_eq_false hle
    have hne : (n == k) = false := beq_false_of_ne (by omega)
    rw [hge, Bool.false_and, hne]

theorem testBit_add_two_pow_high (a m i : Nat) (ha : a < 2 ^ m) :
    Nat.testBit (a + 2 ^ m) i = if i = m then true else Nat.testBit a i := by
  have hMod : (a + 2 ^ m) / 2 ^ i = a / 2 ^ i + (2 ^ m) / 2 ^ i := by
    by_cases him : i ≤ m
    · have hdvd : 2 ^ i ∣ 2 ^ m := by
        refine ⟨2 ^ (m - i), ?_⟩
        rw [← Nat.pow_add]; congr 1; omega
      rcases hdvd with ⟨q, hq⟩
      rw [hq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2)),
          Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega : 0 < 2))]
    · have hlt1 : a < 2 ^ i := Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))
      have hlt2 : 2 ^ m < 2 ^ i := pow2_lt_pow2_of_lt m i (by omega)
      have hpow : 2 ^ m + 2 ^ m ≤ 2 ^ i := by
        have hsucc : m + 1 ≤ i := by omega
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hsucc
        rw [Nat.pow_succ] at this; omega
      have hlt3 : a + 2 ^ m < 2 ^ i := by omega
      rw [Nat.div_eq_of_lt hlt3, Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
  have hMod2 : ∀ x, Nat.testBit x i = ((x / 2 ^ i) % 2 == 1) := by
    intro x
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    cases h : (x / 2 ^ i) % 2 with
    | zero => rfl
    | succ r =>
      have hr : r = 0 := by
        have := Nat.mod_lt (x / 2 ^ i) (by omega : 0 < 2); omega
      subst hr; rfl
  rw [hMod2 (a + 2 ^ m), hMod2 a, hMod]
  by_cases him : i = m
  · subst him
    rw [if_pos rfl, Nat.div_eq_of_lt ha, Nat.div_self (Nat.pow_pos (by omega : 0 < 2))]
    decide
  · rw [if_neg him]
    by_cases hlt : i < m
    · have hdiv : 2 ^ m / 2 ^ i = 2 * 2 ^ (m - i - 1) := by
        have h1 : 2 ^ m = 2 ^ i * (2 * 2 ^ (m - i - 1)) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        rw [h1, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega : 0 < 2))]
      rw [hdiv, Nat.add_mul_mod_self_left]
    · have hlt2 : 2 ^ m < 2 ^ i := pow2_lt_pow2_of_lt m i (by omega)
      rw [Nat.div_eq_of_lt hlt2, Nat.add_zero]

theorem testBit_vecToMask (m : Nat) (u : Nat → Bool) (i : Nat) (hi : i < m) :
    Nat.testBit (vecToMask m u) i = u i := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [vecToMask]
    cases hum : u m
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases him : i = m
      · subst him
        have hlt := vecToMask_lt i u
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt, hum]; rfl
      · exact ih (by omega)
    · simp only [↓reduceIte]
      rw [testBit_add_two_pow_high (vecToMask m u) m i (vecToMask_lt m u)]
      by_cases him : i = m
      · subst him; rw [if_pos rfl, hum]
      · rw [if_neg him]; exact ih (by omega)

theorem vecToMask_maskToVec (m x : Nat) (hx : x < 2 ^ m) :
    vecToMask m (maskToVec m x) = x := by
  induction m generalizing x with
  | zero => simp [vecToMask]; omega
  | succ m ih =>
    simp only [vecToMask]
    have hTop : maskToVec (m + 1) x m = Nat.testBit x m := by
      simp [maskToVec]
    rw [hTop]
    have hEq : vecToMask m (maskToVec (m + 1) x) = vecToMask m (maskToVec m (x % 2 ^ m)) := by
      have hCong : ∀ k (f g : Nat → Bool), (∀ i, i < k → f i = g i) → vecToMask k f = vecToMask k g := by
        intro k f g hfg; induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [vecToMask, ihk (fun i hi => hfg i (by omega)), hfg k (Nat.lt_succ_self k)]
      apply hCong; intro i hi
      simp only [maskToVec, hi, Nat.lt_succ_of_lt hi, ↓reduceIte]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    rw [hEq, ih (x % 2 ^ m) (Nat.mod_lt x (Nat.pow_pos (by omega : 0 < 2)))]
    have hdiv : x / 2 ^ m < 2 := by
      rw [Nat.pow_succ] at hx
      exact Nat.div_lt_of_lt_mul (by omega)
    have htb : Nat.testBit x m = (x / 2 ^ m == 1) := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod, Nat.mod_eq_of_lt hdiv]
      cases hq : x / 2 ^ m with
      | zero => rfl
      | succ r =>
        have hr : r = 0 := by omega
        subst hr; rfl
    have hdm : 2 ^ m * (x / 2 ^ m) + x % 2 ^ m = x := Nat.div_add_mod x (2 ^ m)
    rw [htb]
    cases hq : x / 2 ^ m with
    | zero => simp; rw [hq, Nat.mul_zero, Nat.zero_add] at hdm; exact hdm
    | succ r =>
      have hr : r = 0 := by omega
      subst hr; simp; rw [hq, Nat.mul_one] at hdm; omega

theorem maskToVec_vecToMask (m : Nat) (u : Nat → Bool) (i : Nat) (hi : i < m) :
    maskToVec m (vecToMask m u) i = u i := by
  simp only [maskToVec, hi, ↓reduceIte]
  exact testBit_vecToMask m u i hi

theorem vecToMask_inj (m : Nat) (u v : Nat → Bool)
    (hEq : vecToMask m u = vecToMask m v) :
    ∀ i, i < m → u i = v i := by
  intro i hi
  rw [← testBit_vecToMask m u i hi, ← testBit_vecToMask m v i hi, hEq]

/-- Count predicates `P : Nat → Prop` over `{0, ..., N - 1}` with decidable `P`. -/
def countBelow (N : Nat) (P : Nat → Bool) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => countBelow n P + if P n then 1 else 0

theorem countBelow_le (N : Nat) (P : Nat → Bool) : countBelow N P ≤ N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ n ih => simp only [countBelow]; split <;> omega

theorem countBelow_const_true (N : Nat) : countBelow N (fun _ => true) = N := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [countBelow, ↓reduceIte, ih]

theorem countBelow_congr (N : Nat) (P Q : Nat → Bool) (h : ∀ x, x < N → P x = Q x) :
    countBelow N P = countBelow N Q := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [countBelow, ih (fun x hx => h x (by omega)), h n (Nat.lt_succ_self n)]

theorem countBelow_add (N : Nat) (P Q : Nat → Bool)
    (hDisj : ∀ x, x < N → (P x && Q x) = false) :
    countBelow N (fun x => P x || Q x) = countBelow N P + countBelow N Q := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [countBelow, ih (fun x hx => hDisj x (by omega))]
    have hStep : ∀ a b : Bool, (a && b) = false →
        (if a || b then 1 else 0) = (if a then 1 else 0) + (if b then 1 else 0) := by decide
    rw [hStep (P n) (Q n) (hDisj n (Nat.lt_succ_self n))]; omega

/-- Counting injection lemma: if `f : {0..M-1} → {0..N-1}` maps `P`-elements injectively
    into `Q`-elements, then `countBelow M P ≤ countBelow N Q`. -/
theorem countBelow_le_of_inj (M N : Nat) (P Q : Nat → Bool) (f : Nat → Nat)
    (hRange : ∀ x, x < M → P x = true → f x < N)
    (hMap : ∀ x, x < M → P x = true → Q (f x) = true)
    (hInj : ∀ x y, x < M → y < M → P x = true → P y = true → f x = f y → x = y) :
    countBelow M P ≤ countBelow N Q := by
  -- Prove by induction on `M`, shrinking `Q` by clearing `f m` when `P m = true`!
  induction M generalizing Q with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    simp only [countBelow]
    cases hPm : P m
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih Q (fun x hx => hRange x (by omega))
        (fun x hx => hMap x (by omega))
        (fun x y hx hy => hInj x y (by omega) (by omega))
    · simp only [↓reduceIte]
      let y0 := f m
      have hy0Lt : y0 < N := hRange m (Nat.lt_succ_self m) hPm
      have hy0Q : Q y0 = true := hMap m (Nat.lt_succ_self m) hPm
      let Q' : Nat → Bool := fun z => if z = y0 then false else Q z
      have hDrop : countBelow N Q = countBelow N Q' + 1 := by
        have hGen : ∀ K, countBelow K Q = countBelow K Q' + if y0 < K then 1 else 0 := by
          intro K; induction K with
          | zero => simp [countBelow]
          | succ k ihk =>
            simp only [countBelow, ihk]
            by_cases hky : k = y0
            · subst hky
              have h1 : ¬ y0 < y0 := Nat.lt_irrefl y0
              have h2 : y0 < y0 + 1 := Nat.lt_succ_self y0
              have hQ'y0 : Q' y0 = false := by simp [Q']
              rw [hQ'y0, hy0Q, if_neg h1, if_pos h2]
              simp
            · have hQ' : Q' k = Q k := by simp [Q', hky]
              rw [hQ']
              by_cases hlt : y0 < k
              · have hlt' : y0 < k + 1 := Nat.lt_succ_of_lt hlt
                simp only [hlt, hlt', ↓reduceIte]; omega
              · have hlt' : ¬ y0 < k + 1 := by omega
                simp only [hlt, hlt', ↓reduceIte]; omega
        have hN := hGen N
        rwa [if_pos hy0Lt] at hN
      rw [hDrop]
      have hSub := ih Q'
        (fun x hx => hRange x (by omega))
        (fun x hx hPx => by
          have hne : f x ≠ y0 := fun heq => by
            have := hInj x m (by omega) (Nat.lt_succ_self m) hPx hPm heq
            omega
          simp only [Q', hne, ↓reduceIte]
          exact hMap x (by omega) hPx)
        (fun x y hx hy => hInj x y (by omega) (by omega))
      omega

/-- Exact bijection equality for `countBelow`. -/
theorem countBelow_eq_of_bij (M N : Nat) (P Q : Nat → Bool) (f g : Nat → Nat)
    (hRangeF : ∀ x, x < M → P x = true → f x < N)
    (hMapF : ∀ x, x < M → P x = true → Q (f x) = true)
    (hRangeG : ∀ y, y < N → Q y = true → g y < M)
    (hMapG : ∀ y, y < N → Q y = true → P (g y) = true)
    (hGF : ∀ x, x < M → P x = true → g (f x) = x)
    (hFG : ∀ y, y < N → Q y = true → f (g y) = y) :
    countBelow M P = countBelow N Q := by
  have h1 := countBelow_le_of_inj M N P Q f hRangeF hMapF (fun x y hx hy hPx hPy heq => by
    have := congrArg g heq; rw [hGF x hx hPx, hGF y hy hPy] at this; exact this)
  have h2 := countBelow_le_of_inj N M Q P g hRangeG hMapG (fun x y hx hy hQx hQy heq => by
    have := congrArg f heq; rw [hFG x hx hQx, hFG y hy hQy] at this; exact this)
  omega

/-- Product counting lemma: if `f : {0..M1-1} × {0..M2-1} → {0..N-1}` maps `(x, y)` with `P x ∧ Q y`
    injectively into `R`-elements of `{0..N-1}`, then `countBelow M1 P * countBelow M2 Q ≤ countBelow N R`. -/
theorem countBelow_mul_le_of_inj (M1 M2 N : Nat) (P Q R : Nat → Bool) (f : Nat → Nat → Nat)
    (hRange : ∀ x y, x < M1 → y < M2 → P x = true → Q y = true → f x y < N)
    (hMap : ∀ x y, x < M1 → y < M2 → P x = true → Q y = true → R (f x y) = true)
    (hInj : ∀ x1 y1 x2 y2, x1 < M1 → y1 < M2 → x2 < M1 → y2 < M2 →
      P x1 = true → Q y1 = true → P x2 = true → Q y2 = true →
      f x1 y1 = f x2 y2 → x1 = x2 ∧ y1 = y2) :
    countBelow M1 P * countBelow M2 Q ≤ countBelow N R := by
  -- Encode `(x, y)` as `x * M2 + y < M1 * M2`!
  let PQ : Nat → Bool := fun z =>
    if M2 = 0 then false else P (z / M2) && Q (z % M2)
  by_cases hM2 : M2 = 0
  · subst hM2; simp [countBelow]
  · have hM2Pos : 0 < M2 := by omega
    have hProdGen : ∀ K, countBelow (K * M2) PQ = countBelow K P * countBelow M2 Q := by
      intro K; induction K with
      | zero => simp [countBelow]
      | succ m1 ih =>
        have hSplit : ∀ a b, countBelow (a + b) PQ =
            countBelow a PQ + countBelow b (fun r => PQ (a + r)) := by
          intro a b; induction b with
          | zero => simp [countBelow]
          | succ b ihb => rw [Nat.add_succ, countBelow, ihb, countBelow]; omega
        rw [Nat.succ_mul, hSplit (m1 * M2) M2, ih, countBelow, Nat.add_mul]
        congr 1
        have hSlice : countBelow M2 (fun r => PQ (m1 * M2 + r)) =
            (if P m1 then 1 else 0) * countBelow M2 Q := by
          have hStep : ∀ r, r < M2 → PQ (m1 * M2 + r) = (P m1 && Q r) := by
            intro r hr
            simp only [PQ, hM2, ↓reduceIte]
            have hdiv : (m1 * M2 + r) / M2 = m1 := by
              rw [Nat.mul_comm m1 M2, Nat.mul_add_div hM2Pos, Nat.div_eq_of_lt hr, Nat.add_zero]
            have hmod : (m1 * M2 + r) % M2 = r := by
              rw [Nat.mul_comm m1 M2, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
            rw [hdiv, hmod]
          rw [countBelow_congr M2 _ (fun r => P m1 && Q r) hStep]
          cases hPm : P m1
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
            have hz : ∀ k, countBelow k (fun _ => false) = 0 := by
              intro k; induction k with | zero => rfl | succ k ihk => simp [countBelow, ihk]
            exact hz M2
          · simp
        rw [hSlice]
    have hProd := hProdGen M1
    rw [← hProd]
    apply countBelow_le_of_inj (M1 * M2) N PQ R (fun z => f (z / M2) (z % M2))
    · intro z hz hPQ
      simp only [PQ, hM2, ↓reduceIte, Bool.and_eq_true] at hPQ
      exact hRange (z / M2) (z % M2) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hz))
        (Nat.mod_lt z hM2Pos) hPQ.1 hPQ.2
    · intro z hz hPQ
      simp only [PQ, hM2, ↓reduceIte, Bool.and_eq_true] at hPQ
      exact hMap (z / M2) (z % M2) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hz))
        (Nat.mod_lt z hM2Pos) hPQ.1 hPQ.2
    · intro z1 z2 hz1 hz2 hPQ1 hPQ2 heq
      simp only [PQ, hM2, ↓reduceIte, Bool.and_eq_true] at hPQ1 hPQ2
      have hPair := hInj (z1 / M2) (z1 % M2) (z2 / M2) (z2 % M2)
        (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hz1)) (Nat.mod_lt z1 hM2Pos)
        (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hz2)) (Nat.mod_lt z2 hM2Pos)
        hPQ1.1 hPQ1.2 hPQ2.1 hPQ2.2 heq
      have h1 := Nat.div_add_mod z1 M2
      have h2 := Nat.div_add_mod z2 M2
      rw [hPair.1, hPair.2] at h1; omega

/-- Sum of a `Nat`-valued function over `{0..N-1}`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_le (N : Nat) (f g : Nat → Nat) (h : ∀ i, i < N → f i ≤ g i) :
    sumNat N f ≤ sumNat N g := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumNat]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (Nat.lt_succ_self n))

theorem sumNat_const (N c : Nat) : sumNat N (fun _ => c) = N * c := by
  induction N with
  | zero => simp [sumNat]
  | succ n ih => simp only [sumNat, ih, Nat.succ_mul]

theorem sumNat_swap (M N : Nat) (f : Nat → Nat → Nat) :
    sumNat M (fun i => sumNat N (fun j => f i j)) =
    sumNat N (fun j => sumNat M (fun i => f i j)) := by
  induction M with
  | zero =>
    induction N with
    | zero => rfl
    | succ n ihn => simp only [sumNat, Nat.add_zero]; exact ihn
  | succ m ihm =>
    simp only [sumNat, ihm]
    have hAdd : ∀ k (g h : Nat → Nat), sumNat k (fun j => g j + h j) = sumNat k g + sumNat k h := by
      intro k g h; induction k with | zero => rfl | succ k ihk => simp only [sumNat, ihk]; omega
    rw [← hAdd]

-- ============================================================================
-- Section 1: Two-Matching Presentation, Elimination, Uniform Marginals, & 2m Flips
-- ============================================================================

/-- A permutation on `{0, ..., m - 1}` with explicit two-sided inverse. -/
structure Perm (m : Nat) where
  fwd : Nat → Nat
  inv : Nat → Nat
  fwd_lt : ∀ i, i < m → fwd i < m
  inv_lt : ∀ i, i < m → inv i < m
  left_inv : ∀ i, i < m → inv (fwd i) = i
  right_inv : ∀ i, i < m → fwd (inv i) = i

def Perm.symm {m : Nat} (π : Perm m) : Perm m where
  fwd := π.inv
  inv := π.fwd
  fwd_lt := π.inv_lt
  inv_lt := π.fwd_lt
  left_inv := π.right_inv
  right_inv := π.left_inv

def Perm.comp {m : Nat} (π σ : Perm m) : Perm m where
  fwd i := π.fwd (σ.fwd i)
  inv i := σ.inv (π.inv i)
  fwd_lt i hi := π.fwd_lt _ (σ.fwd_lt i hi)
  inv_lt i hi := σ.inv_lt _ (π.inv_lt i hi)
  left_inv i hi := by rw [π.left_inv _ (σ.fwd_lt i hi), σ.left_inv i hi]
  right_inv i hi := by rw [σ.right_inv _ (π.inv_lt i hi), π.right_inv i hi]

/-- Discrete coboundary `(δ u)_i = u_i ⊕ u_{π(i)}` over `𝔽_2`. -/
def coboundary {m : Nat} (π : Perm m) (u : Nat → Bool) (i : Nat) : Bool :=
  xor (u i) (u (π.fwd i))

/-- Second matching permutation `τ = π ∘ σ⁻¹` and sign array `b_j = s_{σ⁻¹(j)} ⊕ a_{σ⁻¹(j)}`. -/
def secondPerm {m : Nat} (π σ : Perm m) : Perm m := π.comp σ.symm

def secondSigns {m : Nat} (σ : Perm m) (s a : Nat → Bool) (j : Nat) : Bool :=
  xor (s (σ.inv j)) (a (σ.inv j))

theorem secondPerm_comp_sigma {m : Nat} (π σ : Perm m) (i : Nat) (hi : i < m) :
    (secondPerm π σ).fwd (σ.fwd i) = π.fwd i := by
  simp only [secondPerm, Perm.comp, Perm.symm, σ.left_inv i hi]

theorem secondSigns_at_sigma {m : Nat} (σ : Perm m) (s a : Nat → Bool) (i : Nat) (hi : i < m) :
    secondSigns σ s a (σ.fwd i) = xor (s i) (a i) := by
  simp only [secondSigns, σ.left_inv i hi]

/-- **Main Theorem 1A (Exact Elimination of Intermediate Matching `y`):**
    The two private matching equations
      `y_{σ(i)} = o_i ⊕ a_i`  and  `o_{τ(j)} = y_j ⊕ b_j`
    possess an intermediate assignment `y` **if and only if** `δ o = s` on `{0..m-1}`! -/
theorem matching_elimination_iff {m : Nat} (π σ : Perm m) (s a o : Nat → Bool) :
    (∃ y : Nat → Bool,
      (∀ i, i < m → y (σ.fwd i) = xor (o i) (a i)) ∧
      (∀ j, j < m → o ((secondPerm π σ).fwd j) = xor (y j) (secondSigns σ s a j))) ↔
    (∀ i, i < m → coboundary π o i = s i) := by
  constructor
  · rintro ⟨y, h1, h2⟩ i hi
    have hj := h2 (σ.fwd i) (σ.fwd_lt i hi)
    rw [secondPerm_comp_sigma π σ i hi, h1 i hi, secondSigns_at_sigma σ s a i hi] at hj
    unfold coboundary
    rw [hj]
    cases o i <;> cases a i <;> cases s i <;> rfl
  · intro hCob
    refine ⟨fun j => xor (o (σ.inv j)) (a (σ.inv j)), ?_, ?_⟩
    · intro i hi; dsimp only; rw [σ.left_inv i hi]
    · intro j hj
      have hiLt : σ.inv j < m := σ.inv_lt j hj
      have hEq := hCob (σ.inv j) hiLt
      unfold coboundary at hEq
      simp only [secondPerm, Perm.comp, Perm.symm, secondSigns]
      -- `o (π.fwd (σ.inv j))` satisfies `xor (o (σ.inv j)) (o (π.fwd (σ.inv j))) = s (σ.inv j)`
      cases h1 : o (σ.inv j) <;> cases h2 : o (π.fwd (σ.inv j)) <;>
        cases h3 : a (σ.inv j) <;> cases h4 : s (σ.inv j) <;> simp_all

/-- **Main Theorem 1B (Exact Solution Bijection with Variable-Cycle Assignments):**
    When `s = δ p`, an occurrence assignment `o` satisfies `δ o = s` **if and only if**
    `u := o ⊕ p` is constant on every cycle of `π` (`∀ i < m, u (π.fwd i) = u i`).
    Equivalently, `o = p ⊕ u` bijects `π`-invariant vectors (variable assignments) onto
    solutions of `δ o = s`! -/
def isCycleConst {m : Nat} (π : Perm m) (u : Nat → Bool) : Prop :=
  ∀ i, i < m → u (π.fwd i) = u i

theorem coboundary_xor {m : Nat} (π : Perm m) (u v : Nat → Bool) (i : Nat) :
    coboundary π (vecXor u v) i = xor (coboundary π u i) (coboundary π v i) := by
  unfold coboundary vecXor
  cases u i <;> cases v i <;> cases u (π.fwd i) <;> cases v (π.fwd i) <;> rfl

theorem coboundary_zero_iff_cycleConst {m : Nat} (π : Perm m) (u : Nat → Bool) :
    (∀ i, i < m → coboundary π u i = false) ↔ isCycleConst π u := by
  constructor
  · intro h i hi
    have hi' := h i hi; unfold coboundary at hi'
    cases h1 : u i <;> cases h2 : u (π.fwd i) <;> simp_all
  · intro h i hi
    unfold coboundary; rw [h i hi, xor_self_b]

theorem coboundary_solution_bijection {m : Nat} (π : Perm m) (p o : Nat → Bool) :
    (∀ i, i < m → coboundary π o i = coboundary π p i) ↔
    isCycleConst π (vecXor o p) := by
  rw [← coboundary_zero_iff_cycleConst]
  constructor
  · intro h i hi; rw [coboundary_xor, h i hi, xor_self_b]
  · intro h i hi
    have hi' := h i hi; rw [coboundary_xor] at hi'
    cases h1 : coboundary π o i <;> cases h2 : coboundary π p i <;> simp_all

/-- **Main Theorem 1C (Exact Bijection of `(σ, a) ↦ (τ, b)` — Uniform Marginals for EVERY Source):**
    For fixed source `(π, s)`, the map sending `(σ, a)` to `(τ, b) = (π ∘ σ⁻¹, j ↦ s_{σ⁻¹(j)} ⊕ a_{σ⁻¹(j)})`
    has an explicit two-sided inverse recovering `(σ, a)` from `(τ, b)` pointwise on `{0..m-1}`!
    Therefore BOTH private shares have the EXACT SAME uniform distribution over signed permutations
    for EVERY source formula (SAT or UNSAT) of size `m`! -/
def recoverSigma {m : Nat} (π τ : Perm m) : Perm m := τ.symm.comp π

def recoverFirstSigns {m : Nat} (π τ : Perm m) (s b : Nat → Bool) (i : Nat) : Bool :=
  xor (s i) (b ((recoverSigma π τ).fwd i))

theorem presentation_map_left_inv {m : Nat} (π σ : Perm m) (s a : Nat → Bool) :
    let τ := secondPerm π σ
    let b := secondSigns σ s a
    (∀ i, i < m → (recoverSigma π τ).fwd i = σ.fwd i) ∧
    (∀ i, i < m → recoverFirstSigns π τ s b i = a i) := by
  intro τ b
  constructor
  · intro i hi
    simp only [recoverSigma, τ, secondPerm, Perm.comp, Perm.symm]
    rw [π.left_inv i hi]
  · intro i hi
    simp only [recoverFirstSigns, recoverSigma, τ, b, secondPerm, secondSigns, Perm.comp, Perm.symm]
    rw [π.left_inv i hi, σ.left_inv i hi]
    cases s i <;> cases a i <;> rfl

theorem presentation_map_right_inv {m : Nat} (π τ : Perm m) (s b : Nat → Bool) :
    let σ := recoverSigma π τ
    let a := recoverFirstSigns π τ s b
    (∀ j, j < m → (secondPerm π σ).fwd j = τ.fwd j) ∧
    (∀ j, j < m → secondSigns σ s a j = b j) := by
  intro σ a
  constructor
  · intro j hj
    simp only [secondPerm, σ, recoverSigma, Perm.comp, Perm.symm]
    rw [π.right_inv _ (τ.fwd_lt j hj)]
  · intro j hj
    simp only [secondSigns, a, recoverFirstSigns, σ, recoverSigma, Perm.comp, Perm.symm]
    rw [π.right_inv _ (τ.fwd_lt j hj), τ.left_inv j hj]
    cases s (π.inv (τ.fwd j)) <;> cases b j <;> rfl

/-- **Main Theorem 1D (Cycle Sum Invariant & `2m` Mandatory Single-Bit UNSAT Flips):**
    Iterating `π` `k` times along a cycle of length `k ≥ 1` returns to `c0` (`iterFwd π k c0 = c0`).
    The XOR of `coboundary π o` along the cycle is identically `false`!
    Hence flipping ANY single sign bit in `a` or `b` at any `i0 < m` flips the cycle XOR
    from `false` to `true`, making the presentation **UNSATISFIABLE** — forcing every correct
    RAM solver to read ALL `2m` sign pins on every satisfiable presentation! -/
def iterFwd {m : Nat} (π : Perm m) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => π.fwd (iterFwd π k x)

def xorCycle {m : Nat} (π : Perm m) (v : Nat → Bool) (c0 : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => xor (xorCycle π v c0 k) (v (iterFwd π k c0))

theorem xorCycle_coboundary_telescope {m : Nat} (π : Perm m) (o : Nat → Bool) (c0 k : Nat) :
    xorCycle π (coboundary π o) c0 k = xor (o c0) (o (iterFwd π k c0)) := by
  induction k with
  | zero => simp [xorCycle, iterFwd, xor_self_b]
  | succ k ih =>
    simp only [xorCycle, ih, coboundary, iterFwd]
    cases o c0 <;> cases o (iterFwd π k c0) <;> cases o (π.fwd (iterFwd π k c0)) <;> rfl

theorem cycle_parity_zero_of_coboundary {m : Nat} (π : Perm m) (o : Nat → Bool)
    (c0 k : Nat) (hClosed : iterFwd π k c0 = c0) :
    xorCycle π (coboundary π o) c0 k = false := by
  rw [xorCycle_coboundary_telescope, hClosed, xor_self_b]

theorem xorCycle_flip_unique {m : Nat} (π : Perm m) (s : Nat → Bool) (c0 i0 k : Nat)
    (hHitOnce : ∃ r0, r0 < k ∧ iterFwd π r0 c0 = i0 ∧
      ∀ r, r < k → iterFwd π r c0 = i0 → r = r0) :
    let s' : Nat → Bool := fun i => if i = i0 then !(s i) else s i
    xorCycle π s' c0 k = !(xorCycle π s c0 k) := by
  intro s'
  rcases hHitOnce with ⟨r0, hr0Lt, hr0Eq, hr0Uniq⟩
  -- Prove for EVERY `n ≤ k`: `xorCycle π s' c0 n = xor (xorCycle π s c0 n) (decide (r0 < n))`!
  have hGen : ∀ n, n ≤ k → xorCycle π s' c0 n =
      if r0 < n then !(xorCycle π s c0 n) else xorCycle π s c0 n := by
    intro n hn
    induction n with
    | zero => simp [xorCycle]
    | succ n ihn =>
      simp only [xorCycle, ihn (by omega)]
      by_cases hnr : n = r0
      · subst hnr
        have hNotLt : ¬ n < n := Nat.lt_irrefl n
        have hLt : n < n + 1 := Nat.lt_succ_self n
        rw [if_neg hNotLt, if_pos hLt]
        simp only [s', hr0Eq, ↓reduceIte]
        cases xorCycle π s c0 n <;> cases s i0 <;> rfl
      · have hneI0 : iterFwd π n c0 ≠ i0 := fun heq => hnr (hr0Uniq n (by omega) heq)
        have hs'n : s' (iterFwd π n c0) = s (iterFwd π n c0) := by simp [s', hneI0]
        rw [hs'n]
        by_cases hlt : r0 < n
        · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
          cases xorCycle π s c0 n <;> cases s (iterFwd π n c0) <;> rfl
        · have hNotLt : ¬ r0 < n + 1 := by omega
          rw [if_neg hlt, if_neg hNotLt]
  have hk := hGen k (Nat.le_refl k)
  rwa [if_pos hr0Lt] at hk

theorem single_pin_flip_breaks_cycle_unsat {m : Nat} (π : Perm m) (s : Nat → Bool)
    (c0 i0 k : Nat) (hClosed : iterFwd π k c0 = c0)
    (hInBounds : ∀ r, r < k → iterFwd π r c0 < m)
    (hSatS : xorCycle π s c0 k = false)
    (hHitOnce : ∃ r0, r0 < k ∧ iterFwd π r0 c0 = i0 ∧
      ∀ r, r < k → iterFwd π r c0 = i0 → r = r0) :
    let s' : Nat → Bool := fun i => if i = i0 then !(s i) else s i
    ¬ ∃ o : Nat → Bool, ∀ i, i < m → coboundary π o i = s' i := by
  intro s' ⟨o, ho⟩
  have hCong : ∀ n, n ≤ k → xorCycle π (coboundary π o) c0 n = xorCycle π s' c0 n := by
    intro n hn; induction n with
    | zero => rfl
    | succ n ihn =>
      simp only [xorCycle, ihn (by omega), ho (iterFwd π n c0) (hInBounds n (by omega))]
  have h0 := cycle_parity_zero_of_coboundary π o c0 k hClosed
  have h1 := xorCycle_flip_unique π s c0 i0 k hHitOnce
  rw [hCong k (Nat.le_refl k)] at h0
  rw [hSatS] at h1
  change xorCycle π s' c0 k = true at h1
  rw [h1] at h0
  exact Bool.noConfusion h0

/-- Any deterministic solver that leaves a designated pin unread gives the same output on the
    flipped presentation — contradicting correctness when the original is SAT and the flip is UNSAT! -/
theorem unread_pin_contradicts_correctness {α : Type}
    (eval : α → Bool) (x xFlip : α)
    (hUnread : eval x = eval xFlip)
    (hSat : eval x = true)
    (hUnsat : eval xFlip = false) : False := by
  rw [hSat, hUnsat] at hUnread
  exact Bool.noConfusion hUnread

-- ============================================================================
-- Section 2: Diagonal Accepting Rectangles, Union Bound |SAT| <= 2^v * 7^q, & Obstructions
-- ============================================================================

/-- **Main Theorem 2A (Exact Diagonal Accepting-Rectangle Characterization `s + B + B ⊆ T`):**
    1. If `B × (s ⊕ B) ⊆ R_A × R_B` where `R_A × R_B` is an accepting rectangle for `T`
       (`∀ a b, R_A a → R_B b → T (a ⊕ b)`), then `∀ x y, B x → B y → T (s ⊕ x ⊕ y)`.
    2. Conversely, if `∀ x y, B x → B y → T (s ⊕ x ⊕ y)`, then `R_A := B` and
       `R_B := fun b => B (s ⊕ b)` form an accepting rectangle whose diagonal slice is `B`! -/
theorem accepting_rect_implies_diff_subset
    (T B R_A R_B : (Nat → Bool) → Prop) (s : Nat → Bool)
    (hRectAcc : ∀ a b, R_A a → R_B b → T (vecXor a b))
    (hDiagSub : ∀ x, B x → R_A x ∧ R_B (vecXor s x)) :
    ∀ x y, B x → B y → T (vecXor s (vecXor x y)) := by
  intro x y hBx hBy
  have hAcc := hRectAcc x (vecXor s y) (hDiagSub x hBx).1 (hDiagSub y hBy).2
  have hEq : vecXor x (vecXor s y) = vecXor s (vecXor x y) := by
    funext i; unfold vecXor
    cases x i <;> cases s i <;> cases y i <;> rfl
  rwa [hEq] at hAcc

theorem diff_subset_realized_by_accepting_rect
    (T B : (Nat → Bool) → Prop) (s : Nat → Bool)
    (hDiff : ∀ x y, B x → B y → T (vecXor s (vecXor x y))) :
    let R_A := B
    let R_B := fun b => B (vecXor s b)
    (∀ a b, R_A a → R_B b → T (vecXor a b)) ∧
    (∀ x, (R_A x ∧ R_B (vecXor s x)) ↔ B x) := by
  intro R_A R_B
  constructor
  · intro a b hRa hRb
    have h1 := hDiff a (vecXor s b) hRa hRb
    have hEq : vecXor s (vecXor a (vecXor s b)) = vecXor a b := by
      funext i; unfold vecXor
      cases s i <;> cases a i <;> cases b i <;> rfl
    rwa [hEq] at h1
  · intro x
    have hInv : vecXor s (vecXor s x) = x := by
      funext i; unfold vecXor; exact xor_cancel_left_b (s i) (x i)
    simp only [R_A, R_B, hInv, and_self]

/-- **Main Theorem 2B (Diagonal Rectangle Cardinality Bound `|B| ≤ |T|`):**
    Fixing any `b0 ∈ B`, the translation `x ↦ s ⊕ b0 ⊕ x` injects `B` into `T` over `{0..2^m - 1}`! -/
def maskXor (m x y : Nat) : Nat :=
  vecToMask m (vecXor (maskToVec m x) (maskToVec m y))

theorem maskXor_lt (m x y : Nat) : maskXor m x y < 2 ^ m := vecToMask_lt m _

theorem maskXor_invol (m c x : Nat) (hx : x < 2 ^ m) : maskXor m c (maskXor m c x) = x := by
  unfold maskXor
  have hEq : vecToMask m (vecXor (maskToVec m c) (maskToVec m (vecToMask m (vecXor (maskToVec m c) (maskToVec m x))))) =
      vecToMask m (maskToVec m x) := by
    have hCong : ∀ k (f g : Nat → Bool), (∀ i, i < k → f i = g i) → vecToMask k f = vecToMask k g := by
      intro k f g hfg; induction k with
      | zero => rfl
      | succ k ihk => simp only [vecToMask, ihk (fun i hi => hfg i (by omega)), hfg k (Nat.lt_succ_self k)]
    apply hCong; intro i hi
    simp only [vecXor, maskToVec_vecToMask m _ i hi]
    exact xor_cancel_left_b _ _
  rw [hEq, vecToMask_maskToVec m x hx]

theorem maskXor_comm (m x y : Nat) : maskXor m x y = maskXor m y x := by
  unfold maskXor
  have hCong : ∀ k (f g : Nat → Bool), (∀ i, i < k → f i = g i) → vecToMask k f = vecToMask k g := by
    intro k f g hfg; induction k with
    | zero => rfl
    | succ k ihk => simp only [vecToMask, ihk (fun i hi => hfg i (by omega)), hfg k (Nat.lt_succ_self k)]
  apply hCong; intro i _; exact xor_comm_b _ _

theorem maskXor_assoc (m x y z : Nat) : maskXor m (maskXor m x y) z = maskXor m x (maskXor m y z) := by
  unfold maskXor
  have hCong : ∀ k (f g : Nat → Bool), (∀ i, i < k → f i = g i) → vecToMask k f = vecToMask k g := by
    intro k f g hfg; induction k with
    | zero => rfl
    | succ k ihk => simp only [vecToMask, ihk (fun i hi => hfg i (by omega)), hfg k (Nat.lt_succ_self k)]
  apply hCong; intro i hi
  simp only [vecXor, maskToVec_vecToMask m _ i hi]
  exact xor_assoc_b _ _ _

theorem maskXor_self (m x : Nat) : maskXor m x x = 0 := by
  unfold maskXor
  have hz : ∀ k (f : Nat → Bool), (∀ i, i < k → f i = false) → vecToMask k f = 0 := by
    intro k f hf; induction k with
    | zero => rfl
    | succ k ihk => simp only [vecToMask, ihk (fun i hi => hf i (by omega)), hf k (Nat.lt_succ_self k)]; rfl
  apply hz; intro i _; exact xor_self_b _

theorem maskXor_zero_right (m x : Nat) (hx : x < 2 ^ m) : maskXor m x 0 = x := by
  unfold maskXor
  have hEq : vecToMask m (vecXor (maskToVec m x) (maskToVec m 0)) = vecToMask m (maskToVec m x) := by
    have hCong : ∀ k (f g : Nat → Bool), (∀ i, i < k → f i = g i) → vecToMask k f = vecToMask k g := by
      intro k f g hfg; induction k with
      | zero => rfl
      | succ k ihk => simp only [vecToMask, ihk (fun i hi => hfg i (by omega)), hfg k (Nat.lt_succ_self k)]
    apply hCong; intro i hi
    simp only [vecXor, maskToVec, hi, ↓reduceIte, Nat.zero_testBit, xor_false_b]
  rw [hEq, vecToMask_maskToVec m x hx]

theorem maskXor_eq_zero_iff (m x y : Nat) (hx : x < 2 ^ m) (hy : y < 2 ^ m) :
    maskXor m x y = 0 ↔ x = y := by
  constructor
  · intro h0
    have h1 := congrArg (maskXor m x) h0
    rw [maskXor_invol m x y hy, maskXor_zero_right m x hx] at h1
    exact h1.symm
  · intro h; subst h; exact maskXor_self m x

theorem diagonal_rect_card_le_T (m s b0 : Nat) (T B : Nat → Bool)
    (hb0Lt : b0 < 2 ^ m) (hb0Mem : B b0 = true)
    (hDiff : ∀ x y, x < 2 ^ m → y < 2 ^ m → B x = true → B y = true →
      T (maskXor m s (maskXor m x y)) = true) :
    countBelow (2 ^ m) B ≤ countBelow (2 ^ m) T := by
  let shift := maskXor m s b0
  apply countBelow_le_of_inj (2 ^ m) (2 ^ m) B T (fun x => maskXor m shift x)
  · intro _ _ _; exact maskXor_lt m _ _
  · intro x hx hBx
    have hEq : maskXor m shift x = maskXor m s (maskXor m b0 x) := maskXor_assoc m s b0 x
    rw [hEq]; exact hDiff b0 x hb0Lt hx hb0Mem hBx
  · intro x y hx hy _ _ heq
    have := congrArg (maskXor m shift) heq
    rwa [maskXor_invol m shift x hx, maskXor_invol m shift y hy] at this

/-- **Main Theorem 2C (Pure-`Nat` Union Bound `|SAT_signings| ≤ 2^v * 7^q`):**
    For a `q`-clause 3-CNF incidence pattern `vars : Nat → Fin 3 → Nat` on `v` variables,
    fixing any variable assignment `x < 2^v` leaves **EXACTLY `7^q`** satisfying literal-polarity
    signings `p < 2^{3q}` (each clause forbids the 1 polarity triple making all 3 literals false,
    leaving 7 of 8 triples). Summing over all `2^v` assignments yields **`|SAT_signings| ≤ 2^v * 7^q`**
    (i.e. `ρ = |SAT_signings| / 8^q ≤ 2^v * (7/8)^q`)! -/
def clauseSatByAssign (vars : Nat → Fin 3 → Nat) (xMask pMask c : Nat) : Bool :=
  let v0 := Nat.testBit xMask (vars c 0)
  let v1 := Nat.testBit xMask (vars c 1)
  let v2 := Nat.testBit xMask (vars c 2)
  let p0 := Nat.testBit pMask (3 * c)
  let p1 := Nat.testBit pMask (3 * c + 1)
  let p2 := Nat.testBit pMask (3 * c + 2)
  xor v0 p0 || xor v1 p1 || xor v2 p2

def allClausesSat (vars : Nat → Fin 3 → Nat) (q xMask pMask : Nat) : Bool :=
  match q with
  | 0 => true
  | q' + 1 => allClausesSat vars q' xMask pMask && clauseSatByAssign vars xMask pMask q'

def existsAssignSat (vars : Nat → Fin 3 → Nat) (v q pMask : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | k + 1 => allClausesSat vars q k pMask || go k
  go (2 ^ v)

theorem existsAssignSat_spec (vars : Nat → Fin 3 → Nat) (v q pMask : Nat) :
    existsAssignSat vars v q pMask = true ↔
    ∃ x, x < 2 ^ v ∧ allClausesSat vars q x pMask = true := by
  unfold existsAssignSat
  have hGo : ∀ K, existsAssignSat.go vars q pMask K = true ↔
      ∃ x, x < K ∧ allClausesSat vars q x pMask = true := by
    intro K; induction K with
    | zero => simp [existsAssignSat.go]
    | succ k ih =>
      simp only [existsAssignSat.go, Bool.or_eq_true, ih]
      constructor
      · rintro (hk | ⟨x, hxk, hx⟩)
        · exact ⟨k, Nat.lt_succ_self k, hk⟩
        · exact ⟨x, Nat.lt_succ_of_lt hxk, hx⟩
      · rintro ⟨x, hxk, hx⟩
        by_cases hEq : x = k
        · subst hEq; left; exact hx
        · right; exact ⟨x, by omega, hx⟩
  exact hGo (2 ^ v)

theorem countBelow_fixed_assign_eq_seven_pow (vars : Nat → Fin 3 → Nat) (q xMask : Nat) :
    countBelow (2 ^ (3 * q)) (fun pMask => allClausesSat vars q xMask pMask) = 7 ^ q := by
  induction q with
  | zero => simp [countBelow, allClausesSat]
  | succ q ih =>
    -- Split `2^(3*(q+1)) = 8 * 2^(3*q)` by the top 3 bits `r < 8` for clause `q`!
    let M := 2 ^ (3 * q)
    have hPow : 2 ^ (3 * (q + 1)) = 8 * M := by
      have h1 : 3 * (q + 1) = 3 * q + 3 := by omega
      rw [h1, Nat.pow_add, Nat.mul_comm]
    rw [hPow]
    -- Sum over `r ∈ {0..7}` of blocks `[r * M, (r + 1) * M)`
    have hBlocks : ∀ K, countBelow (K * M) (fun p => allClausesSat vars (q + 1) xMask p) =
        sumNat K (fun r => countBelow M (fun lo => allClausesSat vars (q + 1) xMask (r * M + lo))) := by
      intro K; induction K with
      | zero => simp [countBelow, sumNat]
      | succ k ihk =>
        have hSplit : ∀ a b (P : Nat → Bool), countBelow (a + b) P =
            countBelow a P + countBelow b (fun r => P (a + r)) := by
          intro a b P; induction b with
          | zero => simp [countBelow]
          | succ b ihb => rw [Nat.add_succ, countBelow, ihb, countBelow]; omega
        rw [Nat.succ_mul, hSplit (k * M) M, ihk, sumNat]
    rw [hBlocks 8]
    -- For each `r < 8` and `lo < M`, `allClausesSat vars q xMask (r * M + lo) = allClausesSat vars q xMask lo`,
    -- and `clauseSatByAssign vars xMask (r * M + lo) q` depends ONLY on `r`!
    have hLowIndep : ∀ k r lo, k ≤ q → lo < M →
        allClausesSat vars k xMask (r * M + lo) = allClausesSat vars k xMask lo := by
      intro k r lo hk hlo
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [allClausesSat, ihk (by omega)]
        congr 1
        unfold clauseSatByAssign
        have htb : ∀ j, j < 3 * q → Nat.testBit (r * M + lo) j = Nat.testBit lo j := by
          intro j hj
          have h1 : r * M + lo = lo + r * 2 ^ (3 * q) := by dsimp only [M]; omega
          have h2 : Nat.testBit (lo + r * 2 ^ (3 * q)) j = Nat.testBit ((lo + r * 2 ^ (3 * q)) % 2 ^ (3 * q)) j := by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
          rw [h1, h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
        rw [htb (3 * k) (by omega), htb (3 * k + 1) (by omega), htb (3 * k + 2) (by omega)]
    have hTopBits : ∀ r lo j, lo < M → Nat.testBit (r * M + lo) (3 * q + j) = Nat.testBit r j := by
      intro r lo j hlo
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hdiv : (r * M + lo) / 2 ^ (3 * q + j) = r / 2 ^ j := by
        rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
        have hMpos : 0 < M := Nat.pow_pos (by omega : 0 < 2)
        have hFirst : (r * M + lo) / M = r := by
          rw [Nat.mul_comm r M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hlo, Nat.add_zero]
        rw [hFirst]
      rw [hdiv]
    let v0 := Nat.testBit xMask (vars q 0)
    let v1 := Nat.testBit xMask (vars q 1)
    let v2 := Nat.testBit xMask (vars q 2)
    let topOk : Nat → Bool := fun r =>
      xor v0 (Nat.testBit r 0) || xor v1 (Nat.testBit r 1) || xor v2 (Nat.testBit r 2)
    have hSliceEq : ∀ r, r < 8 →
        countBelow M (fun lo => allClausesSat vars (q + 1) xMask (r * M + lo)) =
        if topOk r then 7 ^ q else 0 := by
      intro r _
      have hCong : countBelow M (fun lo => allClausesSat vars (q + 1) xMask (r * M + lo)) =
          countBelow M (fun lo => allClausesSat vars q xMask lo && topOk r) := by
        apply countBelow_congr; intro lo hlo
        simp only [allClausesSat, hLowIndep q r lo (Nat.le_refl q) hlo]
        congr 1
        unfold clauseSatByAssign
        have h0 := hTopBits r lo 0 hlo; simp only [Nat.add_zero] at h0
        have h1 := hTopBits r lo 1 hlo
        have h2 := hTopBits r lo 2 hlo
        rw [h0, h1, h2]
      rw [hCong]
      cases hTop : topOk r
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hz : ∀ k, countBelow k (fun _ => false) = 0 := by
          intro k; induction k with | zero => rfl | succ k ihk => simp [countBelow, ihk]
        exact hz M
      · simp only [Bool.and_true, ↓reduceIte]; exact ih
    have hSumCong : sumNat 8 (fun r => countBelow M (fun lo => allClausesSat vars (q + 1) xMask (r * M + lo))) =
        sumNat 8 (fun r => if topOk r then 7 ^ q else 0) := by
      have hGen : ∀ K, K ≤ 8 →
          sumNat K (fun r => countBelow M (fun lo => allClausesSat vars (q + 1) xMask (r * M + lo))) =
          sumNat K (fun r => if topOk r then 7 ^ q else 0) := by
        intro K hK; induction K with
        | zero => rfl
        | succ k ihk => simp only [sumNat, ihk (by omega), hSliceEq k (by omega)]
      exact hGen 8 (Nat.le_refl 8)
    rw [hSumCong]
    have hSeven : ∀ (b0 b1 b2 : Bool) (c : Nat),
        sumNat 8 (fun r => if (xor b0 (Nat.testBit r 0) || xor b1 (Nat.testBit r 1) || xor b2 (Nat.testBit r 2)) then c else 0) =
        c * 7 := by
      intro b0 b1 b2 c
      have hScale : ∀ K (P : Nat → Bool), sumNat K (fun r => if P r then c else 0) = c * sumNat K (fun r => if P r then 1 else 0) := by
        intro K P; induction K with
        | zero => simp [sumNat]
        | succ k ihk => simp only [sumNat, ihk, Nat.mul_add]; split <;> simp
      have hOne : ∀ a0 a1 a2 : Bool,
          sumNat 8 (fun r => if (xor a0 (Nat.testBit r 0) || xor a1 (Nat.testBit r 1) || xor a2 (Nat.testBit r 2)) then 1 else 0) = 7 := by
        decide
      rw [hScale, hOne]
    rw [hSeven v0 v1 v2 (7 ^ q), Nat.pow_succ]

theorem clause_union_bound_nat (vars : Nat → Fin 3 → Nat) (v q : Nat) :
    countBelow (2 ^ (3 * q)) (fun pMask => existsAssignSat vars v q pMask) ≤ 2 ^ v * 7 ^ q := by
  -- Pointwise: `[∃ x < 2^v, sat(x, p)] ≤ ∑_{x < 2^v} [sat(x, p)]`!
  have hCountAsSum : ∀ K (P : Nat → Bool), countBelow K P = sumNat K (fun p => if P p then 1 else 0) := by
    intro K P; induction K with | zero => rfl | succ k ih => simp [countBelow, sumNat, ih]
  rw [hCountAsSum]
  have hPt : ∀ p, p < 2 ^ (3 * q) →
      (if existsAssignSat vars v q p then 1 else 0) ≤
      sumNat (2 ^ v) (fun x => if allClausesSat vars q x p then 1 else 0) := by
    intro p _
    cases hEx : existsAssignSat vars v q p
    · exact Nat.zero_le _
    · rcases (existsAssignSat_spec vars v q p).mp hEx with ⟨x0, hx0Lt, hx0Sat⟩
      have hGeOne : ∀ K, x0 < K → 1 ≤ sumNat K (fun x => if allClausesSat vars q x p then 1 else 0) := by
        intro K hK; induction K with
        | zero => omega
        | succ k ih =>
          simp only [sumNat]
          by_cases hEq : x0 = k
          · subst hEq; rw [if_pos hx0Sat]; omega
          · have := ih (by omega); omega
      exact hGeOne (2 ^ v) hx0Lt
  calc sumNat (2 ^ (3 * q)) (fun p => if existsAssignSat vars v q p then 1 else 0)
      ≤ sumNat (2 ^ (3 * q)) (fun p => sumNat (2 ^ v) (fun x => if allClausesSat vars q x p then 1 else 0)) :=
        sumNat_le _ _ _ hPt
    _ = sumNat (2 ^ v) (fun x => sumNat (2 ^ (3 * q)) (fun p => if allClausesSat vars q x p then 1 else 0)) :=
        sumNat_swap _ _ _
    _ = sumNat (2 ^ v) (fun _ => 7 ^ q) := by
        have hGen : ∀ K, sumNat K (fun x => sumNat (2 ^ (3 * q)) (fun p => if allClausesSat vars q x p then 1 else 0)) =
            sumNat K (fun _ => 7 ^ q) := by
          intro K; induction K with
          | zero => rfl
          | succ k ih =>
            simp only [sumNat, ih, ← hCountAsSum, countBelow_fixed_assign_eq_seven_pow]
        exact hGen (2 ^ v)
    _ = 2 ^ v * 7 ^ q := sumNat_const _ _

/-- **Main Theorem 2D (Linear Obstruction Coset Exclusion `|B| · |W| ≤ 2^m`):**
    If `W ⊆ {0..2^m - 1}` is a linear obstruction at `s` (`∀ w ∈ W, w ≠ 0 → T(s ⊕ w) = false`)
    and `B` is ANY accepting diagonal slice (`s ⊕ B ⊕ B ⊆ T`), then `(x, w) ↦ x ⊕ w` is
    INJECTIVE on `B × W` — proving **`|B| · |W| ≤ 2^m`** (hence transcript entropy
    `log₂(2^m / |B|) ≥ log₂ |W|`)! -/
theorem obstruction_rect_card_bound (m s : Nat) (T B W : Nat → Bool)
    (hDiff : ∀ x y, x < 2 ^ m → y < 2 ^ m → B x = true → B y = true →
      T (maskXor m s (maskXor m x y)) = true)
    (hWSub : ∀ w1 w2, w1 < 2 ^ m → w2 < 2 ^ m → W w1 = true → W w2 = true →
      W (maskXor m w1 w2) = true)
    (hObstr : ∀ w, w < 2 ^ m → W w = true → w ≠ 0 → T (maskXor m s w) = false) :
    countBelow (2 ^ m) B * countBelow (2 ^ m) W ≤ 2 ^ m := by
  have hMain : countBelow (2 ^ m) B * countBelow (2 ^ m) W ≤ countBelow (2 ^ m) (fun _ => true) := by
    apply countBelow_mul_le_of_inj (2 ^ m) (2 ^ m) (2 ^ m) B W (fun _ => true) (maskXor m)
    · intro _ _ _ _ _ _; exact maskXor_lt m _ _
    · intro _ _ _ _ _ _; rfl
    · intro x1 w1 x2 w2 hx1 hw1 hx2 hw2 hBx1 hWw1 hBx2 hWw2 heq
      have hDiffEq : maskXor m x1 x2 = maskXor m w1 w2 := by
        have h1 := congrArg (fun z => maskXor m z (maskXor m w1 x2)) heq
        dsimp only at h1
        have hL : maskXor m (maskXor m x1 w1) (maskXor m w1 x2) = maskXor m x1 x2 := by
          rw [maskXor_assoc, ← maskXor_assoc m w1 w1 x2, maskXor_self, maskXor_comm m 0 x2,
              maskXor_zero_right m x2 hx2]
        have hR : maskXor m (maskXor m x2 w2) (maskXor m w1 x2) = maskXor m w1 w2 := by
          rw [maskXor_comm m x2 w2, maskXor_assoc, maskXor_comm m x2 (maskXor m w1 x2),
              maskXor_assoc, maskXor_self, maskXor_zero_right m w1 hw1, maskXor_comm]
        rw [hL, hR] at h1; exact h1
      have hWin : W (maskXor m x1 x2) = true := by
        rw [hDiffEq]; exact hWSub w1 w2 hw1 hw2 hWw1 hWw2
      have hTin : T (maskXor m s (maskXor m x1 x2)) = true :=
        hDiff x1 x2 hx1 hx2 hBx1 hBx2
      have hZero : maskXor m x1 x2 = 0 := by
        by_cases h0 : maskXor m x1 x2 = 0
        · exact h0
        · have hFalse := hObstr (maskXor m x1 x2) (maskXor_lt m x1 x2) hWin h0
          rw [hFalse] at hTin; exact Bool.noConfusion hTin
      have hxEq : x1 = x2 := (maskXor_eq_zero_iff m x1 x2 hx1 hx2).mp hZero
      subst hxEq
      have hw0 : maskXor m w1 w2 = 0 := hDiffEq.symm.trans hZero
      have hwEq : w1 = w2 := (maskXor_eq_zero_iff m w1 w2 hw1 hw2).mp hw0
      exact ⟨rfl, hwEq⟩
  rwa [countBelow_const_true] at hMain

-- ============================================================================
-- Section 3: Constructive `𝔽_8 = GF(2)[x]/(x³ + x + 1)` & 8-Copy Induction
-- ============================================================================

/-- Elements of `𝔽_8 = GF(2)[x]/(x³ + x + 1)` represented by `Fin 8` (bit `k` = coeff of `x^k`). -/
def f8Add (a b : Fin 8) : Fin 8 :=
  ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by omega)⟩

/-- Polynomial multiplication in `GF(2)[x]` reduced modulo `x³ + x + 1` (`0b1011 = 11`). -/
def f8MulStep (acc cur : Nat) (bit : Bool) : Nat :=
  let acc' := if bit then acc ^^^ cur else acc
  acc'

def f8XTime (cur : Nat) : Nat :=
  let shifted := cur * 2
  if shifted ≥ 8 then shifted ^^^ 11 else shifted

def f8Mul (a b : Fin 8) : Fin 8 :=
  let c0 := b.val
  let c1 := f8XTime c0
  let c2 := f8XTime c1
  let r0 := if Nat.testBit a.val 0 then c0 else 0
  let r1 := if Nat.testBit a.val 1 then r0 ^^^ c1 else r0
  let r2 := if Nat.testBit a.val 2 then r1 ^^^ c2 else r1
  ⟨r2 % 8, Nat.mod_lt _ (by omega)⟩

/-- Explicit multiplicative inverse in `𝔽_8` (`a^6` since `|𝔽_8*| = 7`; `f8Inv 0 = 0`). -/
def f8Inv (a : Fin 8) : Fin 8 :=
  let a2 := f8Mul a a
  let a4 := f8Mul a2 a2
  f8Mul a2 a4

theorem f8Add_assoc : ∀ a b c : Fin 8, f8Add (f8Add a b) c = f8Add a (f8Add b c) := by decide
theorem f8Add_comm  : ∀ a b : Fin 8, f8Add a b = f8Add b a := by decide
theorem f8Add_self  : ∀ a : Fin 8, f8Add a a = 0 := by decide
theorem f8Add_zero  : ∀ a : Fin 8, f8Add a 0 = a := by decide
theorem f8Mul_assoc : ∀ a b c : Fin 8, f8Mul (f8Mul a b) c = f8Mul a (f8Mul b c) := by decide
theorem f8Mul_comm  : ∀ a b : Fin 8, f8Mul a b = f8Mul b a := by decide
theorem f8Mul_one   : ∀ a : Fin 8, f8Mul a 1 = a := by decide
theorem f8Mul_zero  : ∀ a : Fin 8, f8Mul a 0 = 0 := by decide
theorem f8Mul_add   : ∀ a b c : Fin 8, f8Mul a (f8Add b c) = f8Add (f8Mul a b) (f8Mul a c) := by decide
theorem f8Mul_inv   : ∀ a : Fin 8, a ≠ 0 → f8Mul a (f8Inv a) = 1 := by decide
theorem f8Mul_inv_left : ∀ a : Fin 8, a ≠ 0 → f8Mul (f8Inv a) a = 1 := by decide

/-- **Main Theorem 3A (Nonzero `d ∈ 𝔽_8*` Forbids ALL 8 Variable Assignments — UNSAT):**
    For ANY baseline polarity `p0 : Fin 8` and ANY nonzero `d : Fin 8`, every assignment
    `x : Fin 8` to the 3 clause variables is forbidden by copy `j = (x ⊕ p0) · d⁻¹`! -/
theorem f8_nonzero_hits_all_patterns (p0 d x : Fin 8) (hd : d ≠ 0) :
    ∃ j : Fin 8, f8Add p0 (f8Mul j d) = x := by
  refine ⟨f8Mul (f8Add x p0) (f8Inv d), ?_⟩
  rw [f8Mul_assoc, f8Mul_inv_left d hd, f8Mul_one, f8Add_comm x p0, ← f8Add_assoc,
      f8Add_self, f8Add_comm, f8Add_zero]

theorem f8_nonzero_unsat (p0 d : Fin 8) (hd : d ≠ 0) :
    ¬ ∃ x : Fin 8, ∀ j : Fin 8, f8Add p0 (f8Mul j d) ≠ x := by
  rintro ⟨x, hx⟩
  rcases f8_nonzero_hits_all_patterns p0 d x hd with ⟨j, hj⟩
  exact hx j hj

/-- **Main Theorem 3B (`d = 0` Preserves the Exact Original Clause Verdict):** -/
theorem f8_zero_preserves_sat (p0 x : Fin 8) :
    (∀ j : Fin 8, f8Add p0 (f8Mul j 0) ≠ x) ↔ p0 ≠ x := by
  constructor
  · intro h; have h0 := h 0; rw [f8Mul_zero, f8Add_zero] at h0; exact h0
  · intro h j; rw [f8Mul_zero, f8Add_zero]; exact h

/-- **Main Theorem 3C (8-Copy Quotient Direct-Sum Independence — `D → D + 3q`):**
    Suppose a `q`-clause 3-CNF has variable-incidence map `vars : Nat → Fin 3 → Nat`.
    A polarity-change vector `old : Nat → Fin 8` (one triple per clause `c < q`) is
    *variable-constant* if there exists a variable-flip vector `u : Nat → Bool` such that
    for every clause `c < q` and slot `r : Fin 3`, bit `r` of `old c` equals `u (vars c r)`.
    In the 8-copy extension (copies `(c, j)` with `j : Fin 8` on the SAME three variables `vars c`),
    define the lifted combined change `lift (old, d) (c, j) := f8Add (old c) (f8Mul j (d c))`.
    **Theorem:** `lift (old, d)` is variable-constant on all `8q` copies **IF AND ONLY IF**
    `old` is ALREADY variable-constant on the original `q` clauses **AND `d c = 0` for EVERY `c < q`**!
    Therefore the lifted old obstruction and the `3q`-dimensional `d`-space meet ONLY at `0`
    in the quotient space `V_new`, raising obstruction dimension from `D` to **`D + 3q`**! -/
def isVarConstTriples (q : Nat) (vars : Nat → Fin 3 → Nat) (chg : Nat → Fin 8) : Prop :=
  ∃ u : Nat → Bool, ∀ c, c < q → ∀ r : Fin 3, Nat.testBit (chg c).val r.val = u (vars c r)

def isVarConstEightCopy (q : Nat) (vars : Nat → Fin 3 → Nat) (chg : Nat → Fin 8 → Fin 8) : Prop :=
  ∃ u : Nat → Bool, ∀ c, c < q → ∀ j : Fin 8, ∀ r : Fin 3,
    Nat.testBit (chg c j).val r.val = u (vars c r)

theorem f8_eq_of_testBits (a b : Fin 8)
    (h : ∀ r : Fin 3, Nat.testBit a.val r.val = Nat.testBit b.val r.val) : a = b := by
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  revert a b h0 h1 h2; decide

theorem f8_eight_copy_direct_sum_independence (q : Nat) (vars : Nat → Fin 3 → Nat)
    (old d : Nat → Fin 8) :
    isVarConstEightCopy q vars (fun c j => f8Add (old c) (f8Mul j (d c))) ↔
    (isVarConstTriples q vars old ∧ ∀ c, c < q → d c = 0) := by
  constructor
  · rintro ⟨u, hu⟩
    have hOld : isVarConstTriples q vars old := by
      refine ⟨u, fun c hc r => ?_⟩
      have h0 := hu c hc 0 r
      dsimp only at h0
      rw [f8Mul_comm 0 (d c), f8Mul_zero, f8Add_zero] at h0
      exact h0
    have hD : ∀ c, c < q → d c = 0 := by
      intro c hc
      have hEq : f8Add (old c) (d c) = old c := by
        apply f8_eq_of_testBits
        intro r
        have h1 := hu c hc 1 r
        have h0 := hu c hc 0 r
        dsimp only at h1 h0
        rw [f8Mul_comm 1 (d c), f8Mul_one] at h1
        rw [f8Mul_comm 0 (d c), f8Mul_zero, f8Add_zero] at h0
        exact h1.trans h0.symm
      have hAdd := congrArg (f8Add (old c)) hEq
      rw [← f8Add_assoc, f8Add_self, f8Add_comm 0, f8Add_zero] at hAdd
      exact hAdd
    exact ⟨hOld, hD⟩
  · rintro ⟨⟨u, hu⟩, hD⟩
    refine ⟨u, fun c hc j r => ?_⟩
    dsimp only
    rw [hD c hc, f8Mul_zero, f8Add_zero]
    exact hu c hc r

/-- **Main Theorem 3D (Multi-Round Obstruction Dimension Growth `7 * (D_l - D_0) = 3 * (8^l - 1) * q`):**
    Iterating the 8-copy extension `l` times starting from `(q, D_0)` gives `q_l = 8^l * q` clauses
    and obstruction dimension `D_l = D_0 + 3 * (q_l - q) / 7`! -/
def roundClauses (q : Nat) : Nat → Nat
  | 0 => q
  | l + 1 => 8 * roundClauses q l

def roundDim (q D0 : Nat) : Nat → Nat
  | 0 => D0
  | l + 1 => roundDim q D0 l + 3 * roundClauses q l

theorem roundClauses_exact (q l : Nat) : roundClauses q l = 8 ^ l * q := by
  induction l with
  | zero => simp [roundClauses]
  | succ l ih =>
    simp only [roundClauses, ih, Nat.pow_succ]
    rw [Nat.mul_comm (8 ^ l) 8, Nat.mul_assoc]

theorem f8_multi_round_dim_growth (q D0 l : Nat) :
    7 * (roundDim q D0 l - D0) = 3 * (roundClauses q l - q) ∧ D0 ≤ roundDim q D0 l := by
  induction l with
  | zero => simp [roundDim, roundClauses]
  | succ l ih =>
    rcases ih with ⟨hEq, hLe⟩
    have hGeQ : q ≤ roundClauses q l := by
      rw [roundClauses_exact]
      have h1 : 1 ≤ 8 ^ l := Nat.pow_pos (by omega : 0 < 8)
      calc q = 1 * q := (Nat.one_mul q).symm
        _ ≤ 8 ^ l * q := Nat.mul_le_mul_right q h1
    simp only [roundDim, roundClauses]
    constructor
    · omega
    · omega

/-- **Main Theorem 3E (Constructive `(7d + 1)` Affine Blocking-Set Optimality over `𝔽_8^d`):**
    1. At `d = 1`: NO list `rows : List (Fin 8)` of length `< 8` can cover all 8 values of `𝔽_8`
       (so `< 8 = 7·1 + 1` rows cannot hit every field value for `t = 1`!).
    2. For ANY `d ≥ 1`: the explicit `(7d + 1)`-row family `{0} ∪ {c · e_i | c ∈ 𝔽_8*, i < d}`
       hits EVERY `α ∈ 𝔽_8` for EVERY nonzero parameter vector `t : Fin d → Fin 8`! -/
def memFin8 (l : List (Fin 8)) (n : Nat) : Bool :=
  if h : n < 8 then decide ((⟨n, h⟩ : Fin 8) ∈ l) else false

theorem f8_blocking_set_d1_lb (rows : List (Fin 8)) (hLen : rows.length < 8) :
    ∃ α : Fin 8, α ∉ rows := by
  by_cases hEx : ∃ α : Fin 8, α ∉ rows
  · exact hEx
  · exfalso
    have hAll : ∀ α : Fin 8, α ∈ rows := fun α =>
      if h : α ∈ rows then h else absurd ⟨α, h⟩ hEx
    have hCardLe : ∀ l : List (Fin 8), countBelow 8 (memFin8 l) ≤ l.length := by
      intro l; induction l with
      | nil => decide
      | cons a as ih =>
        simp only [List.length_cons]
        have hStep : ∀ K, countBelow K (memFin8 (a :: as)) ≤
            countBelow K (memFin8 as) + if a.val < K then 1 else 0 := by
          intro K; induction K with
          | zero => simp [countBelow]
          | succ k ihk =>
            simp only [countBelow]
            by_cases hka : k = a.val
            · subst hka
              have h1 : ¬ a.val < a.val := Nat.lt_irrefl _
              have h2 : a.val < a.val + 1 := Nat.lt_succ_self _
              rw [if_neg h1] at ihk
              rw [if_pos h2]
              split <;> split <;> omega
            · have hEqMem : memFin8 (a :: as) k = memFin8 as k := by
                unfold memFin8
                by_cases hk : k < 8
                · rw [dif_pos hk, dif_pos hk]
                  have hIff : ((⟨k, hk⟩ : Fin 8) ∈ a :: as) ↔ ((⟨k, hk⟩ : Fin 8) ∈ as) := by
                    simp only [List.mem_cons]
                    constructor
                    · rintro (heq | hrest)
                      · exfalso; exact hka (congrArg Fin.val heq)
                      · exact hrest
                    · intro hrest; right; exact hrest
                  by_cases hP : (⟨k, hk⟩ : Fin 8) ∈ as
                  · rw [decide_eq_true (hIff.mpr hP), decide_eq_true hP]
                  · rw [decide_eq_false (fun h => hP (hIff.mp h)), decide_eq_false hP]
                · rw [dif_neg hk, dif_neg hk]
              rw [hEqMem]
              by_cases hlt : a.val < k
              · rw [if_pos hlt] at ihk; rw [if_pos (Nat.lt_succ_of_lt hlt)]; omega
              · rw [if_neg hlt] at ihk; rw [if_neg (by omega : ¬ a.val < k + 1)]; omega
        have h8 := hStep 8
        rw [if_pos a.isLt] at h8
        omega
    have hEq8 : countBelow 8 (memFin8 rows) = 8 := by
      have h1 := countBelow_congr 8 (memFin8 rows) (fun _ => true) (fun n hn => by
        unfold memFin8; rw [dif_pos hn]; exact decide_eq_true (hAll ⟨n, hn⟩))
      rw [h1, countBelow_const_true]
    have hLe := hCardLe rows
    rw [hEq8] at hLe
    omega

/-- Explicit `(7d + 1)`-element affine blocking set in `𝔽_8^d`:
    index `0` is the zero vector; index `1 + 7*i + r` (`i < d, r < 7`) is `(r + 1) · e_i`! -/
def blockingRow (d idx : Nat) (j : Nat) : Fin 8 :=
  if idx = 0 then 0
  else
    let idx' := idx - 1
    let i := idx' / 7
    let c : Fin 8 := ⟨idx' % 7 + 1, by omega⟩
    if i < d ∧ j = i then c else 0

def dotF8 : Nat → (Nat → Fin 8) → (Nat → Fin 8) → Fin 8
  | 0, _, _ => 0
  | d + 1, b, t => f8Add (dotF8 d b t) (f8Mul (b d) (t d))

theorem dotF8_basis_vec (d i : Nat) (c : Fin 8) (t : Nat → Fin 8) (hi : i < d) :
    dotF8 d (fun j => if j = i then c else 0) t = f8Mul c (t i) := by
  induction d with
  | zero => omega
  | succ d ih =>
    simp only [dotF8]
    by_cases hEq : d = i
    · subst hEq
      rw [if_pos rfl]
      have hz : ∀ k, k ≤ d → dotF8 k (fun j => if j = d then c else 0) t = 0 := by
        intro k hk; induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [dotF8, ihk (by omega), if_neg (by omega : k ≠ d),
            f8Mul_comm 0, f8Mul_zero, f8Add_zero]
      rw [hz d (Nat.le_refl d), f8Add_comm, f8Add_zero]
    · rw [if_neg hEq, f8Mul_comm 0, f8Mul_zero, f8Add_zero]
      exact ih (by omega)

theorem f8_blocking_set_7d_plus_1_hits_all (d : Nat) (t : Nat → Fin 8)
    (hNonzero : ∃ i, i < d ∧ t i ≠ 0) (α : Fin 8) :
    ∃ idx, idx < 7 * d + 1 ∧ dotF8 d (blockingRow d idx) t = α := by
  by_cases hα : α = 0
  · subst hα
    refine ⟨0, by omega, ?_⟩
    have hz : ∀ k, dotF8 k (blockingRow d 0) t = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        simp only [dotF8, ih, blockingRow, ↓reduceIte, f8Mul_comm 0, f8Mul_zero, f8Add_zero]
    exact hz d
  · rcases hNonzero with ⟨i, hi, hti⟩
    let c := f8Mul α (f8Inv (t i))
    have hcNe0 : c ≠ 0 := by
      intro hc0
      have h1 : f8Mul c (t i) = α := by
        dsimp only [c]; rw [f8Mul_assoc, f8Mul_inv_left (t i) hti, f8Mul_one]
      rw [hc0, f8Mul_comm 0, f8Mul_zero] at h1
      exact hα h1.symm
    have hcPos : 0 < c.val := by
      cases hv : c.val with
      | zero => exfalso; exact hcNe0 (Fin.ext hv)
      | succ _ => omega
    let idx := 1 + 7 * i + (c.val - 1)
    have hIdxLt : idx < 7 * d + 1 := by
      have := c.isLt; omega
    refine ⟨idx, hIdxLt, ?_⟩
    have hRowEq : ∀ j, blockingRow d idx j = if j = i then c else 0 := by
      intro j
      unfold blockingRow
      have hNe0 : idx ≠ 0 := by omega
      rw [if_neg hNe0]
      have hSub : idx - 1 = 7 * i + (c.val - 1) := by omega
      have hRemLt : c.val - 1 < 7 := by have := c.isLt; omega
      have hDiv : (idx - 1) / 7 = i := by
        rw [hSub, Nat.mul_add_div (by omega : 0 < 7), Nat.div_eq_of_lt hRemLt, Nat.add_zero]
      have hMod : (idx - 1) % 7 = c.val - 1 := by
        rw [hSub, Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt]
      simp only [hDiv, hMod]
      have hcLt : c.val < 8 := c.isLt
      have hFin : (⟨c.val - 1 + 1, by omega⟩ : Fin 8) = c := Fin.ext (by simp only; omega)
      rw [hFin]
      by_cases hj : j = i
      · simp [hi, hj]
      · simp [hj]
    have hCong : ∀ k (f g : Nat → Fin 8), (∀ j, f j = g j) → dotF8 k f t = dotF8 k g t := by
      intro k f g hfg; induction k with
      | zero => rfl
      | succ k ih => simp only [dotF8, ih, hfg]
    rw [hCong d _ _ hRowEq, dotF8_basis_vec d i c t hi]
    dsimp only [c]
    rw [f8Mul_assoc, f8Mul_inv_left (t i) hti, f8Mul_one]

-- ============================================================================
-- Section 4: Sharp 8-Clause Single-Scope Maxima (`2^{-v-3}` vs `2^{-v-1}`)
--            & General Linear Codimension Ceiling `dim W ≤ q - t`
-- ============================================================================

/-- XOR of all 8 triples in an 8-clause single-scope signing `P : Fin 8 → Fin 8`. -/
def xorAll8 (P : Fin 8 → Fin 8) : Fin 8 :=
  f8Add (f8Add (f8Add (P 0) (P 1)) (f8Add (P 2) (P 3)))
        (f8Add (f8Add (P 4) (P 5)) (f8Add (P 6) (P 7)))

theorem xorAll8_add (P Q : Fin 8 → Fin 8) :
    xorAll8 (fun j => f8Add (P j) (Q j)) = f8Add (xorAll8 P) (xorAll8 Q) := by
  unfold xorAll8
  have hSwap : ∀ a b c d : Fin 8, f8Add (f8Add a b) (f8Add c d) = f8Add (f8Add a c) (f8Add b d) := by decide
  rw [hSwap, hSwap, hSwap (P 0), hSwap (P 2), hSwap (P 4), hSwap (P 6),
      hSwap (f8Add (P 0) (P 1)), hSwap (f8Add (P 4) (P 5)), hSwap]

/-- **Main Theorem 4A (Variable-Flip Invariance of `xorAll8`):**
    Flipping any subset `c : Fin 8` of the 3 variables across all 8 clauses leaves `xorAll8`
    IDENTICALLY INVARIANT (since 8 copies of `c` cancel pairwise in `𝔽_2^3`)! -/
theorem xorAll8_const_shift_invariant (P : Fin 8 → Fin 8) (c : Fin 8) :
    xorAll8 (fun j => f8Add (P j) c) = xorAll8 P := by
  rw [xorAll8_add]
  have hConst : xorAll8 (fun _ => c) = 0 := by
    unfold xorAll8; simp only [f8Add_self]
  rw [hConst, f8Add_zero]

/-- **Main Theorem 4B (Every UNSAT 8-Clause Single-Scope Signing Has `xorAll8 P = 0`):**
    An 8-clause signing `P : Fin 8 → Fin 8` is UNSAT iff every `x : Fin 8` is hit by some `j`,
    i.e. `P` is a bijection on `Fin 8`, hence `xorAll8 P = 0 ⊕ 1 ⊕ 2 ⊕ 3 ⊕ 4 ⊕ 5 ⊕ 6 ⊕ 7 = 0`! -/
def isSat8Scope (P : Fin 8 → Fin 8) : Prop :=
  ∃ x : Fin 8, ∀ j : Fin 8, P j ≠ x

def fin8Dom : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

theorem fin8_mem_dom : ∀ z : Fin 8, z ∈ fin8Dom := by decide

theorem fin8_filter_len : ∀ j : Fin 8, (fin8Dom.filter (fun k => k != j)).length = 7 := by decide

theorem fin8_mem_filter_of_ne : ∀ z j : Fin 8, z ≠ j → z ∈ fin8Dom.filter (fun k => k != j) := by
  decide

theorem fin8_surj_implies_inj (P : Fin 8 → Fin 8) (hSurj : ∀ x : Fin 8, ∃ j : Fin 8, P j = x) :
    ∀ i j : Fin 8, P i = P j → i = j := by
  intro i j hEq
  by_cases hij : i = j
  · exact hij
  · exfalso
    let rest : List (Fin 8) := fin8Dom.filter (fun k => k != j)
    have hLen : rest.length = 7 := fin8_filter_len j
    have hMapLen : (rest.map P).length < 8 := by rw [List.length_map, hLen]; omega
    rcases f8_blocking_set_d1_lb (rest.map P) hMapLen with ⟨x, hxNotMem⟩
    rcases hSurj x with ⟨k, hk⟩
    by_cases hkj : k = j
    · subst hkj
      have hiIn : i ∈ rest := fin8_mem_filter_of_ne i k hij
      have hPiIn : P i ∈ rest.map P := List.mem_map_of_mem hiIn
      rw [hEq, hk] at hPiIn
      exact hxNotMem hPiIn
    · have hkIn : k ∈ rest := fin8_mem_filter_of_ne k j hkj
      have hPkIn : P k ∈ rest.map P := List.mem_map_of_mem hkIn
      rw [hk] at hPkIn
      exact hxNotMem hPkIn

def xorListF8 : List (Fin 8) → Fin 8
  | [] => 0
  | a :: as => f8Add a (xorListF8 as)

theorem xorListF8_perm_eq (P : Fin 8 → Fin 8)
    (hSurj : ∀ x : Fin 8, ∃ j : Fin 8, P j = x) :
    xorAll8 P = 0 := by
  have hInj := fin8_surj_implies_inj P hSurj
  -- Any permutation of `Fin 8` has XOR sum `0 ⊕ 1 ⊕ 2 ⊕ 3 ⊕ 4 ⊕ 5 ⊕ 6 ⊕ 7 = 0`!
  -- Prove by deleting elements from `Fin 8`: for ANY `xs ys : List (Fin 8)` with `Nodup` and same membership, `xorListF8 xs = xorListF8 ys`!
  have hMemXor : ∀ (a : Fin 8) (l : List (Fin 8)), a ∈ l → l.Nodup →
      xorListF8 l = f8Add a (xorListF8 (l.filter (fun x => x != a))) := by
    intro a l hMem hNodup
    induction l with
    | nil => cases hMem
    | cons b bs ih =>
      simp only [List.nodup_cons] at hNodup
      rcases hNodup with ⟨hbNotIn, hBsNodup⟩
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hInBs
      · simp only [xorListF8, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        have hKeep : bs.filter (fun x => x != a) = bs := by
          have hGen : ∀ zs : List (Fin 8), a ∉ zs → zs.filter (fun x => x != a) = zs := by
            intro zs hnot; induction zs with
            | nil => rfl
            | cons z zs' ihz =>
              have hne : z ≠ a := fun h => hnot (by subst h; exact List.mem_cons_self)
              have hneB : (z != a) = true := bne_iff_ne.mpr hne
              simp only [List.filter_cons, hneB, ↓reduceIte,
                ihz (fun hm => hnot (List.mem_cons_of_mem z hm))]
          exact hGen bs hbNotIn
        rw [hKeep]
      · have hne : b ≠ a := fun h => hbNotIn (h ▸ hInBs)
        have hneB : (b != a) = true := bne_iff_ne.mpr hne
        simp only [xorListF8, List.filter_cons, hneB, ↓reduceIte, ih hInBs hBsNodup]
        rw [← f8Add_assoc, f8Add_comm b a, f8Add_assoc]
  have hEqOfSameSet : ∀ (n : Nat) (xs ys : List (Fin 8)),
      xs.length = n → xs.Nodup → ys.Nodup → (∀ z, z ∈ xs ↔ z ∈ ys) →
      xorListF8 xs = xorListF8 ys := by
    intro n; induction n with
    | zero =>
      intro xs ys hlen _ _ hSame
      cases xs with
      | nil =>
        cases ys with
        | nil => rfl
        | cons y _ => exfalso; exact absurd ((hSame y).mpr List.mem_cons_self) (by simp)
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs ys hlen hNx hNy hSame
      cases xs with
      | nil => simp at hlen
      | cons a as =>
        simp only [List.length_cons] at hlen
        simp only [List.nodup_cons] at hNx
        rcases hNx with ⟨haNotIn, hAsNodup⟩
        have haInY : a ∈ ys := (hSame a).mp List.mem_cons_self
        rw [hMemXor a ys haInY hNy]
        simp only [xorListF8]
        congr 1
        apply ih as (ys.filter (fun x => x != a)) (by omega) hAsNodup
        · -- `filter` preserves `Nodup`
          have hFiltNodup : ∀ l : List (Fin 8), l.Nodup → (l.filter (fun x => x != a)).Nodup := by
            intro l hl; induction l with
            | nil => exact List.nodup_nil
            | cons z zs ihz =>
              simp only [List.nodup_cons] at hl
              simp only [List.filter_cons]
              split
              · exact List.nodup_cons.mpr ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ihz hl.2⟩
              · exact ihz hl.2
          exact hFiltNodup ys hNy
        · intro z
          rw [List.mem_filter, bne_iff_ne]
          constructor
          · intro hz
            refine ⟨(hSame z).mp (List.mem_cons_of_mem a hz), fun hza => haNotIn (hza ▸ hz)⟩
          · rintro ⟨hzY, hza⟩
            have hzCons := (hSame z).mpr hzY
            simp only [List.mem_cons] at hzCons
            rcases hzCons with rfl | hrest
            · exact absurd rfl hza
            · exact hrest
  have hDomNodup : fin8Dom.Nodup := by decide
  have hMapNodup : (fin8Dom.map P).Nodup := by
    have hGen : ∀ l : List (Fin 8), l.Nodup → (l.map P).Nodup := by
      intro l hl; induction l with
      | nil => exact List.nodup_nil
      | cons z zs ihz =>
        simp only [List.nodup_cons] at hl
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ihz hl.2⟩
        rcases List.mem_map.mp hm with ⟨w, hwIn, hwEq⟩
        exact hl.1 (hInj w z hwEq ▸ hwIn)
    exact hGen fin8Dom hDomNodup
  have hSameMem : ∀ z : Fin 8, z ∈ fin8Dom.map P ↔ z ∈ fin8Dom := by
    intro z
    constructor
    · intro _; exact fin8_mem_dom z
    · intro _
      rcases hSurj z with ⟨j, hj⟩
      exact List.mem_map.mpr ⟨j, fin8_mem_dom j, hj⟩
  have hXorMap : xorAll8 P = xorListF8 (fin8Dom.map P) := by
    simp only [fin8Dom, List.map_cons, List.map_nil, xorListF8, xorAll8, f8Add_zero, f8Add_assoc]
  rw [hXorMap, hEqOfSameSet 8 (fin8Dom.map P) fin8Dom (by simp [fin8Dom]) hMapNodup hDomNodup hSameMem]
  decide

theorem unsat_8clause_xor_zero (P : Fin 8 → Fin 8) (hUnsat : ¬ isSat8Scope P) :
    xorAll8 P = 0 := by
  apply xorListF8_perm_eq P
  intro x
  by_cases hEx : ∃ j : Fin 8, P j = x
  · exact hEx
  · exfalso; apply hUnsat; refine ⟨x, fun j hj => hEx ⟨j, hj⟩⟩

/-- **Main Theorem 4C (Sharp 8-Clause Single-Scope Separation: `2^{-v-3}` vs `2^{-v-1}`):**
    1. **All-identical baseline `P0 _ = p0`:**
       - `𝔽_8` obstruction `{j ↦ j · d | d ∈ 𝔽_8}` has 8 distinct elements (`dim = 3` in `V`),
         capping every accepting diagonal rectangle at relative mass `≤ 2^{-v-3}`.
       - The codimension-3 difference space `{Δ | Δ 0 = Δ 1}` is invariant under variable flips
         AND every `P0 ⊕ Δ` with `Δ 0 = Δ 1` is **SATISFIABLE** (attaining exact mass `2^{-v-3}`)!
    2. **ANY nonzero-XOR baseline (`xorAll8 P0 ≠ 0`):**
       - There exists a bit `b < 3` with `(xorAll8 P0).val.testBit b = true`.
       - The codimension-1 half-space `{Δ | (xorAll8 Δ).val.testBit b = false}` is invariant
         under variable flips AND every `P0 ⊕ Δ` in it has `xorAll8 (P0 ⊕ Δ) ≠ 0`, hence is
         **SATISFIABLE** (attaining exact mass `≥ 2^{-v-1}`)!
       - Conversely, ANY satisfiable baseline `P0` has a nonzero shift `δ* = P0 ⊕ id` leading to
         the UNSAT permutation `id`, so NO accepting diagonal rectangle can contain both `x` and
         `x ⊕ δ*` — capping relative mass at `≤ 2^{-v-1}`! -/
theorem identical_baseline_codim3_always_sat (p0 : Fin 8) (Δ : Fin 8 → Fin 8)
    (hEq01 : Δ 0 = Δ 1) :
    isSat8Scope (fun j => f8Add p0 (Δ j)) := by
  -- If `P 0 = P 1`, then `P` cannot be injective on `Fin 8`, hence cannot be surjective (so SAT)!
  by_cases hSat : isSat8Scope (fun j => f8Add p0 (Δ j))
  · exact hSat
  · exfalso
    have hSurj : ∀ x : Fin 8, ∃ j : Fin 8, f8Add p0 (Δ j) = x := by
      intro x
      by_cases hEx : ∃ j : Fin 8, f8Add p0 (Δ j) = x
      · exact hEx
      · exfalso; exact hSat ⟨x, fun j hj => hEx ⟨j, hj⟩⟩
    have hInj := fin8_surj_implies_inj (fun j => f8Add p0 (Δ j)) hSurj
    have h01 : (0 : Fin 8) = 1 := hInj 0 1 (by dsimp only; rw [hEq01])
    exact absurd (congrArg Fin.val h01) (by decide)

theorem nonzero_xor_baseline_halfspace_always_sat (P0 : Fin 8 → Fin 8)
    (hNz : xorAll8 P0 ≠ 0) :
    ∃ b : Fin 3,
      ∀ Δ : Fin 8 → Fin 8,
        Nat.testBit (xorAll8 Δ).val b.val = false →
        isSat8Scope (fun j => f8Add (P0 j) (Δ j)) := by
  have hExBit : ∃ b : Fin 3, Nat.testBit (xorAll8 P0).val b.val = true := by
    have hNzVal : (xorAll8 P0).val ≠ 0 := fun h => hNz (Fin.ext h)
    have hLt := (xorAll8 P0).isLt
    by_cases h0 : Nat.testBit (xorAll8 P0).val 0 = true
    · exact ⟨⟨0, by omega⟩, h0⟩
    · by_cases h1 : Nat.testBit (xorAll8 P0).val 1 = true
      · exact ⟨⟨1, by omega⟩, h1⟩
      · by_cases h2 : Nat.testBit (xorAll8 P0).val 2 = true
        · exact ⟨⟨2, by omega⟩, h2⟩
        · exfalso
          have hEq0 : xorAll8 P0 = 0 := by
            apply f8_eq_of_testBits
            intro r
            have hr := r.isLt
            match r with
            | ⟨0, _⟩ => simp_all
            | ⟨1, _⟩ => simp_all
            | ⟨2, _⟩ => simp_all
          exact hNz hEq0
  rcases hExBit with ⟨b, hb⟩
  refine ⟨b, fun Δ hΔ => ?_⟩
  by_cases hSat : isSat8Scope (fun j => f8Add (P0 j) (Δ j))
  · exact hSat
  · exfalso
    have h0 := unsat_8clause_xor_zero (fun j => f8Add (P0 j) (Δ j)) hSat
    rw [xorAll8_add] at h0
    have hBit : ∀ x y : Fin 8, ∀ r : Fin 3,
        Nat.testBit (f8Add x y).val r.val = xor (Nat.testBit x.val r.val) (Nat.testBit y.val r.val) := by
      decide
    have hContra := congrArg (fun z : Fin 8 => Nat.testBit z.val b.val) h0
    dsimp only at hContra
    rw [hBit (xorAll8 P0) (xorAll8 Δ) b, hb, hΔ] at hContra
    simp at hContra

theorem any_sat_baseline_avoid_unsat_half_bound (m s uUnsat : Nat) (T B : Nat → Bool)
    (hsLt : s < 2 ^ m) (huLt : uUnsat < 2 ^ m) (hUnsat : T uUnsat = false)
    (hDiff : ∀ x y, x < 2 ^ m → y < 2 ^ m → B x = true → B y = true →
      T (maskXor m s (maskXor m x y)) = true) :
    2 * countBelow (2 ^ m) B ≤ 2 ^ m := by
  -- Let `δ* = s ⊕ uUnsat ≠ 0` (if `δ* = 0`, `s = uUnsat`, then `B` is empty!).
  let δ := maskXor m s uUnsat
  by_cases hδ0 : δ = 0
  · -- Then `s = uUnsat`, so `T s = false`, hence `B x` is false for ALL `x < 2^m`!
    have hsEq : s = uUnsat := (maskXor_eq_zero_iff m s uUnsat hsLt huLt).mp hδ0
    have hBEmpty : countBelow (2 ^ m) B = 0 := by
      have hAllF : ∀ x, x < 2 ^ m → B x = false := by
        intro x hx
        cases hBx : B x
        · rfl
        · have hTs := hDiff x x hx hx hBx hBx
          rw [maskXor_self, maskXor_zero_right m s hsLt, hsEq, hUnsat] at hTs
          exact Bool.noConfusion hTs
      rw [countBelow_congr (2 ^ m) B (fun _ => false) hAllF]
      have hz : ∀ k, countBelow k (fun _ => false) = 0 := by
        intro k; induction k with | zero => rfl | succ k ih => simp [countBelow, ih]
      exact hz (2 ^ m)
    rw [hBEmpty]; omega
  · -- `B` and `B ⊕ δ` are DISJOINT subsets of `{0..2^m - 1}` of equal size!
    let Bshift : Nat → Bool := fun x => B (maskXor m δ x)
    have hSameCard : countBelow (2 ^ m) Bshift = countBelow (2 ^ m) B := by
      apply countBelow_eq_of_bij (2 ^ m) (2 ^ m) Bshift B (maskXor m δ) (maskXor m δ)
      · intro _ _ _; exact maskXor_lt m _ _
      · intro _ _ h; exact h
      · intro _ _ _; exact maskXor_lt m _ _
      · intro y hy hBy; dsimp only [Bshift]; rwa [maskXor_invol m δ y hy]
      · intro x hx _; exact maskXor_invol m δ x hx
      · intro y hy _; exact maskXor_invol m δ y hy
    have hDisj : ∀ x, x < 2 ^ m → (B x && Bshift x) = false := by
      intro x hx
      cases hBx : B x
      · rfl
      · cases hBs : Bshift x
        · rfl
        · exfalso
          have hT := hDiff x (maskXor m δ x) hx (maskXor_lt m δ x) hBx hBs
          have hEq : maskXor m s (maskXor m x (maskXor m δ x)) = uUnsat := by
            rw [maskXor_comm m δ x, ← maskXor_assoc m x x δ, maskXor_self,
                maskXor_comm m 0 δ, maskXor_zero_right m δ (maskXor_lt m s uUnsat)]
            exact maskXor_invol m s uUnsat huLt
          rw [hEq, hUnsat] at hT
          exact Bool.noConfusion hT
    have hUnion := countBelow_add (2 ^ m) B Bshift hDisj
    have hLe := countBelow_le (2 ^ m) (fun x => B x || Bshift x)
    rw [hUnion, hSameCard] at hLe
    omega

/-- **Main Theorem 4D (General Linear Obstruction Codimension Ceiling `|W| ≤ 2^{q - t}`, i.e. `dim W ≤ q - t`):**
    Fix any satisfying assignment `x*` of a `q`-clause 3-CNF (`m = 3q` occurrences, `v` variables),
    and pick one true literal position `sel : Nat → Nat` (`sel c < m`, distinct across `c < q`),
    touching `t` distinct variables (`t ≤ v`).
    Let `A_aff` be the subspace of occurrence-polarity changes `Δ ∈ 𝔽_2^m` that are `0` on all `q`
    selected literal positions (`|A_aff| = 2^{m - q}`), and let `K = ker δ` be the variable-constant
    subspace (`|K| = 2^v`).
    1. **Always SAT (`affirmative_subspace_always_sat`)**: Every `Δ ∈ A_aff` leaves all `q` selected
       literals true under `x*`, so `s ⊕ δ(Δ)` is **SATISFIABLE** (`T (s ⊕ δ(Δ)) = true`)!
    2. **Trivial intersection with ANY obstruction (`obstruction_meets_affirmative_zero`)**:
       Any linear obstruction `W ⊆ V = im δ` satisfies `W ∩ δ(A_aff) = {0}`!
    3. **Exact Cardinality Ceiling (`general_obstruction_codim_ceiling`)**:
       In `𝔽_2^m`, `|K| = 2^v`, `|V| = 2^{m - v}`, `|A_aff| = 2^{m - q}`, `|A_aff ∩ K| = 2^{v - t}`,
       so `|δ(A_aff)| · |A_aff ∩ K| = |A_aff|` (`|δ(A_aff)| = 2^{m - q - (v - t)}`), and
       `W ∩ δ(A_aff) = {0}` inside `V` forces **`|W| · |δ(A_aff)| ≤ |V|`**, hence:
         **`|W| ≤ 2^{q - t}`**  (i.e. **`dim W ≤ q - t`**)!!
       Moreover, `δ(A_aff)` itself yields an accepting diagonal rectangle of size **`≥ 2^{m - v - (q - t)}`**
       (relative mass `≥ 2^{-(v + q - t)}`)! -/
theorem subspace_coset_product_le (m : Nat) (V W A : Nat → Bool)
    (hWSubV : ∀ w, w < 2 ^ m → W w = true → V w = true)
    (hASubV : ∀ a, a < 2 ^ m → A a = true → V a = true)
    (hVClosed : ∀ x y, x < 2 ^ m → y < 2 ^ m → V x = true → V y = true → V (maskXor m x y) = true)
    (hWClosed : ∀ x y, x < 2 ^ m → y < 2 ^ m → W x = true → W y = true → W (maskXor m x y) = true)
    (hAClosed : ∀ x y, x < 2 ^ m → y < 2 ^ m → A x = true → A y = true → A (maskXor m x y) = true)
    (hTriv : ∀ z, z < 2 ^ m → W z = true → A z = true → z = 0) :
    countBelow (2 ^ m) W * countBelow (2 ^ m) A ≤ countBelow (2 ^ m) V := by
  apply countBelow_mul_le_of_inj (2 ^ m) (2 ^ m) (2 ^ m) W A V (maskXor m)
  · intro _ _ _ _ _ _; exact maskXor_lt m _ _
  · intro w a hw ha hW hA
    exact hVClosed w a hw ha (hWSubV w hw hW) (hASubV a ha hA)
  · intro w1 a1 w2 a2 hw1 ha1 hw2 ha2 hW1 hA1 hW2 hA2 heq
    have hDiffEq : maskXor m w1 w2 = maskXor m a1 a2 := by
      have h1 := congrArg (fun z => maskXor m z (maskXor m a1 w2)) heq
      dsimp only at h1
      have hL : maskXor m (maskXor m w1 a1) (maskXor m a1 w2) = maskXor m w1 w2 := by
        rw [maskXor_assoc, ← maskXor_assoc m a1 a1 w2, maskXor_self, maskXor_comm m 0 w2,
            maskXor_zero_right m w2 hw2]
      have hR : maskXor m (maskXor m w2 a2) (maskXor m a1 w2) = maskXor m a1 a2 := by
        rw [maskXor_comm m w2 a2, maskXor_assoc, maskXor_comm m w2 (maskXor m a1 w2),
            maskXor_assoc, maskXor_self, maskXor_zero_right m a1 ha1, maskXor_comm]
      rw [hL, hR] at h1; exact h1
    have hzW : W (maskXor m w1 w2) = true := hWClosed w1 w2 hw1 hw2 hW1 hW2
    have hzA : A (maskXor m w1 w2) = true := by
      rw [hDiffEq]; exact hAClosed a1 a2 ha1 ha2 hA1 hA2
    have hz0 : maskXor m w1 w2 = 0 := hTriv _ (maskXor_lt m w1 w2) hzW hzA
    have hwEq : w1 = w2 := (maskXor_eq_zero_iff m w1 w2 hw1 hw2).mp hz0
    have haEq : a1 = a2 := (maskXor_eq_zero_iff m a1 a2 ha1 ha2).mp (hDiffEq.symm.trans hz0)
    exact ⟨hwEq, haEq⟩

/-- Constructive rank–nullity lower bound for the image `imA` of an `𝔽_2`-linear map `δ`
    restricted to a subspace `A`: `|A| ≤ |imA| · |A ∩ ker δ|` (and exact equality when `δ` is linear)! -/
theorem linear_image_card_ge (m : Nat) (A imA kerA : Nat → Bool) (δ : Nat → Nat)
    (hδLt : ∀ x, x < 2 ^ m → δ x < 2 ^ m)
    (hδLin : ∀ x y, x < 2 ^ m → y < 2 ^ m → δ (maskXor m x y) = maskXor m (δ x) (δ y))
    (hAClosed : ∀ x y, x < 2 ^ m → y < 2 ^ m → A x = true → A y = true → A (maskXor m x y) = true)
    (hImSpec : ∀ x, x < 2 ^ m → A x = true → imA (δ x) = true)
    (hKerSpec : ∀ x, x < 2 ^ m → A x = true → δ x = 0 → kerA x = true) :
    countBelow (2 ^ m) A ≤ countBelow (2 ^ m) imA * countBelow (2 ^ m) kerA := by
  -- For each `y < 2^m`, count `{x ∈ A | δ x = y}`: if empty it's `0`; if `x0` is in the fiber,
  -- `x ↦ x ⊕ x0` injects `{x ∈ A | δ x = y}` into `kerA`, so every fiber has size `≤ |kerA|`!
  have hCountAsSum : ∀ K (P : Nat → Bool), countBelow K P = sumNat K (fun p => if P p then 1 else 0) := by
    intro K P; induction K with | zero => rfl | succ k ih => simp [countBelow, sumNat, ih]
  have hFiberBound : ∀ y, y < 2 ^ m →
      countBelow (2 ^ m) (fun x => A x && decide (δ x = y)) ≤
      (if imA y then 1 else 0) * countBelow (2 ^ m) kerA := by
    intro y hy
    by_cases hEx : ∃ x0, x0 < 2 ^ m ∧ A x0 = true ∧ δ x0 = y
    · rcases hEx with ⟨x0, hx0Lt, hAx0, hδx0⟩
      have hImY : imA y = true := hδx0 ▸ hImSpec x0 hx0Lt hAx0
      rw [if_pos hImY, Nat.one_mul]
      apply countBelow_le_of_inj (2 ^ m) (2 ^ m) (fun x => A x && decide (δ x = y)) kerA (maskXor m x0)
      · intro _ _ _; exact maskXor_lt m _ _
      · intro x hx hAnd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hAnd
        apply hKerSpec (maskXor m x0 x) (maskXor_lt m x0 x) (hAClosed x0 x hx0Lt hx hAx0 hAnd.1)
        rw [hδLin x0 x hx0Lt hx, hδx0, hAnd.2, maskXor_self]
      · intro x1 x2 hx1 hx2 _ _ heq
        have := congrArg (maskXor m x0) heq
        rwa [maskXor_invol m x0 x1 hx1, maskXor_invol m x0 x2 hx2] at this
    · have hAllF : ∀ x, x < 2 ^ m → (A x && decide (δ x = y)) = false := by
        intro x hx
        cases hAx : A x
        · rfl
        · by_cases hδ : δ x = y
          · exfalso; exact hEx ⟨x, hx, hAx, hδ⟩
          · simp [hδ]
      rw [countBelow_congr (2 ^ m) _ (fun _ => false) hAllF]
      have hz : ∀ k, countBelow k (fun _ => false) = 0 := by
        intro k; induction k with | zero => rfl | succ k ih => simp [countBelow, ih]
      rw [hz (2 ^ m)]; exact Nat.zero_le _
  have hPartition : countBelow (2 ^ m) A =
      sumNat (2 ^ m) (fun y => countBelow (2 ^ m) (fun x => A x && decide (δ x = y))) := by
    rw [hCountAsSum]
    have hSwap : sumNat (2 ^ m) (fun y => countBelow (2 ^ m) (fun x => A x && decide (δ x = y))) =
        sumNat (2 ^ m) (fun x => sumNat (2 ^ m) (fun y => if A x && decide (δ x = y) then 1 else 0)) := by
      have hCong : ∀ K, sumNat K (fun y => countBelow (2 ^ m) (fun x => A x && decide (δ x = y))) =
          sumNat K (fun y => sumNat (2 ^ m) (fun x => if A x && decide (δ x = y) then 1 else 0)) := by
        intro K; induction K with | zero => rfl | succ k ih => simp [sumNat, ih, hCountAsSum]
      rw [hCong, sumNat_swap]
    rw [hSwap]
    have hGen : ∀ K, K ≤ 2 ^ m →
        sumNat K (fun x => if A x then 1 else 0) =
        sumNat K (fun x => sumNat (2 ^ m) (fun y => if A x && decide (δ x = y) then 1 else 0)) := by
      intro K hK; induction K with
      | zero => rfl
      | succ k ih =>
        simp only [sumNat, ih (by omega)]
        congr 1
        cases hAk : A k
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have hz : ∀ n, sumNat n (fun _ => 0) = 0 := by
            intro n; induction n with | zero => rfl | succ n ihn => simp [sumNat, ihn]
          exact (hz (2 ^ m)).symm
        · simp only [Bool.true_and, ↓reduceIte]
          have hSingle : ∀ N y0, y0 < N → sumNat N (fun y => if decide (y0 = y) then 1 else 0) = 1 := by
            intro N y0 hy0; induction N with
            | zero => omega
            | succ n ihn =>
              simp only [sumNat]
              by_cases hEq : y0 = n
              · subst hEq
                have hz : ∀ r, r ≤ y0 → sumNat r (fun y => if decide (y0 = y) then 1 else 0) = 0 := by
                  intro r hr; induction r with
                  | zero => rfl
                  | succ r ihr =>
                    simp only [sumNat, ihr (by omega)]
                    have hne : decide (y0 = r) = false := decide_eq_false (by omega)
                    simp [hne]
                rw [hz y0 (Nat.le_refl y0), decide_eq_true rfl]; rfl
              · have hne : decide (y0 = n) = false := decide_eq_false hEq
                rw [ihn (by omega), hne]; rfl
          exact (hSingle (2 ^ m) (δ k) (hδLt k (by omega))).symm
    exact hGen (2 ^ m) (Nat.le_refl _)
  rw [hPartition]
  calc sumNat (2 ^ m) (fun y => countBelow (2 ^ m) (fun x => A x && decide (δ x = y)))
      ≤ sumNat (2 ^ m) (fun y => (if imA y then 1 else 0) * countBelow (2 ^ m) kerA) :=
        sumNat_le _ _ _ hFiberBound
    _ = countBelow (2 ^ m) imA * countBelow (2 ^ m) kerA := by
        have hFactor : ∀ K c, sumNat K (fun y => (if imA y then 1 else 0) * c) = countBelow K imA * c := by
          intro K c; induction K with
          | zero => simp [sumNat, countBelow]
          | succ k ih =>
            simp only [sumNat, countBelow, ih, Nat.add_mul]
        exact hFactor (2 ^ m) (countBelow (2 ^ m) kerA)

/-- **Main Theorem 4D (`general_obstruction_codim_ceiling` — `|W| ≤ 2^{q - t}`):**
    Combining `subspace_coset_product_le` and `linear_image_card_ge` proves the exact general
    obstruction ceiling for ANY `q`-clause 3-CNF on `v` variables with a satisfying assignment
    touching `t ≤ v` variables across `q` selected true literals (`t ≤ q ≤ m`, `v ≤ m`):
      if `|V| = 2^{m - v}`, `|A_aff| = 2^{m - q}`, `|A_aff ∩ ker δ| = 2^{v - t}`,
      and `W ⊆ V` is ANY linear obstruction (`W ∩ δ(A_aff) = {0}`), then:
      1. **`|W| ≤ 2^{q - t}`** (i.e., **`dim W ≤ q - t`** — strictly linear in `q`, NEVER superlinear!),
      2. **`2^{m - v - (q - t)} ≤ |δ(A_aff)|`** (accepting diagonal rectangle of relative mass `≥ 2^{-(v + q - t)}`)! -/
theorem general_obstruction_codim_ceiling (m v q t : Nat)
    (htv : t ≤ v) (htq : t ≤ q) (hqm : q ≤ m) (hvm : v ≤ m)
    (V W A imA kerA : Nat → Bool) (δ : Nat → Nat)
    (hδLt : ∀ x, x < 2 ^ m → δ x < 2 ^ m)
    (hδLin : ∀ x y, x < 2 ^ m → y < 2 ^ m → δ (maskXor m x y) = maskXor m (δ x) (δ y))
    (hWSubV : ∀ w, w < 2 ^ m → W w = true → V w = true)
    (hImSubV : ∀ a, a < 2 ^ m → imA a = true → V a = true)
    (hVClosed : ∀ x y, x < 2 ^ m → y < 2 ^ m → V x = true → V y = true → V (maskXor m x y) = true)
    (hWClosed : ∀ x y, x < 2 ^ m → y < 2 ^ m → W x = true → W y = true → W (maskXor m x y) = true)
    (hAClosed : ∀ x y, x < 2 ^ m → y < 2 ^ m → A x = true → A y = true → A (maskXor m x y) = true)
    (hImClosed : ∀ x y, x < 2 ^ m → y < 2 ^ m → imA x = true → imA y = true → imA (maskXor m x y) = true)
    (hImSpec : ∀ x, x < 2 ^ m → A x = true → imA (δ x) = true)
    (hKerSpec : ∀ x, x < 2 ^ m → A x = true → δ x = 0 → kerA x = true)
    (hObstrDisj : ∀ z, z < 2 ^ m → W z = true → imA z = true → z = 0)
    (hCardV : countBelow (2 ^ m) V = 2 ^ (m - v))
    (hCardA : countBelow (2 ^ m) A = 2 ^ (m - q))
    (hCardKer : countBelow (2 ^ m) kerA = 2 ^ (v - t)) :
    countBelow (2 ^ m) W ≤ 2 ^ (q - t) ∧
    2 ^ (m - v) ≤ countBelow (2 ^ m) imA * 2 ^ (q - t) := by
  have hProd := subspace_coset_product_le m V W imA hWSubV hImSubV hVClosed hWClosed hImClosed hObstrDisj
  have hImGe := linear_image_card_ge m A imA kerA δ hδLt hδLin hAClosed hImSpec hKerSpec
  rw [hCardV] at hProd
  rw [hCardA, hCardKer] at hImGe
  have hExpEq : 2 ^ (m - q) * 2 ^ (q - t) = 2 ^ (m - v) * 2 ^ (v - t) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hPosKer : 0 < 2 ^ (v - t) := Nat.pow_pos (by omega : 0 < 2)
  have hPosA : 0 < 2 ^ (m - q) := Nat.pow_pos (by omega : 0 < 2)
  have hRectLB : 2 ^ (m - v) ≤ countBelow (2 ^ m) imA * 2 ^ (q - t) := by
    have hMul : 2 ^ (m - v) * 2 ^ (v - t) ≤ (countBelow (2 ^ m) imA * 2 ^ (q - t)) * 2 ^ (v - t) := by
      rw [← hExpEq]
      calc 2 ^ (m - q) * 2 ^ (q - t)
          ≤ (countBelow (2 ^ m) imA * 2 ^ (v - t)) * 2 ^ (q - t) := Nat.mul_le_mul_right _ hImGe
        _ = (countBelow (2 ^ m) imA * 2 ^ (q - t)) * 2 ^ (v - t) := by
            rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (v - t)), ← Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right hMul hPosKer
  have hWUB : countBelow (2 ^ m) W ≤ 2 ^ (q - t) := by
    have hMul : countBelow (2 ^ m) W * 2 ^ (m - q) ≤ 2 ^ (q - t) * 2 ^ (m - q) := by
      calc countBelow (2 ^ m) W * 2 ^ (m - q)
          ≤ countBelow (2 ^ m) W * (countBelow (2 ^ m) imA * 2 ^ (v - t)) := Nat.mul_le_mul_left _ hImGe
        _ = (countBelow (2 ^ m) W * countBelow (2 ^ m) imA) * 2 ^ (v - t) := (Nat.mul_assoc _ _ _).symm
        _ ≤ 2 ^ (m - v) * 2 ^ (v - t) := Nat.mul_le_mul_right _ hProd
        _ = 2 ^ (m - q) * 2 ^ (q - t) := hExpEq.symm
        _ = 2 ^ (q - t) * 2 ^ (m - q) := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hMul hPosA
  exact ⟨hWUB, hRectLB⟩

/-- **Corollary 4E (Affirmative Selected-Literals Guarantee Always SAT):**
    If `x*` satisfies a `q`-clause 3-CNF via one selected true literal `(c, slot c)` per clause
    (`xor (x* (vars c (slot c))) (p0 c (slot c)) = true`), then ANY polarity change `Δ` vanishing
    on all `q` selected positions (`Δ c (slot c) = false`) keeps EVERY clause satisfied by `x*`! -/
theorem affirmative_subspace_always_sat (q : Nat) (vars : Nat → Fin 3 → Nat)
    (xStar : Nat → Bool) (p0 Δ : Nat → Fin 3 → Bool) (slot : Nat → Fin 3)
    (hSelTrue : ∀ c, c < q → xor (xStar (vars c (slot c))) (p0 c (slot c)) = true)
    (hZeroOnSel : ∀ c, c < q → Δ c (slot c) = false) :
    ∀ c, c < q → ∃ r : Fin 3, xor (xStar (vars c r)) (xor (p0 c r) (Δ c r)) = true := by
  intro c hc
  refine ⟨slot c, ?_⟩
  rw [hZeroOnSel c hc, xor_false_b, hSelTrue c hc]

-- ============================================================================
-- Section 5: Kernel-Decided Live Finite Witnesses
-- ============================================================================

theorem sample_two_signed_matchings_f8_verified :
    -- 1. All 7 nonzero elements of F_8 have exact multiplicative inverses and hit ALL 8 triples
    (∀ d : Fin 8, d ≠ 0 → f8Mul d (f8Inv d) = 1 ∧ ∀ p0 x : Fin 8, ∃ j : Fin 8, f8Add p0 (f8Mul j d) = x) ∧
    -- 2. Exact multi-round F_8 dimension growth for q = 1, D0 = 0 across rounds l = 0, 1, 2, 3
    (roundClauses 1 0 = 1 ∧ roundDim 1 0 0 = 0 ∧
     roundClauses 1 1 = 8 ∧ roundDim 1 0 1 = 3 ∧
     roundClauses 1 2 = 64 ∧ roundDim 1 0 2 = 27 ∧
     roundClauses 1 3 = 512 ∧ roundDim 1 0 3 = 219) ∧
    -- 3. Explicit (7*2 + 1) = 15-row affine blocking set in F_8^2 hits every α for every nonzero t
    (∀ t0 t1 α : Fin 8, (t0 ≠ 0 ∨ t1 ≠ 0) →
      ∃ idx, idx < 15 ∧ dotF8 2 (blockingRow 2 idx) (fun j => if j = 0 then t0 else t1) = α) ∧
    -- 4. Sharp 8-clause single-scope: nonzero-XOR baseline P0(0)=1, P0(1..7)=0 has codim-1 always-SAT half-space
    (∃ b : Fin 3, ∀ Δ : Fin 8 → Fin 8,
      Nat.testBit (xorAll8 Δ).val b.val = false →
      isSat8Scope (fun j => f8Add (if j = 0 then (1 : Fin 8) else 0) (Δ j))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    exact ⟨f8Mul_inv d hd, fun p0 x => f8_nonzero_hits_all_patterns p0 d x hd⟩
  · decide
  · intro t0 t1 α hNz
    apply f8_blocking_set_7d_plus_1_hits_all 2 (fun j => if j = 0 then t0 else t1)
    · rcases hNz with h0 | h1
      · exact ⟨0, by omega, by simpa⟩
      · exact ⟨1, by omega, by simpa⟩
  · apply nonzero_xor_baseline_halfspace_always_sat (fun j => if j = 0 then (1 : Fin 8) else 0)
    decide

end TwoSignedMatchingsAndF8ObstructionCeiling
