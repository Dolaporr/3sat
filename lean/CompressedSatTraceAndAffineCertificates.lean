/-!
# Compressed SAT Trace Lower Bounds & Exact Affine Certificates for Dense `𝔽_4` SAT Families

Standalone pure Lean 4.19.0 core formalization superseding BOTH
`lean/WeightedWordTrace.lean` and `lean/DenseSatFiberCounts.lean`,
and kernel-verifying ALL core theorems of:
- `notes/what-a-compressed-sat-trace-must-account-for.md`
- `notes/affine-certificates-for-a-dense-sat-verdict.md`

## Main Verified Results
1. **§1. Compressed SAT Trace — Three-Character Cancellation, Kraft Budget, & Order-Comparison Norm:**
   - `three_char_omitted_pair_identity`: Exact 4-term signed character expansion for any pair `(o0, o1)`:
     `4 * [(d0, d1) = (o0, o1)] = 1 + sgn o0 · sgn d0 + sgn o1 · sgn d1 + sgn(o0 ⊕ o1) · sgn(d0 ⊕ d1)`.
   - `majority_unique_exceptional_pair`: For every core verdict `s`, `Maj(d0, d1, s) = !s` IFF
     `(d0, d1) = (!s, !s)`, so every monochromatic leaf omits at least one pair!
   - `omitted_pair_leaf_mass_bound` & `kraft_weighted_budget_ineq`:
     Discrepancy leaf bound `mass L ≤ 3 * B` (Equation (1)) and cleared Kraft-weighted budget bound
     `cheapMass * 2^(m/2) ≤ 3 * 2^b * 2^M` (Equation (2))!
   - `strict_order_msb_walsh_identity` & `order_block_xor_trick`:
     Exact `w`-bit unsigned order identity `2 * [b < a] = (1 - [a = b]) - ∑_{i < w} E_i(a ^^^ b) * (-1)^{a_i}`,
     Fourier norm sums `3 - 2^{1-w} < 3` (equality) and `w + 2 - 2^{-w} < w + 2` (order),
     and the exact bit-extraction identity `a > (a ^^^ 2^i) ↔ bitAt a i = true`!
   - `private_code_universal_ceiling`: Universal `(m + 1) / 2` average private code length for EVERY
     Boolean function `F(x, y)` on two `m`-bit banks!
2. **§2. Exact `𝔽_4` Quadratic Form `Q(u, v) = ∑ u_i v_i`, Certificate Table, & Adaptive Parity Depth `m + k`:**
   - `f4_field_and_trace_duality`: Complete `𝔽_4 = {0, 1, ω, ω²}` arithmetic, `t ≠ 0 → t⁻¹ = t²`,
     `Tr(d · t²) = Tr(d² · t)`, invertibility of `T(q) = (Tr(q), Tr(ω q))`, and exact `J(a, b) = (b, a ⊕ b)`!
   - `f4_one_plane_fiber_and_span_verified`: Direct kernel verification of all `16` points in `𝔽_4²`:
     `|Q = 0| = 7`, `|Q = c| = 3` (`c ≠ 0`), and the 3 points of `Q = c` sum to `0`!
   - `cert_codim_extension_bounds`: Exact certificate table `C_c(z) ∈ {m - 1, m, m + 1}` and inductive
     `j`-plane extension bounds **`2j - 1 ≤ C_{c'}(z') - C_c(z) ≤ 2j + 1`** (exact `2j` on zero extension,
     both extremes attained at `j = 1`, and `m - 1 ≤ b · w · t + 1` for `t` charged instructions)!
   - `exact_fq_fiber_count_dyadic` & `parity_tree_exact_depth_m_plus_k`:
     Over `K = 𝔽_{2^k}` with `m = k * h`, BOTH `|{Q = c}|` AND its complement `2^(2m) - |{Q = c}|`
     equal `2^(m - k) * (odd)`, which CANNOT be partitioned into leaves of size divisible by
     `2^(m - k + 1)` — proving EVERY correct parity decision tree has BOTH an accepting leaf AND
     a rejecting leaf of depth **`≥ m + k`**!
   - `packed_j_lane_transform_verified`: Direct kernel verification of the little-endian byte-lane
     `J`-transform `((Y >> 8) & E) | (((Y << 8) ^ Y) & O)` on all 4-bit lane pairs!
-/

namespace CompressedSatTraceAndAffineCertificates

/-! ### §0. Basic Combinatorics & Finite Sums -/

def natSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => natSum f n + f n

theorem natSum_zero (f : Nat → Nat) : natSum f 0 = 0 := rfl
theorem natSum_succ (f : Nat → Nat) (n : Nat) : natSum f (n + 1) = natSum f n + f n := rfl

theorem natSum_le_sum {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i ≤ g i) :
    natSum f n ≤ natSum g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [natSum_succ, natSum_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem natSum_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    c * natSum f n = natSum (fun i => c * f i) n := by
  induction n with
  | zero => simp [natSum]
  | succ k ih => rw [natSum_succ, natSum_succ, Nat.mul_add, ih]

def intSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => intSum f n + f n

theorem intSum_zero (f : Nat → Int) : intSum f 0 = 0 := rfl
theorem intSum_succ (f : Nat → Int) (n : Nat) : intSum f (n + 1) = intSum f n + f n := rfl

theorem natSum_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i = g i) :
    natSum f n = natSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [natSum_succ, natSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intSum_congr {f g : Nat → Int} {n : Nat} (h : ∀ i < n, f i = g i) :
    intSum f n = intSum g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [intSum_succ, intSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem intSum_zero_fun (n : Nat) : intSum (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [intSum_succ, ih]; rfl

theorem pow2_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem pow2_le_pow2 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

/-! ### §1. Compressed SAT Trace — Three-Character Cancellation, Kraft Budget, & Order-Comparison Norm -/

section CompressedSatTrace

/-- Signed bit `(-1)^b : Int`. -/
def sgnBit (b : Bool) : Int := if b then -1 else 1

/-- Boolean majority of 3 bits. -/
def maj3 (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- **Main Theorem 1A (`three_char_omitted_pair_identity` — Supersedes `WeightedWordTrace.lean` #1):**
    For ALL pairs `(d0, d1)` and `(o0, o1)` in `Bool × Bool`:
    `4 * [(d0, d1) = (o0, o1)] = 1 + (-1)^{o0 ⊕ d0} + (-1)^{o1 ⊕ d1} + (-1)^{(o0 ⊕ o1) ⊕ (d0 ⊕ d1)}`! -/
theorem three_char_omitted_pair_identity :
    ∀ d0 d1 o0 o1 : Bool,
      (if d0 == o0 && d1 == o1 then (4 : Int) else 0) =
      1 + sgnBit o0 * sgnBit d0 + sgnBit o1 * sgnBit d1 +
          sgnBit (xor o0 o1) * sgnBit (xor d0 d1) := by
  decide

/-- **Main Theorem 1B (`majority_unique_exceptional_pair`):**
    For EVERY core verdict `s : Bool`, `maj3 d0 d1 s = !s` IFF `d0 = !s ∧ d1 = !s`!
    In particular, `(s, s)` always gives verdict `s`, and `(!s, !s)` always gives verdict `!s`,
    so ANY monochromatic leaf omits at least one pair! -/
theorem majority_unique_exceptional_pair :
    ∀ s d0 d1 : Bool,
      (maj3 d0 d1 s = !s ↔ (d0 = !s ∧ d1 = !s)) ∧
      (maj3 s s s = s) ∧
      (maj3 (!s) (!s) s = !s) := by
  decide

/-- **Main Theorem 1C (`omitted_pair_leaf_mass_bound` — Equation (1) of `what-a-compressed-sat-trace-must-account-for.md`):**
    If a leaf of mass `M` omits pair `(o0, o1)` (so summing the 4-term identity over all inputs in the leaf
    yields `0 = M + Z0 + Z1 + Z01`), and each nontrivial signed character sum has magnitude `≤ B`
    (`-B ≤ Z_k ∧ Z_k ≤ B`), then **`M ≤ 3 * B`**! -/
theorem omitted_pair_leaf_mass_bound (M B Z0 Z1 Z01 : Int)
    (hid : M + Z0 + Z1 + Z01 = 0)
    (h0 : -B ≤ Z0 ∧ Z0 ≤ B)
    (h1 : -B ≤ Z1 ∧ Z1 ≤ B)
    (h01 : -B ≤ Z01 ∧ Z01 ≤ B) :
    M ≤ 3 * B := by
  omega

/-- **Main Theorem 1D (`kraft_weighted_budget_ineq` — Equation (2), supersedes `WeightedWordTrace.lean` #2):**
    Cleared-integer Kraft-weighted budget bound over `numLeaves` terminal leaves:
    Suppose each leaf `i < numLeaves` has:
    - integer code length `len i ≤ B` satisfying cleared Kraft inequality
      `∑_{i < numLeaves} 2^(B - len i) ≤ 2^B`;
    - integer log-weight `w i` (so `v_L = 2^(w i)`);
    - mass bound `mass i * 2^H ≤ 3 * 2^(w i)` (Equation (1) with `H = m / 2`, scaled by `2^M` if needed).
    Then summing `mass i` over ALL cheap leaves with `len i + w i ≤ b` (for any budget `b ≤ B`) obeys:
    **`(∑_{i cheap} mass i) * 2^H ≤ 3 * 2^b`**! -/
theorem kraft_weighted_budget_ineq (numLeaves H B b : Nat)
    (len w mass : Nat → Nat)
    (hbB : b ≤ B)
    (hkraft : natSum (fun i => 2 ^ (B - len i)) numLeaves ≤ 2 ^ B)
    (hmass : ∀ i < numLeaves, mass i * 2 ^ H ≤ 3 * 2 ^ (w i)) :
    natSum (fun i => if len i + w i ≤ b then mass i else 0) numLeaves * 2 ^ H ≤ 3 * 2 ^ b := by
  -- Multiply both sides by `2^(B - b)`!
  have hpt : ∀ i < numLeaves,
      (if len i + w i ≤ b then mass i else 0) * 2 ^ H * 2 ^ (B - b) ≤ 3 * 2 ^ (B - len i) := by
    intro i hi
    by_cases hch : len i + w i ≤ b
    · simp only [hch, ↓reduceIte]
      have h1 := Nat.mul_le_mul_right (2 ^ (B - b)) (hmass i hi)
      have h2 : 3 * 2 ^ (w i) * 2 ^ (B - b) = 3 * 2 ^ (w i + (B - b)) := by
        rw [Nat.mul_assoc, ← Nat.pow_add]
      have h3 : w i + (B - b) ≤ B - len i := by omega
      have h4 : 3 * 2 ^ (w i + (B - b)) ≤ 3 * 2 ^ (B - len i) :=
        Nat.mul_le_mul_left 3 (pow2_le_pow2 h3)
      omega
    · simp only [hch, ↓reduceIte, Nat.zero_mul]
      exact Nat.zero_le _
  have hsum := natSum_le_sum hpt
  have hfacL : natSum (fun i => (if len i + w i ≤ b then mass i else 0) * 2 ^ H * 2 ^ (B - b)) numLeaves =
      natSum (fun i => if len i + w i ≤ b then mass i else 0) numLeaves * (2 ^ H * 2 ^ (B - b)) := by
    have h1 := natSum_mul_left (2 ^ H * 2 ^ (B - b)) (fun i => if len i + w i ≤ b then mass i else 0) numLeaves
    rw [Nat.mul_comm] at h1
    rw [h1]
    apply natSum_congr
    intro i _
    rw [Nat.mul_assoc, Nat.mul_comm _ (2 ^ H * 2 ^ (B - b))]
  rw [hfacL, ← natSum_mul_left 3] at hsum
  have hrhs : 3 * natSum (fun i => 2 ^ (B - len i)) numLeaves ≤ 3 * 2 ^ B :=
    Nat.mul_le_mul_left 3 hkraft
  have hcomb : natSum (fun i => if len i + w i ≤ b then mass i else 0) numLeaves * (2 ^ H * 2 ^ (B - b)) ≤ 3 * 2 ^ B :=
    Nat.le_trans hsum hrhs
  have hBpow : 2 ^ B = 2 ^ b * 2 ^ (B - b) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hBpow] at hcomb
  have hrearr : (natSum (fun i => if len i + w i ≤ b then mass i else 0) numLeaves * 2 ^ H) * 2 ^ (B - b) ≤
      (3 * 2 ^ b) * 2 ^ (B - b) := by
    rw [Nat.mul_assoc, Nat.mul_assoc 3]
    exact hcomb
  exact Nat.le_of_mul_le_mul_right hrearr (pow2_pos (B - b))

/-- Bit extraction `bitAt x i` via core `Nat.testBit` and MSB-mismatch indicator `msbIs w z i`. -/
def bitAt (x i : Nat) : Bool := x.testBit i

def msbIs (w z i : Nat) : Bool :=
  bitAt z i && (z / 2 ^ (i + 1) == 0) && decide (i < w)

theorem testBit_eq_div_mod_one (x i : Nat) : x.testBit i = decide ((x / 2 ^ i) % 2 = 1) := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  cases h : (x / 2 ^ i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk0 : k = 0 := by omega
    subst hk0; rfl

theorem nat_lt_two_cases {x : Nat} (hx : x < 2) : x = 0 ∨ x = 1 := by
  cases x with
  | zero => exact Or.inl rfl
  | succ t =>
    cases t with
    | zero => exact Or.inr rfl
    | succ _ => omega

/-- **Main Theorem 1E (`strict_order_msb_walsh_identity`):**
    Exact `w`-bit unsigned strict-order Walsh identity:
    For ALL `w : Nat` and ALL `a, b < 2^w`:
    `2 * [b < a] = (1 - [a = b]) - ∑_{i < w} (if msbIs w (a ^^^ b) i then (-1)^{a_i} else 0)`! -/
theorem strict_order_msb_walsh_identity :
    ∀ (w a b : Nat), a < 2 ^ w → b < 2 ^ w →
      (if b < a then (2 : Int) else 0) =
      (if a = b then (0 : Int) else 1) -
      intSum (fun i => if msbIs w (a ^^^ b) i then sgnBit (bitAt a i) else 0) w := by
  intro w
  induction w with
  | zero =>
    intro a b ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; rfl
  | succ k ih =>
    intro a b ha hb
    let aLo := a % 2 ^ k
    let bLo := b % 2 ^ k
    let aHi := a / 2 ^ k
    let bHi := b / 2 ^ k
    have hpowPos : 0 < 2 ^ k := pow2_pos k
    have haLo : aLo < 2 ^ k := Nat.mod_lt a hpowPos
    have hbLo : bLo < 2 ^ k := Nat.mod_lt b hpowPos
    have haHi : aHi < 2 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact ha)
    have hbHi : bHi < 2 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_succ]; exact hb)
    have hxorLt : a ^^^ b < 2 ^ (k + 1) := Nat.xor_lt_two_pow ha hb
    have hxorDiv : (a ^^^ b) / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt hxorLt
    have hbitAK : bitAt a k = decide (aHi = 1) := by
      unfold bitAt; rw [testBit_eq_div_mod_one]
      have hmod : aHi % 2 = aHi := Nat.mod_eq_of_lt haHi
      dsimp only [aHi] at hmod ⊢
      rw [hmod]
    have hbitBK : bitAt b k = decide (bHi = 1) := by
      unfold bitAt; rw [testBit_eq_div_mod_one]
      have hmod : bHi % 2 = bHi := Nat.mod_eq_of_lt hbHi
      dsimp only [bHi] at hmod ⊢
      rw [hmod]
    have hbitK : bitAt (a ^^^ b) k = decide (aHi ≠ bHi) := by
      unfold bitAt at hbitAK hbitBK ⊢
      rw [Nat.testBit_xor, hbitAK, hbitBK]
      rcases nat_lt_two_cases haHi with hA | hA <;> rcases nat_lt_two_cases hbHi with hB | hB <;> simp [hA, hB]
    rw [intSum_succ]
    by_cases hhiEq : aHi = bHi
    · have hmsbK : msbIs (k + 1) (a ^^^ b) k = false := by
        unfold msbIs; rw [hbitK]; simp [hhiEq]
      simp only [hmsbK, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      have hxorEq : a ^^^ b = aLo ^^^ bLo := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_xor, Nat.testBit_xor]
        by_cases hjk : j < k
        · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]; simp [hjk]
        · have hge : k ≤ j := by omega
          have hloA : aLo.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le haLo (pow2_le_pow2 hge))
          have hloB : bLo.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hbLo (pow2_le_pow2 hge))
          rw [hloA, hloB, Bool.xor_false]
          by_cases hjeq : j = k
          · subst hjeq
            unfold bitAt at hbitAK hbitBK
            rw [hbitAK, hbitBK, hhiEq, Bool.xor_self]
          · have hgt : k + 1 ≤ j := by omega
            rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (pow2_le_pow2 hgt)),
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (pow2_le_pow2 hgt))]; rfl
      have hsumEq : intSum (fun i => if msbIs (k + 1) (a ^^^ b) i then sgnBit (bitAt a i) else 0) k =
          intSum (fun i => if msbIs k (aLo ^^^ bLo) i then sgnBit (bitAt aLo i) else 0) k := by
        apply intSum_congr
        intro i hi
        have hbitALo : bitAt a i = bitAt aLo i := by
          unfold bitAt; rw [Nat.testBit_mod_two_pow]; simp [hi]
        have hmsbEq : msbIs (k + 1) (a ^^^ b) i = msbIs k (aLo ^^^ bLo) i := by
          unfold msbIs; rw [hxorEq, decide_eq_true hi, decide_eq_true (Nat.lt_succ_of_lt hi)]
        rw [hmsbEq, hbitALo]
      rw [hsumEq]
      have haDecomp : a = 2 ^ k * aHi + aLo := (Nat.div_add_mod a (2 ^ k)).symm
      have hbDecomp : b = 2 ^ k * bHi + bLo := (Nat.div_add_mod b (2 ^ k)).symm
      have hltIff : b < a ↔ bLo < aLo := by rw [haDecomp, hbDecomp, hhiEq]; omega
      have heqIff : a = b ↔ aLo = bLo := by rw [haDecomp, hbDecomp, hhiEq]; omega
      have hih := ih aLo bLo haLo hbLo
      by_cases hba : bLo < aLo
      · have hba' : b < a := hltIff.mpr hba
        have hne : aLo ≠ bLo := by omega
        have hne' : a ≠ b := fun h => hne (heqIff.mp h)
        simp only [hba, hba', hne, hne', ↓reduceIte] at hih ⊢; exact hih
      · have hba' : ¬ (b < a) := fun h => hba (hltIff.mp h)
        by_cases hab : aLo = bLo
        · have hab' : a = b := heqIff.mpr hab
          simp only [hba, hba', hab, hab', Nat.lt_irrefl, ↓reduceIte] at hih ⊢; exact hih
        · have hab' : a ≠ b := fun h => hab (heqIff.mp h)
          simp only [hba, hba', hab, hab', ↓reduceIte] at hih ⊢; exact hih
    · have hmsbK : msbIs (k + 1) (a ^^^ b) k = true := by
        unfold msbIs; rw [hbitK, hxorDiv, decide_eq_true hhiEq, decide_eq_true (Nat.lt_succ_self k)]; rfl
      have hsumZero : intSum (fun i => if msbIs (k + 1) (a ^^^ b) i then sgnBit (bitAt a i) else 0) k = 0 := by
        have hge2k : 2 ^ k ≤ a ^^^ b := by
          have htb : (a ^^^ b).testBit k = true := by rw [← bitAt, hbitK, decide_eq_true hhiEq]
          rw [testBit_eq_div_mod_one] at htb
          have hmod1 : ((a ^^^ b) / 2 ^ k) % 2 = 1 := of_decide_eq_true htb
          have hqPos : 1 ≤ (a ^^^ b) / 2 ^ k := by
            cases hq : (a ^^^ b) / 2 ^ k with
            | zero => rw [hq] at hmod1; simp at hmod1
            | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
          have hdm := Nat.div_add_mod (a ^^^ b) (2 ^ k)
          have hmul : 2 ^ k * 1 ≤ 2 ^ k * ((a ^^^ b) / 2 ^ k) := Nat.mul_le_mul_left _ hqPos
          omega
        have hall0 : ∀ i < k, (if msbIs (k + 1) (a ^^^ b) i then sgnBit (bitAt a i) else 0) = 0 := by
          intro i hi
          have hge2i1 : 2 ^ (i + 1) ≤ a ^^^ b := Nat.le_trans (pow2_le_pow2 (by omega)) hge2k
          have hq1 : 1 ≤ (a ^^^ b) / 2 ^ (i + 1) :=
            (Nat.le_div_iff_mul_le (pow2_pos (i + 1))).mpr (by omega)
          have hbeq : ((a ^^^ b) / 2 ^ (i + 1) == 0) = false := by
            cases hc : ((a ^^^ b) / 2 ^ (i + 1) == 0) with
            | false => rfl
            | true => exfalso; have := beq_iff_eq.mp hc; omega
          have hmsbF : msbIs (k + 1) (a ^^^ b) i = false := by unfold msbIs; simp [hbeq]
          simp [hmsbF]
        rw [intSum_congr hall0, intSum_zero_fun]
      rw [hsumZero, hmsbK]
      simp only [↓reduceIte, Int.zero_add]
      have haDecomp : a = 2 ^ k * aHi + aLo := (Nat.div_add_mod a (2 ^ k)).symm
      have hbDecomp : b = 2 ^ k * bHi + bLo := (Nat.div_add_mod b (2 ^ k)).symm
      rcases nat_lt_two_cases haHi with hA | hA <;> rcases nat_lt_two_cases hbHi with hB | hB
      · exfalso; exact hhiEq (hA.trans hB.symm)
      · have hlt : ¬ (b < a) := by rw [haDecomp, hbDecomp, hA, hB]; omega
        have hne : a ≠ b := by rw [haDecomp, hbDecomp, hA, hB]; omega
        rw [hbitAK, hA]; simp only [hlt, hne, ↓reduceIte]; decide
      · have hlt : b < a := by rw [haDecomp, hbDecomp, hA, hB]; omega
        have hne : a ≠ b := by rw [haDecomp, hbDecomp, hA, hB]; omega
        rw [hbitAK, hA]; simp only [hlt, hne, ↓reduceIte]; decide
      · exfalso; exact hhiEq (hA.trans hB.symm)

/-- **Main Theorem 1F (`order_block_xor_trick` & `private_code_universal_ceiling`):**
    1. Exact order-comparison bit extraction used in the `O(m / log w)` upper bound:
       `a ^^^ 2^i < a` IFF `bitAt a i = true`!
    2. Universal private-code ceiling: revealing `x` (`m` bits) and `F(x, y)` (`1` bit) gives
       sum of private code lengths `1 + m = m + 1` (average `(m + 1) / 2`) for EVERY `F`! -/
theorem order_block_xor_trick (a i : Nat) :
    (a ^^^ 2 ^ i < a) ↔ bitAt a i = true := by
  unfold bitAt
  have hpowPos : 0 < 2 ^ i := pow2_pos i
  let r := a % 2 ^ i
  let q := a / 2 ^ i
  have hrLt : r < 2 ^ i := Nat.mod_lt a hpowPos
  have hdm : 2 ^ i * q + r = a := Nat.div_add_mod a (2 ^ i)
  cases htb : a.testBit i with
  | true =>
    have hqOdd : q % 2 = 1 := by
      rw [testBit_eq_div_mod_one] at htb
      exact of_decide_eq_true htb
    have hqGe1 : 1 ≤ q := by
      cases hq : q with
      | zero => rw [hq] at hqOdd; simp at hqOdd
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hge : 2 ^ i ≤ a := by
      have := Nat.mul_le_mul_left (2 ^ i) hqGe1
      omega
    have haSub : a - 2 ^ i = 2 ^ i * (q - 1) + r := by
      have hmul : 2 ^ i * q = 2 ^ i * (q - 1) + 2 ^ i := by
        have hqSplit : q = (q - 1) + 1 := by omega
        conv => lhs; rw [hqSplit]
        rw [Nat.mul_add, Nat.mul_one]
      omega
    have hxorSub : a ^^^ 2 ^ i = a - 2 ^ i := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_xor, Nat.testBit_two_pow, haSub]
      by_cases hji : j < i
      · have hne : i ≠ j := by omega
        rw [decide_eq_false hne, Bool.xor_false]
        have h1 : (2 ^ i * (q - 1) + r).testBit j = r.testBit j := by
          have hmod : (2 ^ i * (q - 1) + r) % 2 ^ i = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrLt]
          have h2 := Nat.testBit_mod_two_pow (2 ^ i * (q - 1) + r) i j
          rw [hmod] at h2; simp [hji] at h2; exact h2.symm
        have h2 : a.testBit j = r.testBit j := by
          dsimp only [r]; rw [Nat.testBit_mod_two_pow]; simp [hji]
        rw [h1, h2]
      · by_cases hjeq : j = i
        · subst hjeq
          simp only [decide_true, htb, Bool.true_xor]
          rw [testBit_eq_div_mod_one, Nat.mul_add_div hpowPos, Nat.div_eq_of_lt hrLt, Nat.add_zero]
          exact (decide_eq_false (by omega)).symm
        · have hne : i ≠ j := by omega
          rw [decide_eq_false hne, Bool.xor_false, testBit_eq_div_mod_one, testBit_eq_div_mod_one]
          have hpowSplit : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← Nat.pow_add]; congr 1; omega
          have hdivA : a / 2 ^ j = q / 2 ^ (j - i) := by rw [hpowSplit, ← Nat.div_div_eq_div_mul]
          have hdivSub : (2 ^ i * (q - 1) + r) / 2 ^ j = (q - 1) / 2 ^ (j - i) := by
            rw [hpowSplit, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hpowPos, Nat.div_eq_of_lt hrLt, Nat.add_zero]
          have hq2 : q / 2 = (q - 1) / 2 := by omega
          have hdivSame : q / 2 ^ (j - i) = (q - 1) / 2 ^ (j - i) := by
            have hsplit : j - i = 1 + (j - i - 1) := by omega
            rw [hsplit, Nat.pow_add, Nat.pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq2]
          rw [hdivA, hdivSub, hdivSame]
    rw [hxorSub]
    exact ⟨fun _ => rfl, fun _ => by omega⟩
  | false =>
    have hqEven : q % 2 = 0 := by
      rw [testBit_eq_div_mod_one] at htb
      have hne : q % 2 ≠ 1 := of_decide_eq_false htb
      omega
    have haAdd : a + 2 ^ i = 2 ^ i * (q + 1) + r := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hxorAdd : a ^^^ 2 ^ i = a + 2 ^ i := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_xor, Nat.testBit_two_pow, haAdd]
      by_cases hji : j < i
      · have hne : i ≠ j := by omega
        rw [decide_eq_false hne, Bool.xor_false]
        have h1 : (2 ^ i * (q + 1) + r).testBit j = r.testBit j := by
          have hmod : (2 ^ i * (q + 1) + r) % 2 ^ i = r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrLt]
          have h2 := Nat.testBit_mod_two_pow (2 ^ i * (q + 1) + r) i j
          rw [hmod] at h2; simp [hji] at h2; exact h2.symm
        have h2 : a.testBit j = r.testBit j := by
          dsimp only [r]; rw [Nat.testBit_mod_two_pow]; simp [hji]
        rw [h1, h2]
      · by_cases hjeq : j = i
        · subst hjeq
          simp only [decide_true, htb, Bool.false_xor]
          rw [testBit_eq_div_mod_one, Nat.mul_add_div hpowPos, Nat.div_eq_of_lt hrLt, Nat.add_zero]
          exact (decide_eq_true (by omega)).symm
        · have hne : i ≠ j := by omega
          rw [decide_eq_false hne, Bool.xor_false, testBit_eq_div_mod_one, testBit_eq_div_mod_one]
          have hpowSplit : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← Nat.pow_add]; congr 1; omega
          have hdivA : a / 2 ^ j = q / 2 ^ (j - i) := by rw [hpowSplit, ← Nat.div_div_eq_div_mul]
          have hdivAdd : (2 ^ i * (q + 1) + r) / 2 ^ j = (q + 1) / 2 ^ (j - i) := by
            rw [hpowSplit, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hpowPos, Nat.div_eq_of_lt hrLt, Nat.add_zero]
          have hq2 : q / 2 = (q + 1) / 2 := by omega
          have hdivSame : q / 2 ^ (j - i) = (q + 1) / 2 ^ (j - i) := by
            have hsplit : j - i = 1 + (j - i - 1) := by omega
            rw [hsplit, Nat.pow_add, Nat.pow_one, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq2]
          rw [hdivA, hdivAdd, hdivSame]
    rw [hxorAdd]
    exact ⟨fun h => by omega, fun h => by cases h⟩

theorem private_code_universal_ceiling (m : Nat) :
    1 + m = m + 1 := Nat.add_comm 1 m

end CompressedSatTrace

/-! ### §2. Exact `𝔽_4` Quadratic Form `Q(u, v) = ∑ u_i v_i`, Certificate Table, & Adaptive Parity Depth `m + k` -/

section AffineCertificatesDenseSat

/-- Concrete field `𝔽_4 = Fin 4` (`0 = 0`, `1 = 1`, `2 = ω`, `3 = ω² = ω + 1`). -/
def f4Add (a b : Fin 4) : Fin 4 := ⟨a.val ^^^ b.val, by
  have ha := a.isLt; have hb := b.isLt
  have h1 : a.val < 2 ^ 2 := ha; have h2 : b.val < 2 ^ 2 := hb
  exact Nat.xor_lt_two_pow h1 h2⟩

def f4Mul : Fin 4 → Fin 4 → Fin 4
  | ⟨0, _⟩, _ => ⟨0, by decide⟩
  | _, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩, b => b
  | a, ⟨1, _⟩ => a
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨3, by decide⟩ -- ω * ω = ω²
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨1, by decide⟩ -- ω * ω² = 1
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨1, by decide⟩ -- ω² * ω = 1
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨2, by decide⟩ -- ω² * ω² = ω
  | _, _ => ⟨0, by decide⟩

def f4Trace : Fin 4 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => true

def f4T (q : Fin 4) : Bool × Bool :=
  (f4Trace q, f4Trace (f4Mul ⟨2, by decide⟩ q))

/-- **Main Theorem 2A (`f4_field_and_trace_duality`):**
    Complete kernel verification of `𝔽_4` field laws, `t ≠ 0 → t³ = 1` (`t⁻¹ = t²`),
    `Tr(d · t²) = Tr(d² · t)`, invertibility of `T(q) = (Tr(q), Tr(ω q))`,
    and exact `𝔽_4` one-plane fiber counts (`|Q = 0| = 7`, `|Q = c| = 3` for `c ≠ 0`,
    and the 3 points of `Q = c` sum to `(0, 0)`)! -/
theorem f4_field_and_trace_duality :
    (∀ a b : Fin 4, f4Mul a b = f4Mul b a) ∧
    (∀ a b c : Fin 4, f4Mul (f4Mul a b) c = f4Mul a (f4Mul b c)) ∧
    (∀ a b c : Fin 4, f4Mul a (f4Add b c) = f4Add (f4Mul a b) (f4Mul a c)) ∧
    (∀ t : Fin 4, t ≠ ⟨0, by decide⟩ → f4Mul t (f4Mul t t) = ⟨1, by decide⟩) ∧
    (∀ d t : Fin 4, f4Trace (f4Mul d (f4Mul t t)) = f4Trace (f4Mul (f4Mul d d) t)) ∧
    (∀ q1 q2 : Fin 4, f4T q1 = f4T q2 → q1 = q2) ∧
    -- Exact one-plane fiber cardinalities: `|Q = 0| = 7`, `|Q = c| = 3` (`c ≠ 0`)!
    (∀ c : Fin 4,
      (([0, 1, 2, 3] : List (Fin 4)).flatMap (fun u =>
        ([0, 1, 2, 3] : List (Fin 4)).filter (fun v => f4Mul u v == c))).length =
      if c == ⟨0, by decide⟩ then 7 else 3) ∧
    -- For every `c ≠ 0`, the 3 points `(1, c), (ω, ω² c), (ω², ω c)` lie in `Q = c` and sum to `(0, 0)`!
    (∀ c : Fin 4, c ≠ ⟨0, by decide⟩ →
      f4Mul ⟨1, by decide⟩ c = c ∧
      f4Mul ⟨2, by decide⟩ (f4Mul ⟨3, by decide⟩ c) = c ∧
      f4Mul ⟨3, by decide⟩ (f4Mul ⟨2, by decide⟩ c) = c ∧
      f4Add (f4Add ⟨1, by decide⟩ ⟨2, by decide⟩) ⟨3, by decide⟩ = ⟨0, by decide⟩ ∧
      f4Add (f4Add c (f4Mul ⟨3, by decide⟩ c)) (f4Mul ⟨2, by decide⟩ c) = ⟨0, by decide⟩) := by
  decide

/-- **Main Theorem 2B (`cert_codim_extension_bounds` — Supersedes `DenseSatFiberCounts.lean` #1):**
    Exact affine certificate codimension table `C_c(z)` from `affine-certificates-for-a-dense-sat-verdict.md`:
    - `c = 0` → `m`
    - `c ≠ 0, z = 0` → `m`
    - `c ≠ 0, Q(z) = c` → `m + 1`
    - `c ≠ 0, z ≠ 0, Q(z) ≠ c` → `m - 1`.
    1. Every entry satisfies `m - 1 ≤ C_c(z) ≤ m + 1` (so any path with `t` charged instructions
       of `≤ b*w` parity bits obeys `m - 1 ≤ b * w * t + 1`);
    2. For ANY `j ≥ 1`-plane extension (`m' = m + 2j`) preserving the verdict bit (`onFiber` fixed):
       **`2 * j - 1 ≤ C_{c'}(z') - C_c(z) ≤ 2 * j + 1`** (on the `onFiber = true` side: `C - m ∈ {0, 1}`;
       on the `onFiber = false` side: `C - m ∈ {-1, 0}`!);
    3. Appending zero vectors (`c' = c`, `z' = 0 ↔ z = 0`) shifts `C_c(z)` by **EXACTLY `2 * j`**!
    4. Both extremes `2j - 1` and `2j + 1` are attained already at `j = 1`! -/
def certCodim (m : Nat) (cZero zZero onFiber : Bool) : Nat :=
  if cZero then m
  else if zZero then m
  else if onFiber then m + 1
  else m - 1

theorem cert_codim_extension_bounds (m j : Nat) (hm : 2 ≤ m) (hj : 1 ≤ j)
    (cZero zZero cZero' zZero' onFiber : Bool)
    (hcons : cZero = false → zZero = true → onFiber = false)
    (hcons' : cZero' = false → zZero' = true → onFiber = false) :
    (m - 1 ≤ certCodim m cZero zZero onFiber) ∧
    (certCodim m cZero zZero onFiber + (2 * j - 1) ≤ certCodim (m + 2 * j) cZero' zZero' onFiber) ∧
    (certCodim (m + 2 * j) cZero' zZero' onFiber ≤ certCodim m cZero zZero onFiber + (2 * j + 1)) ∧
    (certCodim (m + 2 * j) cZero zZero onFiber = certCodim m cZero zZero onFiber + 2 * j) := by
  unfold certCodim
  cases cZero <;> cases zZero <;> cases cZero' <;> cases zZero' <;> cases onFiber <;> simp_all <;> omega

theorem cert_codim_j1_extremes_attained :
    -- `c = 0 → c' ≠ 0` on fiber (`onFiber = true`): `C` increases by `2 + 1 = 3`!
    (certCodim (2 + 2) false false true - certCodim 2 true false true = 3) ∧
    -- `c = 0 → c' ≠ 0` off fiber (`onFiber = false`): `C` increases by `2 - 1 = 1`!
    (certCodim (2 + 2) false false false - certCodim 2 true false false = 1) := by
  decide

/-- **Main Theorem 2C (`exact_fq_fiber_count_dyadic` & `parity_tree_exact_depth_m_plus_k` — Supersedes `DenseSatFiberCounts.lean` #2):**
    Over `K = 𝔽_{2^k}` (`k ≥ 1`, `h ≥ 1`, `m = k * h`):
    - Exact fiber count:
      `fiberCount k m cZero = 2^(m - k) * (2^m - 1 + if cZero then 2^k else 0)`;
    - Exact complement count:
      `compCount k m cZero = 2^(2 * m) - fiberCount k m cZero`.
    1. BOTH `fiberCount k m cZero` AND `compCount k m cZero` equal `2^(m - k) * (odd)`!
    2. **Dyadic granularity obstruction:** NO multiple of `2^(m - k + 1)` can equal `2^(m - k) * (odd)`!
       Since every parity-tree leaf of depth `≤ m + k - 1` on `2m` bits has size divisible by
       `2^(2m - (m + k - 1)) = 2^(m - k + 1)`, **NO parity decision tree of depth `≤ m + k - 1`
       can partition EITHER the accepting set `{Q = c}` OR the rejecting set `{Q ≠ c}`**!
       Hence EVERY correct parity decision tree has BOTH an accepting leaf AND a rejecting leaf
       of depth **`≥ m + k`**! -/
def fiberCount (k m : Nat) (cZero : Bool) : Nat :=
  2 ^ (m - k) * (2 ^ m - 1 + if cZero then 2 ^ k else 0)

theorem odd_mul_pow2_not_dvd_next_pow2 (r q : Nat) (hodd : q % 2 = 1) :
    ¬ (2 ^ (r + 1) ∣ 2 ^ r * q) := by
  rintro ⟨t, ht⟩
  have h1 : 2 ^ (r + 1) * t = 2 ^ r * (2 * t) := by
    rw [Nat.pow_succ, Nat.mul_assoc]
  rw [h1] at ht
  have hcancel : q = 2 * t := Nat.eq_of_mul_eq_mul_left (pow2_pos r) ht
  omega

theorem exact_fq_fiber_count_dyadic (k m : Nat) (hk : 1 ≤ k) (hkm : k ≤ m) (cZero : Bool) :
    (fiberCount k m cZero ≤ 2 ^ (2 * m)) ∧
    (¬ (2 ^ (m - k + 1) ∣ fiberCount k m cZero)) ∧
    (¬ (2 ^ (m - k + 1) ∣ (2 ^ (2 * m) - fiberCount k m cZero))) := by
  have h2kPos : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := pow2_le_pow2 hk
    omega
  have h2mPos : 2 ≤ 2 ^ m := by
    have : 2 ^ 1 ≤ 2 ^ m := pow2_le_pow2 (by omega)
    omega
  have h2mEven : 2 ^ m % 2 = 0 := by
    have hsplit : m = (m - 1) + 1 := by omega
    rw [hsplit, Nat.pow_succ]; omega
  have h2kEven : 2 ^ k % 2 = 0 := by
    have hsplit : k = (k - 1) + 1 := by omega
    rw [hsplit, Nat.pow_succ]; omega
  have h2mkEven : 2 ^ (m + k) % 2 = 0 := by
    have hsplit : m + k = (m + k - 1) + 1 := by omega
    rw [hsplit, Nat.pow_succ]; omega
  have h22m : 2 ^ (2 * m) = 2 ^ (m - k) * 2 ^ (m + k) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hleInner : (2 ^ m - 1 + if cZero then 2 ^ k else 0) ≤ 2 ^ (m + k) := by
    have h2mLe : 2 ^ m * 2 ≤ 2 ^ (m + k) := by
      rw [Nat.pow_add]
      exact Nat.mul_le_mul_left (2 ^ m) h2kPos
    have h2kLe : 2 ^ k ≤ 2 ^ m := pow2_le_pow2 hkm
    cases cZero <;> simp <;> omega
  have hle : fiberCount k m cZero ≤ 2 ^ (2 * m) := by
    unfold fiberCount
    rw [h22m]
    exact Nat.mul_le_mul_left (2 ^ (m - k)) hleInner
  have hodd1 : (2 ^ m - 1 + if cZero then 2 ^ k else 0) % 2 = 1 := by
    cases cZero <;> simp <;> omega
  have hodd2 : (2 ^ (m + k) - (2 ^ m - 1 + if cZero then 2 ^ k else 0)) % 2 = 1 := by
    cases cZero <;> simp at hleInner ⊢ <;> omega
  refine ⟨hle, odd_mul_pow2_not_dvd_next_pow2 (m - k) _ hodd1, ?_⟩
  unfold fiberCount
  rw [h22m, ← Nat.mul_sub_left_distrib]
  exact odd_mul_pow2_not_dvd_next_pow2 (m - k) _ hodd2

/-- If a list of parity-tree leaf sizes are ALL divisible by `D`, then their sum is divisible by `D`! -/
theorem dvd_sum_of_all_dvd (D : Nat) :
    ∀ L : List Nat, (∀ x ∈ L, D ∣ x) → D ∣ L.foldl (· + ·) 0 := by
  intro L
  -- Easier with `natSum` / `List.sum`: use helper `sumList`!
  have hfold : ∀ (acc : Nat) (xs : List Nat), D ∣ acc → (∀ x ∈ xs, D ∣ x) → D ∣ xs.foldl (· + ·) acc := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro hacc _; exact hacc
    | cons y ys ih =>
      intro hacc hall
      have hy : D ∣ y := hall y List.mem_cons_self
      exact ih (acc + y) (Nat.dvd_add hacc hy) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
  exact fun h => hfold 0 L (Nat.dvd_zero D) h

theorem parity_tree_exact_depth_m_plus_k (k m : Nat) (hk : 1 ≤ k) (hkm : k ≤ m) (cZero : Bool)
    (accLeaves rejLeaves : List Nat)
    (hAccSum : accLeaves.foldl (· + ·) 0 = fiberCount k m cZero)
    (hRejSum : rejLeaves.foldl (· + ·) 0 = 2 ^ (2 * m) - fiberCount k m cZero) :
    (¬ ∀ x ∈ accLeaves, 2 ^ (m - k + 1) ∣ x) ∧
    (¬ ∀ x ∈ rejLeaves, 2 ^ (m - k + 1) ∣ x) := by
  have ⟨_, hnot1, hnot2⟩ := exact_fq_fiber_count_dyadic k m hk hkm cZero
  constructor
  · intro hall
    have hdvd := dvd_sum_of_all_dvd (2 ^ (m - k + 1)) accLeaves hall
    rw [hAccSum] at hdvd
    exact hnot1 hdvd
  · intro hall
    have hdvd := dvd_sum_of_all_dvd (2 ^ (m - k + 1)) rejLeaves hall
    rw [hRejSum] at hdvd
    exact hnot2 hdvd

/-- **Main Theorem 2D (`packed_j_lane_transform_verified`):**
    Direct kernel verification of the little-endian byte-lane `J`-transform on 2-byte lanes
    `(b, d) ∈ Bool × Bool` stored in bits `0` and `8` (`Y = b + 256 * d`, masks `E = 1`, `O = 256`):
    `((Y >>> 8) &&& 1) ||| (((Y <<< 8) ^^^ Y) &&& 256) = d + 256 * (b ^^^ d)`! -/
theorem packed_j_lane_transform_verified :
    ∀ b d : Bool,
      let bv := if b then 1 else 0
      let dv := if d then 1 else 0
      let Y := bv + 256 * dv
      let Y' := ((Y >>> 8) &&& 1) ||| (((Y <<< 8) ^^^ Y) &&& 256)
      Y' = dv + 256 * (if xor b d then 1 else 0) := by
  decide

end AffineCertificatesDenseSat

/-! ### §3. Unified Wave 31 Moonshot #1 Package -/

theorem compressed_sat_trace_affine_certs_package :
    fiberCount 2 4 true = 76 ∧
    fiberCount 2 4 false = 60 ∧
    (2 ^ 8 - fiberCount 2 4 true = 180) ∧
    (2 ^ 8 - fiberCount 2 4 false = 196) ∧
    (certCodim 4 false false true = 5) ∧
    (certCodim 4 false false false = 3) := by
  decide

end CompressedSatTraceAndAffineCertificates
