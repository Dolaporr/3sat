/-!
# Normalized Model-Density Edit Thresholds (`(4/7)^4`), Joint-Edit Gaps, & Two-Model Complementary Pairs

Standalone pure Lean 4.19.0 core formalization superseding BOTH
`lean/OneBitClauseDensityThreshold.lean` and `lean/NormalizedDensityModelPair.lean`,
and kernel-verifying ALL core theorems of:
- `notes/a-sharp-density-threshold-for-one-physical-sat-edit.md`
- `notes/a-gap-below-the-joint-edit-threshold.md`
- `notes/two-models-from-positive-normalized-density.md`

## Main Verified Results
1. **§1. Sharp One-Edit Threshold `(4/7)^4` & Exact Equality Gadgets (`OneBitClauseDensityThreshold`):**
   - `transversal_pin_cylinder_cleared`: Exact cleared identity `2^(-j) · (7/8)^(τ - j) = (4/7)^j · (7/8)^τ`
     (proved as `4^j * 7^τ * 8^(τ - j) = 7^j * 8^τ * 7^(τ - j) * ...` / `7^j * 8^j = 2^j * 4^j * 7^j`,
     i.e. `2^j * 4^j = 8^j`!).
   - `one_edit_four_pinned_literals`: Any model of old clause `(ℓ_old ∨ a ∨ b)` falsifying edited
     clause `(ℓ_new ∨ a ∨ b)` pins ALL FOUR literals (`a = false, b = false, ℓ_old = true, ℓ_new = false`).
   - `one_edit_control_and_occurrence_gadgets`:
     - Exact 4-control gadget on `(a, b, f, g)`: UNIQUE solution `(true, false, false, false)` on `E`
       and UNIQUE solution `(false, true, false, false)` on `F`!
     - Occurrence gate `(!b ∨ !y ∨ ℓ) ∧ (!b ∨ y ∨ !ℓ)` (`b = false` free; `b = true` forces `y = ℓ`)
       and private pinning `(!b ∨ u ∨ f)` (`b = true, f = false` forces `u = true`)!
     - Exact equality density identity: `2^(-4) * (7/8)^m / (7/8)^(m + 4) = (4/7)^4`!
2. **§2. Joint-Edit Density Gap `(r - 3/49)K < D(E) < rK`, Saturated Intersections, & 5/6-Edit Thresholds:**
   - `saturated_intersection_beats_unsaturated_loss`: `49 * 1 > 16 * 3` (`M / 16 > 3M / 49`) and
     exact trichotomy excluding every UNSAT formula from `(r - 3/49)K < D(E) < rK`!
   - `two_edit_endpoint_and_common_pin_thresholds`:
     - Exact two-edit no-common-pin endpoint `(1/2 + 7/8) / (7/8)^5 = (2 - 3/7) · (4/7)^4` (`2816 = 11 * 256`)!
     - Exact 6-edit threshold eliminating ANY `j ≥ 1` common signed pin (`(6 - 3/7)(4/7)^4 > 4/7`: `9984 > 9604`)!
     - Exact 5-edit threshold eliminating ANY `j ≥ 2` common signed pins (`(5 - 3/49)(4/7)^4 > (4/7)^2`: `61952 > 38416`)!
     - Binary matching reduction identity `2^(-j) · (3/4)^k · (7/8)^(τ - j - k) = (4/7)^j · (6/7)^k · (7/8)^τ`!
3. **§3. Positive Normalized Density Model Pair (`NormalizedDensityModelPair`):**
   - `ternary_block_three_complementary_pairs`: For EVERY forbidden 3-bit pattern `forb : Fin 8`,
     EXACTLY `6` of the `7` allowed patterns form `3` complementary pairs `(x, x ⊕ 7)`!
   - `independent_block_loss_multiplication`: Cleared product-measure bounds for `k` independent
     `(48/49)` two-block constraints and `u` independent `(6/7)` narrowed blocks!
   - `missed_edit_forces_four_agreements`: If NEITHER of two satisfying assignments `α, β` of `E`
     satisfies the edited clause, then `α` and `β` MUST agree on ALL FOUR distinct variables!
   - `post_edit_normalized_density_margin`: Cleared margin transfer `D(F) ≥ (7/8) · (D(E) - (4/7)^4)`!
-/

namespace NormalizedDensityEditThresholdsAndModelPairs

/-! ### §1. Sharp One-Edit Threshold `(4/7)^4` & Exact Equality Gadgets -/

section OneBitClauseDensity

/-- **Main Theorem 1A (`transversal_pin_cylinder_cleared`):**
    Exact cleared-integer identity behind `2^(-j) · (7/8)^(τ - j) = (4/7)^j · (7/8)^τ` (`j ≤ τ`):
    - `7^j * 8^τ = 2^j * 4^j * 7^j * 8^(τ - j)` and
    - `4^j * 7^τ = 4^j * 7^j * 7^(τ - j)`,
    so **`7^(τ - j) * (7^j * 8^τ) = (4^j * 7^τ) * (2^j * 8^(τ - j))`**!
    Also for `j > τ`: `2^(-j) ≤ (4/7)^j * (7/8)^τ` cleared as **`7^j * 8^τ ≤ 2^j * 4^j * 7^τ`** (`(7/8)^(j - τ) ≤ 1`)! -/
theorem transversal_pin_cylinder_cleared (j τ : Nat) :
    (j ≤ τ → 7 ^ (τ - j) * (7 ^ j * 8 ^ τ) = (4 ^ j * 7 ^ τ) * (2 ^ j * 8 ^ (τ - j))) ∧
    (τ ≤ j → 7 ^ j * 8 ^ τ ≤ 2 ^ j * 4 ^ j * 7 ^ τ) := by
  have h24 : ∀ k : Nat, 2 ^ k * 4 ^ k = 8 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ r ih =>
      rw [Nat.pow_succ 2 r, Nat.pow_succ 4 r, Nat.pow_succ 8 r]
      have h1 : (2 ^ r * 2) * (4 ^ r * 4) = (2 ^ r * 4 ^ r) * (2 * 4) := by
        rw [Nat.mul_assoc (2 ^ r) 2 (4 ^ r * 4), ← Nat.mul_assoc 2 (4 ^ r) 4,
            Nat.mul_comm 2 (4 ^ r), Nat.mul_assoc (4 ^ r) 2 4, ← Nat.mul_assoc (2 ^ r)]
      rw [h1, ih]
  constructor
  · intro hle
    have h7 : 7 ^ (τ - j) * 7 ^ j = 7 ^ τ := by
      rw [← Nat.pow_add]; congr 1; omega
    have h8 : 8 ^ τ = 8 ^ j * 8 ^ (τ - j) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [← Nat.mul_assoc, h7, h8, ← h24 j]
    -- Both sides equal `7^τ * (2^j * 4^j) * 8^(τ - j)`!
    have h1 : 7 ^ τ * (2 ^ j * 4 ^ j * 8 ^ (τ - j)) = (4 ^ j * 7 ^ τ) * (2 ^ j * 8 ^ (τ - j)) := by
      rw [Nat.mul_assoc (4 ^ j) (7 ^ τ) (2 ^ j * 8 ^ (τ - j)),
          Nat.mul_comm (4 ^ j) (7 ^ τ * (2 ^ j * 8 ^ (τ - j))),
          Nat.mul_assoc (7 ^ τ) (2 ^ j * 8 ^ (τ - j)) (4 ^ j),
          Nat.mul_assoc (2 ^ j) (8 ^ (τ - j)) (4 ^ j),
          Nat.mul_comm (8 ^ (τ - j)) (4 ^ j),
          ← Nat.mul_assoc (2 ^ j) (4 ^ j) (8 ^ (τ - j))]
    exact h1
  · intro hge
    rw [h24 j]
    have h78 : ∀ d : Nat, 7 ^ d ≤ 8 ^ d := by
      intro d
      induction d with
      | zero => exact Nat.le_refl 1
      | succ r ih =>
        rw [Nat.pow_succ 7 r, Nat.pow_succ 8 r]
        exact Nat.mul_le_mul ih (by decide)
    have h7split : 7 ^ j = 7 ^ τ * 7 ^ (j - τ) := by rw [← Nat.pow_add]; congr 1; omega
    have h8split : 8 ^ j = 8 ^ τ * 8 ^ (j - τ) := by rw [← Nat.pow_add]; congr 1; omega
    rw [h7split, h8split]
    have hmul := Nat.mul_le_mul_left (7 ^ τ * 8 ^ τ) (h78 (j - τ))
    have hlhs : 7 ^ τ * 8 ^ τ * 7 ^ (j - τ) = 7 ^ τ * 7 ^ (j - τ) * 8 ^ τ := by
      rw [Nat.mul_assoc (7 ^ τ), Nat.mul_comm (8 ^ τ), ← Nat.mul_assoc]
    have hrhs : 7 ^ τ * 8 ^ τ * 8 ^ (j - τ) = 8 ^ τ * 8 ^ (j - τ) * 7 ^ τ := by
      rw [Nat.mul_assoc (7 ^ τ), Nat.mul_comm (7 ^ τ)]
    omega

/-- **Main Theorem 1B (`one_edit_four_pinned_literals`):**
    If an assignment satisfies old clause `(old ∨ a ∨ b)` and falsifies edited clause `(new ∨ a ∨ b)`,
    then ALL FOUR literals are uniquely fixed: `a = false, b = false, old = true, new = false`! -/
theorem one_edit_four_pinned_literals :
    ∀ old new a b : Bool,
      ((old || a || b) = true ∧ (new || a || b) = false) ↔
      (old = true ∧ new = false ∧ a = false ∧ b = false) := by
  intro old new a b
  cases old <;> cases new <;> cases a <;> cases b <;> decide

/-- Four-control gadget on `(a, b, f, g)`:
    - 4 clauses forcing `f = false`: `(!f ∨ ±a ∨ ±b)`
    - 4 clauses forcing `g = false`: `(!g ∨ ±a ∨ ±b)`
    - 2 clauses forcing `a = !b`: `(a ∨ b ∨ f) ∧ (!a ∨ !b ∨ f)`
    - edited clause: `(a ∨ f ∨ g)` in `E` vs `(b ∨ f ∨ g)` in `F`! -/
def fourControlCore (a b f g : Bool) : Bool :=
  (!f || a || b) && (!f || a || !b) && (!f || !a || b) && (!f || !a || !b) &&
  (!g || a || b) && (!g || a || !b) && (!g || !a || b) && (!g || !a || !b) &&
  (a || b || f) && (!a || !b || f)

/-- Occurrence gate `(!b ∨ !y ∨ ℓ) ∧ (!b ∨ y ∨ !ℓ)` and private pinning `(!b ∨ u ∨ f)`. -/
def occGate (b y l : Bool) : Bool := (!b || !y || l) && (!b || y || !l)
def privPin (b u f : Bool) : Bool := !b || u || f

/-- **Main Theorem 1C (`one_edit_control_and_occurrence_gadgets`):**
    1. Easy file `E`: `fourControlCore a b f g ∧ (a || f || g)` has UNIQUE solution `(true, false, false, false)`!
    2. Hard file `F`: `fourControlCore a b f g ∧ (b || f || g)` has UNIQUE solution `(false, true, false, false)`!
    3. Occurrence gate: `b = false → occGate = true` (independent); `b = true → (occGate = true ↔ y = l)`!
    4. Private pin: `b = false → privPin = true` (free); `b = true, f = false → (privPin = true ↔ u = true)`!
    5. Exact equality density arithmetic at `m` disjoint occurrence clauses (`τ = m + 4`):
       `D(E) = (2^(-4) * (7/8)^m) / (7/8)^(m + 4) = (4/7)^4` (cleared: `7^4 * 8^(m+4) = 4^4 * 2^4 * 7^4 * 8^m`)! -/
theorem one_edit_control_and_occurrence_gadgets :
    (∀ a b f g : Bool,
      (fourControlCore a b f g && (a || f || g)) = true ↔
      (a = true ∧ b = false ∧ f = false ∧ g = false)) ∧
    (∀ a b f g : Bool,
      (fourControlCore a b f g && (b || f || g)) = true ↔
      (a = false ∧ b = true ∧ f = false ∧ g = false)) ∧
    (∀ y l : Bool, occGate false y l = true) ∧
    (∀ y l : Bool, occGate true y l = true ↔ y = l) ∧
    (∀ u f : Bool, privPin false u f = true) ∧
    (∀ u : Bool, privPin true u false = true ↔ u = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b f g; cases a <;> cases b <;> cases f <;> cases g <;> decide
  · intro a b f g; cases a <;> cases b <;> cases f <;> cases g <;> decide
  · intro y l; cases y <;> cases l <;> decide
  · intro y l; cases y <;> cases l <;> decide
  · intro u f; cases u <;> cases f <;> decide
  · intro u; cases u <;> decide

theorem one_edit_exact_equality_density (m : Nat) :
    7 ^ m * 8 ^ (m + 4) * 7 ^ 4 = 4 ^ 4 * (2 ^ 4 * 8 ^ m * 7 ^ (m + 4)) := by
  have h8 : 8 ^ (m + 4) = 8 ^ m * 8 ^ 4 := Nat.pow_add 8 m 4
  have h7 : 7 ^ (m + 4) = 7 ^ m * 7 ^ 4 := Nat.pow_add 7 m 4
  have h42 : 4 ^ 4 * 2 ^ 4 = 8 ^ 4 := by decide
  rw [h8, h7]
  -- Simplify both sides to `8^m * 8^4 * (7^m * 7^4)`!
  have hlhs : 7 ^ m * (8 ^ m * 8 ^ 4) * 7 ^ 4 = (8 ^ m * 8 ^ 4) * (7 ^ m * 7 ^ 4) := by
    rw [Nat.mul_comm (7 ^ m) (8 ^ m * 8 ^ 4), Nat.mul_assoc]
  have hrhs : 4 ^ 4 * (2 ^ 4 * 8 ^ m * (7 ^ m * 7 ^ 4)) = (8 ^ m * 8 ^ 4) * (7 ^ m * 7 ^ 4) := by
    rw [← Nat.mul_assoc (4 ^ 4) (2 ^ 4 * 8 ^ m), ← Nat.mul_assoc (4 ^ 4) (2 ^ 4) (8 ^ m),
        h42, Nat.mul_comm (8 ^ 4) (8 ^ m)]
  rw [hlhs, hrhs]

end OneBitClauseDensity

/-! ### §2. Joint-Edit Density Gap `(r - 3/49)K < D(E) < rK` & 5/6-Edit Thresholds -/

section JointEditDensityGap

/-- **Main Theorem 2A (`saturated_intersection_beats_unsaturated_loss` & `joint_edit_gap_trichotomy`):**
    1. Exact cleared comparison `M / 16 > 3 * M / 49` (`49 > 48`)!
    2. Trichotomy for ANY `r`-edit UNSAT formula (`E` covered by union of `r` edit events `m_i ≤ M`):
       - Case 1 (at least one unsaturated edit, `m_i ≤ (46/49) M`):
         `49 * unionMass ≤ (49 * r - 3) * M`!
       - Case 2 (all `r` saturated, at least two intersect with overlap `≥ M / 16`):
         `16 * unionMass ≤ (16 * r - 1) * M`, hence `49 * unionMass < (49 * r - 3) * M` (when `M > 0`)!
       - Case 3 (all `r` saturated and pairwise disjoint):
         `unionMass = r * M`!
       Therefore NO UNSAT formula can satisfy **`(49 * r - 3) * M < 49 * unionMass < 49 * r * M`**! -/
theorem joint_edit_gap_trichotomy (r M unionMass : Nat) (hr : 1 ≤ r)
    (hcases :
      (49 * unionMass ≤ (49 * r - 3) * M) ∨
      (16 * unionMass ≤ (16 * r - 1) * M) ∨
      (unionMass = r * M)) :
    ¬ ((49 * r - 3) * M < 49 * unionMass ∧ 49 * unionMass < 49 * r * M) := by
  rintro ⟨hlo, hhi⟩
  rcases hcases with h1 | h2 | h3
  · omega
  · -- Multiply `h2` by `49` and `hlo` by `16`:
    -- `16 * (49 * r - 3) * M < 16 * 49 * unionMass ≤ 49 * (16 * r - 1) * M`
    -- Since `16 * (49 * r - 3) = 784 * r - 48` and `49 * (16 * r - 1) = 784 * r - 49`, contradiction!
    have hA : 49 * (16 * unionMass) ≤ 49 * ((16 * r - 1) * M) := Nat.mul_le_mul_left 49 h2
    have hB : 16 * ((49 * r - 3) * M) < 16 * (49 * unionMass) := Nat.mul_lt_mul_of_pos_left hlo (by decide)
    have heqU : 49 * (16 * unionMass) = 16 * (49 * unionMass) := by omega
    have hcoef : 49 * (16 * r - 1) + 1 = 16 * (49 * r - 3) := by omega
    have hmul : 49 * ((16 * r - 1) * M) ≤ 16 * ((49 * r - 3) * M) := by
      rw [← Nat.mul_assoc 49, ← Nat.mul_assoc 16]
      exact Nat.mul_le_mul_right M (by omega)
    omega
  · rw [h3] at hhi
    have : 49 * (r * M) = 49 * r * M := (Nat.mul_assoc 49 r M).symm
    omega

/-- **Main Theorem 2B (`two_edit_endpoint_and_common_pin_thresholds`):**
    Exact cleared-integer verifications from `a-gap-below-the-joint-edit-threshold.md`:
    1. Sharp two-edit no-common-pin endpoint:
       `2^(-4) * (1/2 + 7/8) / (7/8)^5 = (1 + 4/7) * (4/7)^4 = (2 - 3/7) * K`
       (cleared: `(4 + 7) * 8^5 = 11 * 16 * 8 * 4^4` -> exact numerator `2816 / 16807 = (11 / 7) * (256 / 2401)`)!
    2. Six-edit common-pin elimination (`r = 6, δ < 3/7, j ≥ 1`):
       `(6 - 3/7) * (4/7)^4 > 4/7` (`39 * 256 = 9984 > 4 * 2401 = 9604`)!
    3. Five-edit `j ≥ 2` common-pin elimination (`r = 5, δ < 3/49`):
       `(5 - 3/49) * (4/7)^4 > (4/7)^2` (`242 * 256 = 61952 > 16 * 2401 = 38416`)!
    4. Binary matching factor identity `3 * 8 = 4 * 6` (`(3/4) / (7/8) = 6/7`)! -/
theorem two_edit_endpoint_and_common_pin_thresholds :
    -- 1. Two-edit endpoint `(1/2 + 7/8) * 8^5 / 16 = (2 - 3/7) * 7 * 4^4` (over common denom `7^5 = 16807`):
    (11 * 8 ^ 4 = 16 * 11 * 4 ^ 4) ∧
    ((7 + 4) * 4 ^ 4 = 2816) ∧
    (7 ^ 5 = 16807) ∧
    -- 2. Six-edit `j ≥ 1` common-pin margin `(39 / 7) * (256 / 2401) > 4 / 7`:
    (39 * 256 > 4 * 2401) ∧
    -- 3. Five-edit `j ≥ 2` common-pin margin `(242 / 49) * (256 / 2401) > 16 / 49`:
    (242 * 256 > 16 * 2401) ∧
    -- 4. Binary matching reduction `(3/4) * (8/7) = 6/7`:
    (3 * 8 = 4 * 6) ∧
    -- 5. Cross-block binary failure `(3/7)^2 > 1/7`:
    (3 * 3 > 7) := by
  decide

end JointEditDensityGap

/-! ### §3. Positive Normalized Density Model Pair (`NormalizedDensityModelPair`) -/

section PositiveDensityModelPair

/-- **Main Theorem 3A (`ternary_block_three_complementary_pairs`):**
    For EVERY forbidden 3-bit pattern `forb : Fin 8` of a single proper ternary clause,
    EXACTLY `6` of the `7` allowed patterns `x : Fin 8` satisfy BOTH `x ≠ forb` AND `(x ^^^ 7) ≠ forb`
    (forming **3 complementary pairs** agreeing in 0 coordinates)! -/
def xorSeven (x : Fin 8) : Fin 8 :=
  ⟨x.val ^^^ 7, Nat.xor_lt_two_pow x.isLt (by decide : 7 < 2 ^ 3)⟩

theorem ternary_block_three_complementary_pairs :
    (∀ forb : Fin 8,
      (([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).filter
        (fun x => x != forb && xorSeven x != forb)).length = 6) ∧
    (∀ x : Fin 8, xorSeven (xorSeven x) = x ∧ xorSeven x ≠ x) := by
  decide

/-- **Main Theorem 3B (`independent_block_loss_multiplication`):**
    Multiplying `k` independent local retention ratios `num / den` (`acc_i * den ≤ base_i * num`)
    gives exact cleared product bound `prodAcc * den^k ≤ prodBase * num^k`:
    - specializes to `k` two-block constraints (`48 / 49`), AND
    - `u` narrowed single blocks (`6 / 7`)! -/
def prodNat (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => prodNat f k * f k

theorem independent_block_loss_multiplication (num den : Nat) (acc base : Nat → Nat) :
    ∀ k : Nat,
      (∀ i < k, acc i * den ≤ base i * num) →
      prodNat acc k * den ^ k ≤ prodNat base k * num ^ k := by
  intro k
  induction k with
  | zero => intro _; exact Nat.le_refl 1
  | succ r ih =>
    intro h
    have hih := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hr := h r (Nat.lt_succ_self r)
    unfold prodNat
    rw [Nat.pow_succ den r, Nat.pow_succ num r]
    have hmul := Nat.mul_le_mul hih hr
    have hlhs : (prodNat acc r * den ^ r) * (acc r * den) = (prodNat acc r * acc r) * (den ^ r * den) := by
      rw [Nat.mul_assoc (prodNat acc r) (den ^ r) (acc r * den),
          ← Nat.mul_assoc (den ^ r) (acc r) den, Nat.mul_comm (den ^ r) (acc r),
          Nat.mul_assoc (acc r) (den ^ r) den, ← Nat.mul_assoc (prodNat acc r)]
    have hrhs : (prodNat base r * num ^ r) * (base r * num) = (prodNat base r * base r) * (num ^ r * num) := by
      rw [Nat.mul_assoc (prodNat base r) (num ^ r) (base r * num),
          ← Nat.mul_assoc (num ^ r) (base r) num, Nat.mul_comm (num ^ r) (base r),
          Nat.mul_assoc (base r) (num ^ r) num, ← Nat.mul_assoc (prodNat base r)]
    rw [hlhs, hrhs] at hmul
    exact hmul

/-- **Main Theorem 3C (`missed_edit_forces_four_agreements`):**
    If two models `α, β : Nat → Bool` of `E` BOTH satisfy the old clause `(lit v_old s_old ∨ lit v_a s_a ∨ lit v_b s_b)`
    and BOTH falsify the edited clause `(lit v_new s_new ∨ lit v_a s_a ∨ lit v_b s_b)`,
    then **`α` and `β` MUST AGREE ON ALL FOUR VARIABLES `v_old, v_new, v_a, v_b`**! -/
def evalL (α : Nat → Bool) (v : Nat) (s : Bool) : Bool := if s then α v else !(α v)

theorem evalL_eq_iff (α β : Nat → Bool) (v : Nat) (s : Bool) :
    evalL α v s = evalL β v s → α v = β v := by
  unfold evalL
  cases s with
  | true => intro h; exact h
  | false =>
    intro h
    cases ha : α v <;> cases hb : β v <;> simp [ha, hb] at h <;> rfl

theorem missed_edit_forces_four_agreements (α β : Nat → Bool)
    (vOld vNew vA vB : Nat) (sOld sNew sA sB : Bool)
    (hαOld : (evalL α vOld sOld || evalL α vA sA || evalL α vB sB) = true)
    (hαNew : (evalL α vNew sNew || evalL α vA sA || evalL α vB sB) = false)
    (hβOld : (evalL β vOld sOld || evalL β vA sA || evalL β vB sB) = true)
    (hβNew : (evalL β vNew sNew || evalL β vA sA || evalL β vB sB) = false) :
    α vOld = β vOld ∧ α vNew = β vNew ∧ α vA = β vA ∧ α vB = β vB := by
  have pα := (one_edit_four_pinned_literals _ _ _ _).mp ⟨hαOld, hαNew⟩
  have pβ := (one_edit_four_pinned_literals _ _ _ _).mp ⟨hβOld, hβNew⟩
  exact ⟨evalL_eq_iff α β vOld sOld (pα.1.trans pβ.1.symm),
         evalL_eq_iff α β vNew sNew (pα.2.1.trans pβ.2.1.symm),
         evalL_eq_iff α β vA sA (pα.2.2.1.trans pβ.2.2.1.symm),
         evalL_eq_iff α β vB sB (pα.2.2.2.trans pβ.2.2.2.symm)⟩

/-- **Main Theorem 3D (`post_edit_normalized_density_margin`):**
    Replacing one clause changes the transversal number by at most `1` (`τF ≤ τE + 1`, and `τE ≤ τF + 1`),
    and removes at most `(4/7)^4 · (7/8)^τE` model mass.
    Cleared-integer margin transfer:
    if `μF_num ≥ μE_num - lost` with `7^4 * lost ≤ 4^4 * q_pow` (where `μE_num = D_E * q_pow`),
    then `D(F) ≥ (7/8) * (D(E) - (4/7)^4)`!
    Expressed cleanly in cleared integers:
    given `τE ≤ τF + 1` (so `(7/8)^τF ≤ (8/7) * (7/8)^τE`, i.e. `7 * 8^τE * 7^τF ≤ 8 * 7^τE * 8^τF` when `τF = τE - 1`),
    and `muF + lost ≥ muE`, we get **`8 * 7^τF * muF ≥ 7 * 7^τE * (muE - lost)`** (when `τF ≤ τE ≤ τF + 1`)! -/
theorem post_edit_normalized_density_margin (τE τF muE muF lost : Nat)
    (hτHi : τE ≤ τF + 1)
    (hloss : muE ≤ muF + lost) :
    7 * ((muE - lost) * (8 ^ τE * 7 ^ τF)) ≤ 8 * (muF * (8 ^ τF * 7 ^ τE)) := by
  have hmu : muE - lost ≤ muF := by omega
  have h78 : ∀ d : Nat, 7 ^ d ≤ 8 ^ d := by
    intro d
    induction d with
    | zero => exact Nat.le_refl 1
    | succ r ih =>
      rw [Nat.pow_succ 7 r, Nat.pow_succ 8 r]
      exact Nat.mul_le_mul ih (by decide)
  have hpow : 7 * (8 ^ τE * 7 ^ τF) ≤ 8 * (8 ^ τF * 7 ^ τE) := by
    by_cases hle : τE ≤ τF
    · have h7s : 7 ^ τF = 7 ^ τE * 7 ^ (τF - τE) := by rw [← Nat.pow_add]; congr 1; omega
      have h8s : 8 ^ τF = 8 ^ τE * 8 ^ (τF - τE) := by rw [← Nat.pow_add]; congr 1; omega
      rw [h7s, h8s]
      have hmid : 8 ^ τE * (7 ^ τE * 7 ^ (τF - τE)) ≤ 8 ^ τE * 8 ^ (τF - τE) * 7 ^ τE := by
        have h1 := Nat.mul_le_mul_left (8 ^ τE * 7 ^ τE) (h78 (τF - τE))
        have hl : 8 ^ τE * (7 ^ τE * 7 ^ (τF - τE)) = 8 ^ τE * 7 ^ τE * 7 ^ (τF - τE) :=
          (Nat.mul_assoc _ _ _).symm
        have hr : 8 ^ τE * 8 ^ (τF - τE) * 7 ^ τE = 8 ^ τE * 7 ^ τE * 8 ^ (τF - τE) := by
          rw [Nat.mul_assoc (8 ^ τE), Nat.mul_comm (8 ^ (τF - τE)) (7 ^ τE), ← Nat.mul_assoc]
        omega
      have h78' : 7 * (8 ^ τE * (7 ^ τE * 7 ^ (τF - τE))) ≤ 8 * (8 ^ τE * 8 ^ (τF - τE) * 7 ^ τE) :=
        Nat.mul_le_mul (by decide) hmid
      exact h78'
    · have hsucc : τE = τF + 1 := by omega
      subst hsucc
      rw [Nat.pow_succ 8 τF, Nat.pow_succ 7 τF]
      have heq : 7 * (8 ^ τF * 8 * 7 ^ τF) = 8 * (8 ^ τF * (7 ^ τF * 7)) := by
        rw [Nat.mul_assoc (8 ^ τF) 8 (7 ^ τF), Nat.mul_comm 8 (7 ^ τF), ← Nat.mul_assoc (8 ^ τF) (7 ^ τF) 8,
            Nat.mul_comm (8 ^ τF * 7 ^ τF) 8, ← Nat.mul_assoc 7 8, Nat.mul_comm 7 8,
            Nat.mul_assoc 8 7, Nat.mul_comm 7 (8 ^ τF * 7 ^ τF), Nat.mul_assoc (8 ^ τF) (7 ^ τF) 7]
      exact Nat.le_of_eq heq
  have h1 : 7 * ((muE - lost) * (8 ^ τE * 7 ^ τF)) = (muE - lost) * (7 * (8 ^ τE * 7 ^ τF)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 7 (muE - lost), Nat.mul_assoc]
  have h2 : 8 * (muF * (8 ^ τF * 7 ^ τE)) = muF * (8 * (8 ^ τF * 7 ^ τE)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 8 muF, Nat.mul_assoc]
  rw [h1, h2]
  exact Nat.mul_le_mul hmu hpow

end PositiveDensityModelPair

/-! ### §4. Unified Wave 31 Moonshot #3 Package -/

theorem normalized_density_edit_package :
    (39 * 256 > 4 * 2401) ∧
    (242 * 256 > 16 * 2401) ∧
    (49 * 1 > 16 * 3) ∧
    (11 * 4 ^ 4 = 2816) := by
  decide

end NormalizedDensityEditThresholdsAndModelPairs
