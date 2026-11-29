/-
  ReadOnlyTwoLoadTwoAluExclusion.lean

  Formal core lemmas excluding the two read-only two-load OPEN six-instruction classes:
    - L2S0A2B2 C:ALAL (720 labeled, 8 fine classes)
    - L2S0A2B2 C:AALL (1,440 labeled, 14 fine classes)
  at every fixed word-width coefficient 1 <= D < 2 (including standard D = 1),
  advancing the 1,019-class six-instruction map from 1,005/0/14 to 1,007/0/12.

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace ReadOnlyTwoLoadTwoAlu

/-! ## 1. Mod-4 arithmetic and bitwise invariants -/

/-- The low two bits of a natural number are equal (either 00 or 11 mod 4). -/
def EqualLow2 (n : Nat) : Prop := n % 4 = 0 ∨ n % 4 = 3

/-- Every base-3 DIMACS digit/header/space byte ('0', '4', '8', ' ', 'p', NUL) is 0 mod 4. -/
theorem dimacs_zero_mod4_bytes :
    (0 % 4 = 0) ∧ (32 % 4 = 0) ∧ (48 % 4 = 0) ∧ (52 % 4 = 0) ∧ (56 % 4 = 0) ∧ (112 % 4 = 0) := by
  decide

/-- Modular arithmetic (+, -, revSub, *) mod Q (for Q > 0 and 4 | Q) preserves 0 mod 4. -/
theorem add_modQ_mod4_zero (Q a b : Nat) (hQ : Q % 4 = 0) (ha : a % 4 = 0) (hb : b % 4 = 0) :
    ((a + b) % Q) % 4 = 0 := by
  have h4 : 4 ∣ Q := Nat.dvd_of_mod_eq_zero hQ
  rw [Nat.mod_mod_of_dvd _ h4]
  omega

theorem sub_modQ_mod4_zero (Q a b : Nat) (hQpos : 0 < Q) (hQ : Q % 4 = 0)
    (ha : a % 4 = 0) (hb : b % 4 = 0) :
    ((a + (Q - b % Q)) % Q) % 4 = 0 := by
  have h4 : 4 ∣ Q := Nat.dvd_of_mod_eq_zero hQ
  have hbQ : (b % Q) % 4 = 0 := by
    rw [Nat.mod_mod_of_dvd _ h4]
    exact hb
  have hlt : b % Q < Q := Nat.mod_lt b hQpos
  rw [Nat.mod_mod_of_dvd _ h4]
  omega

theorem mul_modQ_mod4_zero (Q a b : Nat) (hQ : Q % 4 = 0) (ha : a % 4 = 0) :
    ((a * b) % Q) % 4 = 0 := by
  have h4 : 4 ∣ Q := Nat.dvd_of_mod_eq_zero hQ
  rw [Nat.mod_mod_of_dvd _ h4]
  have hda : 4 ∣ a := Nat.dvd_of_mod_eq_zero ha
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hda b)

/-- A 4-bit bitwise truth table applied bit-by-bit to a 2-bit pair (a, b) in Fin 4. -/
def applyBitwise2 (tt : Fin 16) (a b : Fin 4) : Fin 4 :=
  let b0 := (tt.val / (2 ^ (2 * (a.val % 2) + (b.val % 2)))) % 2
  let b1 := (tt.val / (2 ^ (2 * ((a.val / 2) % 2) + ((b.val / 2) % 2)))) % 2
  ⟨b0 + 2 * b1, by omega⟩

/-- Every binary bitwise truth table preserves equal low 2 bits ({0, 3} mod 4). -/
theorem bitwise2_preserves_equal_low2 :
    ∀ (tt : Fin 16) (a b : Fin 4),
      (a.val = 0 ∨ a.val = 3) → (b.val = 0 ∨ b.val = 3) →
      ((applyBitwise2 tt a b).val = 0 ∨ (applyBitwise2 tt a b).val = 3) := by
  decide

/-- Values in {0, 3} mod 4 never hit residue 1 or 2 mod 4. -/
theorem equal_low2_misses_1_and_2 (n : Nat) (h : EqualLow2 n) : n % 4 ≠ 1 ∧ n % 4 ≠ 2 := by
  rcases h with h0 | h3 <;> omega

/-- Values with n % 4 = 0 never hit any private sign-word address s with s % 4 = 1. -/
theorem mod4_zero_never_hits_private_mod4_one (n s : Nat) (hn : n % 4 = 0) (hs : s % 4 = 1) :
    n ≠ s := by
  intro heq
  subst heq
  omega

/-! ## 2. 3-bit XOR impossibility for two-load public schedules -/

/-- 3-bit XOR on (u0, u1, u2). -/
def xor3 (u : Fin 3 → Bool) : Bool :=
  xor (xor (u 0) (u 1)) (u 2)

/-- Explicit witness of a third index in Fin 3 distinct from both i and j. -/
private def thirdFin3 (i j : Fin 3) : Fin 3 :=
  if i.val ≠ 0 ∧ j.val ≠ 0 then 0
  else if i.val ≠ 1 ∧ j.val ≠ 1 then 1
  else 2

private theorem thirdFin3_ne : ∀ i j : Fin 3, thirdFin3 i j ≠ i ∧ thirdFin3 i j ≠ j := by
  decide

private theorem xor3_single_true :
    ∀ k : Fin 3, xor3 (fun idx => if idx = k then true else false) ≠ xor3 (fun _ => false) := by
  decide

/-- No function of at most two public bit positions (i, j) in Fin 3 computes 3-bit XOR. -/
theorem three_bit_xor_two_raw_impossible
    (i j : Fin 3) (f : Bool → Bool → Bool) :
    ∃ u : Fin 3 → Bool, f (u i) (u j) ≠ xor3 u := by
  let k := thirdFin3 i j
  have hki : k ≠ i := (thirdFin3_ne i j).1
  have hkj : k ≠ j := (thirdFin3_ne i j).2
  let u0 : Fin 3 → Bool := fun _ => false
  let u1 : Fin 3 → Bool := fun idx => if idx = k then true else false
  have hi : u1 i = u0 i := by
    show (if i = k then true else false) = false
    rw [if_neg (Ne.symm hki)]
  have hj : u1 j = u0 j := by
    show (if j = k then true else false) = false
    rw [if_neg (Ne.symm hkj)]
  have hxor : xor3 u1 ≠ xor3 u0 := xor3_single_true k
  by_cases h0 : f (u0 i) (u0 j) = xor3 u0
  · refine ⟨u1, ?_⟩
    rw [hi, hj, h0]
    exact Ne.symm hxor
  · exact ⟨u0, h0⟩

/-! ## 3. Affine run transfer with (s-1)-step prefix for two-load equality protocol -/

/-- The four modular arithmetic accumulator steps on y with external operand x (mod Q). -/
inductive ArithStep where
  | addY   (x : Nat) -- y <- (y + x) % Q
  | subY   (x : Nat) -- y <- (y - x) % Q
  | revSub (x : Nat) -- y <- (x - y) % Q
  | mulY   (x : Nat) -- y <- (y * x) % Q
  deriving DecidableEq

/-- Evaluate one arithmetic step mod Q (for Q > 0). -/
def evalArithStep (Q : Nat) (st : ArithStep) (y : Nat) : Nat :=
  match st with
  | .addY x   => (y + x) % Q
  | .subY x   => (y + (Q - x % Q)) % Q
  | .revSub x => (x + (Q - y % Q)) % Q
  | .mulY x   => (y * x) % Q

/-- Evaluate an affine map (a, b) mod Q: y |-> (a * y + b) % Q. -/
def evalAffine (Q a b y : Nat) : Nat :=
  (a * y + b) % Q

/-- Affine coefficients (a, b) for a single ArithStep mod Q (for Q > 0). -/
def stepAffine (Q : Nat) (st : ArithStep) : Nat × Nat :=
  match st with
  | .addY x   => (1 % Q, x % Q)
  | .subY x   => (1 % Q, (Q - x % Q) % Q)
  | .revSub x => ((Q - 1) % Q, x % Q)
  | .mulY x   => (x % Q, 0)

/-- Composition of two affine maps: apply (a1, b1) first, then (a2, b2), mod Q. -/
def compAffine (Q : Nat) (m2 m1 : Nat × Nat) : Nat × Nat :=
  ((m2.1 * m1.1) % Q, (m2.1 * m1.2 + m2.2) % Q)

private theorem mod_add_cancel_right (Q : Nat) (hQ : 0 < Q) (u v c : Nat)
    (h : (u + c) % Q = (v + c) % Q) : u % Q = v % Q := by
  have hc : c % Q < Q := Nat.mod_lt c hQ
  have hcancel : ∀ z : Nat, (z + c + (Q - c % Q)) % Q = z % Q := by
    intro z
    have hcc : (c + (Q - c % Q)) % Q = 0 := by
      have hdiv : c = Q * (c / Q) + c % Q := (Nat.div_add_mod c Q).symm
      have heq : c + (Q - c % Q) = Q * (c / Q + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [heq, Nat.mul_mod_right]
    rw [Nat.add_assoc, Nat.add_mod, hcc, Nat.add_zero, Nat.mod_mod]
  have h' : (u + c + (Q - c % Q)) % Q = (v + c + (Q - c % Q)) % Q := by
    rw [Nat.add_mod (u + c), h, ← Nat.add_mod]
  rw [hcancel u, hcancel v] at h'
  exact h'

private theorem revSub_affine_eq (Q : Nat) (hQ : 0 < Q) (x y : Nat) :
    ((Q - 1) * y + x) % Q = (x + (Q - y % Q)) % Q := by
  apply mod_add_cancel_right Q hQ _ _ (y % Q)
  have hy : y % Q < Q := Nat.mod_lt y hQ
  have hrhs : (x + (Q - y % Q) + y % Q) % Q = x % Q := by
    have : x + (Q - y % Q) + y % Q = x + Q := by omega
    rw [this, Nat.add_mod_right]
  rw [hrhs]
  have hlhs_assoc : (Q - 1) * y + x + y % Q = ((Q - 1) * y + y % Q) + x := by omega
  rw [hlhs_assoc, Nat.add_mod]
  have hzero : ((Q - 1) * y + y % Q) % Q = 0 := by
    have hdiv : y = Q * (y / Q) + y % Q := (Nat.div_add_mod y Q).symm
    have hsum : (Q - 1) * y + y = Q * y := by
      calc (Q - 1) * y + y = (Q - 1) * y + 1 * y := by rw [Nat.one_mul]
        _ = ((Q - 1) + 1) * y := by rw [Nat.add_mul]
        _ = Q * y := by rw [Nat.sub_add_cancel hQ]
    have hdiff : (Q - 1) * y + y % Q + Q * (y / Q) = Q * y := by omega
    have hq_le : Q * (y / Q) ≤ Q * y := Nat.mul_le_mul_left Q (Nat.div_le_self y Q)
    have hfac : (Q - 1) * y + y % Q = Q * (y - y / Q) := by
      rw [Nat.mul_sub]
      omega
    rw [hfac, Nat.mul_mod_right]
  rw [hzero, Nat.zero_add, Nat.mod_mod]

theorem stepAffine_correct (Q : Nat) (hQ : 0 < Q) (st : ArithStep) (y : Nat) :
    evalAffine Q (stepAffine Q st).1 (stepAffine Q st).2 y = evalArithStep Q st y := by
  cases st with
  | addY x =>
    simp only [evalAffine, stepAffine, evalArithStep]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]
  | subY x =>
    simp only [evalAffine, stepAffine, evalArithStep]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul, Nat.mod_mod, ← Nat.add_mod]
  | revSub x =>
    simp only [evalAffine, stepAffine, evalArithStep]
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
    exact revSub_affine_eq Q hQ x y
  | mulY x =>
    simp only [evalAffine, stepAffine, evalArithStep, Nat.add_zero]
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mul_comm (x % Q), ← Nat.mul_mod]

theorem compAffine_correct (Q : Nat) (m2 m1 : Nat × Nat) (y : Nat) :
    evalAffine Q (compAffine Q m2 m1).1 (compAffine Q m2 m1).2 y =
    evalAffine Q m2.1 m2.2 (evalAffine Q m1.1 m1.2 y) := by
  simp only [evalAffine, compAffine]
  have hlhs : ((m2.1 * m1.1 % Q) * y + (m2.1 * m1.2 + m2.2) % Q) % Q =
      (m2.1 * m1.1 * y + (m2.1 * m1.2 + m2.2)) % Q := by
    rw [Nat.add_mod ((m2.1 * m1.1 % Q) * y), Nat.mul_mod (m2.1 * m1.1 % Q), Nat.mod_mod,
        ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
  have hrhs : (m2.1 * ((m1.1 * y + m1.2) % Q) + m2.2) % Q =
      (m2.1 * (m1.1 * y + m1.2) + m2.2) % Q := by
    rw [Nat.add_mod (m2.1 * _), Nat.mul_mod m2.1, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [hlhs, hrhs]
  congr 1
  rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- Execute a list of arithmetic steps on accumulator y mod Q. -/
def runArithSteps (Q : Nat) : List ArithStep → Nat → Nat
  | [], y => y % Q
  | st :: rest, y => runArithSteps Q rest (evalArithStep Q st y)

/-- Compute the combined affine map (a, b) of a list of arithmetic steps mod Q. -/
def compileArithRun (Q : Nat) : List ArithStep → Nat × Nat
  | [] => (1 % Q, 0)
  | st :: rest => compAffine Q (compileArithRun Q rest) (stepAffine Q st)

theorem compileArithRun_correct (Q : Nat) (hQ : 0 < Q) (steps : List ArithStep) (y : Nat) :
    evalAffine Q (compileArithRun Q steps).1 (compileArithRun Q steps).2 y =
    runArithSteps Q steps y := by
  induction steps generalizing y with
  | nil =>
    simp only [compileArithRun, evalAffine, runArithSteps, Nat.add_zero]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul]
  | cons st rest ih =>
    simp only [compileArithRun, runArithSteps]
    rw [compAffine_correct, stepAffine_correct Q hQ, ih]

private theorem runArithSteps_append_single (Q : Nat) (prefixSteps : List ArithStep)
    (lastStep : ArithStep) (y : Nat) :
    runArithSteps Q (prefixSteps ++ [lastStep]) y =
    evalArithStep Q lastStep (runArithSteps Q prefixSteps y) := by
  induction prefixSteps generalizing y with
  | nil =>
    simp only [List.nil_append, runArithSteps]
    cases lastStep with
    | addY x =>
      simp only [evalArithStep]
      rw [Nat.mod_mod, Nat.add_mod y x, Nat.add_mod (y % Q) x, Nat.mod_mod y Q]
    | subY x =>
      simp only [evalArithStep]
      rw [Nat.mod_mod, Nat.add_mod y (Q - x % Q), Nat.add_mod (y % Q) (Q - x % Q), Nat.mod_mod y Q]
    | revSub x =>
      simp only [evalArithStep, Nat.mod_mod]
    | mulY x =>
      simp only [evalArithStep]
      rw [Nat.mod_mod, Nat.mul_mod y x, Nat.mul_mod (y % Q) x, Nat.mod_mod y Q]
  | cons st rest ih =>
    simp only [List.cons_append, runArithSteps]
    exact ih (evalArithStep Q st y)

/-- For a non-empty ownership run `prefixSteps ++ [lastStep]`, sending the two affine maps
    for `prefixSteps` and `prefixSteps ++ [lastStep]` (4 words total) determines BOTH
    the penultimate accumulator `y_{s-1}` (yielding public `x2 = M[y_{s-1}]`) and
    the exit accumulator `y_s` for every entering `y` on every lap. -/
theorem affine_run_and_prefix_correct (Q : Nat) (hQ : 0 < Q)
    (prefixSteps : List ArithStep) (lastStep : ArithStep) (y : Nat) :
    let mPrev := compileArithRun Q prefixSteps
    let mFull := compileArithRun Q (prefixSteps ++ [lastStep])
    evalAffine Q mPrev.1 mPrev.2 y = runArithSteps Q prefixSteps y ∧
    evalAffine Q mFull.1 mFull.2 y = evalArithStep Q lastStep (runArithSteps Q prefixSteps y) := by
  exact ⟨compileArithRun_correct Q hQ prefixSteps y,
         (compileArithRun_correct Q hQ (prefixSteps ++ [lastStep]) y).trans
           (runArithSteps_append_single Q prefixSteps lastStep y)⟩

/-! ## 4. Exhaustive destination-partition and operand-support classification -/

/-- Destination partition classification of (r1, r2, d1, d2) in Fin 4^4. -/
inductive DestCat where
  | twoReg        -- <= 2 distinct writable registers (M <= O(h Q))
  | sameAluDest   -- d1 = d2, 3 distinct registers (M <= h^2 Q)
  | loadHitsAlu   -- r1 in {d1, d2} or r2 in {d1, d2} (M <= h^2 Q + h^3 Q)
  | part3B        -- r1 = r2, distinct from d1 != d2
  | part4         -- all 4 destinations distinct
  deriving DecidableEq

def distinct4 (a b c d : Fin 4) : Nat :=
  1 +
  (if b = a then 0 else 1) +
  (if c = a ∨ c = b then 0 else 1) +
  (if d = a ∨ d = b ∨ d = c then 0 else 1)

def classifyDest (r1 r2 d1 d2 : Fin 4) : DestCat :=
  if distinct4 r1 r2 d1 d2 ≤ 2 then .twoReg
  else if d1 = d2 then .sameAluDest
  else if r1 = d1 ∨ r1 = d2 ∨ r2 = d1 ∨ r2 = d2 then .loadHitsAlu
  else if r1 = r2 then .part3B
  else .part4

def destSpecOk (r1 r2 d1 d2 : Fin 4) : Bool :=
  match classifyDest r1 r2 d1 d2 with
  | .twoReg      => decide (distinct4 r1 r2 d1 d2 ≤ 2)
  | .sameAluDest => (d1 == d2) && (r1 != d1) && (r2 != d1) && (r1 != r2)
  | .loadHitsAlu => (r1 == d1) || (r1 == d2) || (r2 == d1) || (r2 == d2)
  | .part3B      => (r1 == r2) && (d1 != d2) && (r1 != d1) && (r1 != d2)
  | .part4       => (r1 != r2) && (d1 != d2) && (r1 != d1) && (r1 != d2) && (r2 != d1) && (r2 != d2)

/-- Every destination tuple (r1, r2, d1, d2) in Fin 4^4 falls cleanly into one of the five
    categories with its exact structural invariants. -/
theorem classifyDest_exhaustive :
    ∀ r1 r2 d1 d2 : Fin 4, destSpecOk r1 r2 d1 d2 = true := by
  decide

/-- Abstract token for operands and load addresses in Partition 4 (p, y, x1, x2, C). -/
inductive Tok4 where
  | p | y | x1 | x2 | c
  deriving DecidableEq

/-- Abstract opcode family for a single ALU instruction. -/
inductive OpKind where
  | arith | bitwise | cmp | shrot
  deriving DecidableEq

def tok4IsRaw : Tok4 → Bool
  | .x1 | .x2 => true
  | _ => false

def boundedOw4 (dest : Tok4) (op : OpKind) (u v : Tok4) : Bool :=
  let other := if dest = .p then Tok4.y else Tok4.p
  match op with
  | .cmp => true
  | .bitwise => (u != other) && (v != other)
  | .shrot => (u == dest) || tok4IsRaw u || (u == .c)
  | .arith => false

/-- Exact conservative mod-4 closure check when neither A1 nor A2 uses a literal c. -/
def low2Closed4 (op1 : OpKind) (u1 v1 : Tok4) (op2 : OpKind) (u2 v2 : Tok4) : Bool :=
  if u1 == .c || v1 == .c || u2 == .c || v2 == .c then false
  else
    match op1, op2 with
    | .arith, .arith => true
    | .bitwise, .bitwise => true
    | .bitwise, .arith => (u2 != .p) && (v2 != .p)
    | .arith, .bitwise => (u1 != .y) && (v1 != .y)
    | _, _ => false

def singleCurLow2Closed4 (cur : Tok4) (op : OpKind) (u v : Tok4) : Bool :=
  let other := if cur = .p then Tok4.y else Tok4.p
  (u != other) && (v != other) && (u != .c) && (v != .c) && (op == .arith || op == .bitwise)

def suppIsSingleton (r : Tok4) (u v : Tok4) : Bool :=
  ((u == r) || (v == r)) &&
  (u == r || u == .c) &&
  (v == r || v == .c)

/-- Proof rule assigned to a Partition-4 configuration (usesP, usesY, A1, A2). -/
inductive RuleTag where
  | noCursor
  | deadRegMQ
  | publicPy3Xor
  | shrotCountMWQ
  | boundedOwDest
  | low2ClosedCompulsory
  | oneCursorLow2Closed
  | unaryOrbitArithAccum
  | uncovered
  deriving DecidableEq

def classifyPart4Core (usesP usesY : Bool)
    (op1 : OpKind) (u1 v1 : Tok4) (op2 : OpKind) (u2 v2 : Tok4) : RuleTag :=
  let s1HasP := (u1 == .p) || (v1 == .p)
  let s2HasY := (u2 == .y) || (v2 == .y)
  let s1HasRaw := tok4IsRaw u1 || tok4IsRaw v1
  let s2HasRaw := tok4IsRaw u2 || tok4IsRaw v2
  if !usesP && !usesY then .noCursor
  else if !s1HasP || !s2HasY then .deadRegMQ
  else if !s1HasRaw && !s2HasRaw then .publicPy3Xor
  else if (op1 == .shrot && u1 == .y && v1 == .p) || (op2 == .shrot && u2 == .p && v2 == .y) then .shrotCountMWQ
  else if boundedOw4 .p op1 u1 v1 || boundedOw4 .y op2 u2 v2 then .boundedOwDest
  else if low2Closed4 op1 u1 v1 op2 u2 v2 then .low2ClosedCompulsory
  else if usesP && !usesY && singleCurLow2Closed4 .p op1 u1 v1 then .oneCursorLow2Closed
  else if usesY && !usesP && singleCurLow2Closed4 .y op2 u2 v2 then .oneCursorLow2Closed
  else if (suppIsSingleton .p u1 v1 && op2 == .arith && s2HasRaw) ||
          (suppIsSingleton .y u2 v2 && op1 == .arith && s1HasRaw) then .unaryOrbitArithAccum
  else .uncovered

def classifyPart4 (a1 a2 : Tok4) (op1 : OpKind) (u1 v1 : Tok4) (op2 : OpKind) (u2 v2 : Tok4) : RuleTag :=
  classifyPart4Core ((a1 == .p) || (a2 == .p)) ((a1 == .y) || (a2 == .y)) op1 u1 v1 op2 u2 v2

private def pairsWith (r : Tok4) : List (Tok4 × Tok4) :=
  [(r, .p), (r, .y), (r, .x1), (r, .x2), (r, .c),
   (.p, r), (.y, r), (.x1, r), (.x2, r), (.c, r)]

private theorem mem_pairsWith (r u v : Tok4) (h : ((u == r) || (v == r)) = true) :
    (u, v) ∈ pairsWith r := by
  cases r <;> cases u <;> cases v <;> simp [pairsWith] at h ⊢

private theorem part4Core_arith_bitwise_covered (usesP usesY : Bool) :
    ([OpKind.arith, OpKind.bitwise].all fun op1 =>
      [OpKind.arith, OpKind.bitwise].all fun op2 =>
        (pairsWith .p).all fun uv1 =>
          (pairsWith .y).all fun uv2 =>
            classifyPart4Core usesP usesY op1 uv1.1 uv1.2 op2 uv2.1 uv2.2 != .uncovered) = true := by
  cases usesP <;> cases usesY <;> decide

private theorem ite_ne_uncovered {b : Bool} {x y : RuleTag}
    (hx : x ≠ .uncovered) (hy : y ≠ .uncovered) : (if b = true then x else y) ≠ .uncovered := by
  cases b <;> assumption

private theorem part4Core_all_covered (usesP usesY : Bool)
    (op1 : OpKind) (u1 v1 : Tok4) (op2 : OpKind) (u2 v2 : Tok4) :
    classifyPart4Core usesP usesY op1 u1 v1 op2 u2 v2 ≠ .uncovered := by
  cases hs1 : ((u1 == .p) || (v1 == .p)) with
  | false =>
    dsimp only [classifyPart4Core]
    apply ite_ne_uncovered (by decide)
    simp [hs1]
  | true =>
    cases hs2 : ((u2 == .y) || (v2 == .y)) with
    | false =>
      dsimp only [classifyPart4Core]
      apply ite_ne_uncovered (by decide)
      simp [hs1, hs2]
    | true =>
      cases op1 with
      | cmp =>
        dsimp only [classifyPart4Core]
        apply ite_ne_uncovered (by decide)
        apply ite_ne_uncovered (by decide)
        apply ite_ne_uncovered (by decide)
        apply ite_ne_uncovered (by decide)
        simp [boundedOw4]
      | shrot =>
        cases u1 <;> cases v1 <;> (try simp at hs1) <;>
          (dsimp only [classifyPart4Core]
           apply ite_ne_uncovered (by decide)
           apply ite_ne_uncovered (by decide)
           apply ite_ne_uncovered (by decide)
           first
           | (simp [boundedOw4, tok4IsRaw]; done)
           | (apply ite_ne_uncovered (by decide); simp [boundedOw4, tok4IsRaw]))
      | arith =>
        cases op2 with
        | cmp =>
          dsimp only [classifyPart4Core]
          apply ite_ne_uncovered (by decide)
          apply ite_ne_uncovered (by decide)
          apply ite_ne_uncovered (by decide)
          apply ite_ne_uncovered (by decide)
          simp [boundedOw4]
        | shrot =>
          cases u2 <;> cases v2 <;> (try simp at hs2) <;>
            (dsimp only [classifyPart4Core]
             apply ite_ne_uncovered (by decide)
             apply ite_ne_uncovered (by decide)
             apply ite_ne_uncovered (by decide)
             first
             | (simp [boundedOw4, tok4IsRaw]; done)
             | (apply ite_ne_uncovered (by decide); simp [boundedOw4, tok4IsRaw]))
        | arith =>
          have h := part4Core_arith_bitwise_covered usesP usesY
          simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h
          exact h .arith (by simp) .arith (by simp) (u1, v1) (mem_pairsWith .p u1 v1 hs1)
            (u2, v2) (mem_pairsWith .y u2 v2 hs2)
        | bitwise =>
          have h := part4Core_arith_bitwise_covered usesP usesY
          simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h
          exact h .arith (by simp) .bitwise (by simp) (u1, v1) (mem_pairsWith .p u1 v1 hs1)
            (u2, v2) (mem_pairsWith .y u2 v2 hs2)
      | bitwise =>
        cases op2 with
        | cmp =>
          dsimp only [classifyPart4Core]
          apply ite_ne_uncovered (by decide)
          apply ite_ne_uncovered (by decide)
          apply ite_ne_uncovered (by decide)
          apply ite_ne_uncovered (by decide)
          simp [boundedOw4]
        | shrot =>
          cases u2 <;> cases v2 <;> (try simp at hs2) <;>
            (dsimp only [classifyPart4Core]
             apply ite_ne_uncovered (by decide)
             apply ite_ne_uncovered (by decide)
             apply ite_ne_uncovered (by decide)
             first
             | (simp [boundedOw4, tok4IsRaw]; done)
             | (apply ite_ne_uncovered (by decide); simp [boundedOw4, tok4IsRaw]))
        | arith =>
          have h := part4Core_arith_bitwise_covered usesP usesY
          simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h
          exact h .bitwise (by simp) .arith (by simp) (u1, v1) (mem_pairsWith .p u1 v1 hs1)
            (u2, v2) (mem_pairsWith .y u2 v2 hs2)
        | bitwise =>
          have h := part4Core_arith_bitwise_covered usesP usesY
          simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h
          exact h .bitwise (by simp) .bitwise (by simp) (u1, v1) (mem_pairsWith .p u1 v1 hs1)
            (u2, v2) (mem_pairsWith .y u2 v2 hs2)

/-- Every Partition-4 (and, by setting x2 := x1, every Partition-3B) configuration
    is covered by one of the 8 exclusion rules (ZERO uncovered cases). -/
theorem part4_all_covered (a1 a2 : Tok4) (op1 : OpKind) (u1 v1 : Tok4) (op2 : OpKind) (u2 v2 : Tok4) :
    classifyPart4 a1 a2 op1 u1 v1 op2 u2 v2 ≠ .uncovered :=
  part4Core_all_covered ((a1 == .p) || (a2 == .p)) ((a1 == .y) || (a2 == .y)) op1 u1 v1 op2 u2 v2

/-- Translated-probe code-size bounds for the O_P(h^3 Q) and O_P(w h^3 Q) cases. -/
theorem code_bound_dead_or_hit (h Q : Nat) (hh : 1 ≤ h) :
    h * h * Q + h * h * h * Q ≤ 2 * (h * h * h * Q) := by
  have h1 : h * h ≤ h * h * h := by
    calc h * h = h * h * 1 := (Nat.mul_one _).symm
      _ ≤ h * h * h := Nat.mul_le_mul_left _ hh
  have h2 : h * h * Q ≤ h * h * h * Q := Nat.mul_le_mul_right Q h1
  omega

theorem code_bound_shrot_count (w h Q : Nat) (hh : 1 ≤ h) :
    (w + 1) * (h * h * Q) + (w + 1) * (h * h * h * Q) ≤ 2 * (w + 1) * (h * h * h * Q) := by
  have h1 := code_bound_dead_or_hit h Q hh
  calc (w + 1) * (h * h * Q) + (w + 1) * (h * h * h * Q)
      = (w + 1) * (h * h * Q + h * h * h * Q) := (Nat.mul_add _ _ _).symm
    _ ≤ (w + 1) * (2 * (h * h * h * Q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * (w + 1) * (h * h * h * Q) := by
        rw [Nat.mul_left_comm, ← Nat.mul_assoc]

end ReadOnlyTwoLoadTwoAlu
