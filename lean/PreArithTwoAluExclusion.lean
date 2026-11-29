/-
Lean 4.19.0 (core + Std, no Mathlib) formalization supporting
`notes/excluding-pre-arith-two-alu-class.md`:
Excluding `L1S0A3B2 C:AAL pre:A` (1,440 labeled, 864 two-verdict graphs) at width D = 1.

Core verified results:
1. Ordering 2 (`L -> A_p -> A_y`) parity-trap classification: across all 4 arithmetic
   accumulator ops G in {y+x, y-x, x-y, y*x} and all 20 binary cursor ops F in
   {p+y, p-y, y-p, p*y} union {all 16 binary bitwise ops}, every initial state (p0, y0)
   either misses at least 2 of 8 residues on a 0-mod-8 base or enters an absorbing
   even-address parity trap on the alternating-parity base (M[even]=even, M[odd]=odd)
   after at most 2 odd hits (proved for arbitrary-length traces `runOrd2Alt_budget_bound`).
2. Ordering 1 (`L -> A_y -> A_p`) mod-8 classification: on a 0-mod-8 base, for every
   (p0, y0) in (Fin 8)^2, every (G, F) pair outside the 5 time-reversible pairs
   {(y+x, p+y), (y-x, p+y), (y+x, p-y), (y-x, p-y), (x-y, y-p)} visits at most 4 of
   the 8 residue classes modulo 8 (with exact orbit closure proved over all `t : Nat`!).
3. Exact Time-Reversal Mirror and Double-Mirror Closed-Orbit Theorems on Z_Q for both:
   - Standard maps p_{t+1} - 2 p_t + p_{t-1} = sgn * M[p_t] (mod Q) (sgn in {+1, -1}),
     covering (y+x, p+y), (y-x, p-y), (y-x, p+y), and (y+x, p-y).
   - Alternating map p_{t+1} + 2 p_t + p_{t-1} = M[p_t] (mod Q), covering (x-y, y-p).
   In both cases, a forward mirror (y = 0) and a backward mirror (y = 0) trap the entire
   infinite trajectory in a periodic orbit visiting only the finite set of planted addresses.
4. Exact base-256 repeated-byte identity `255 * rep255(W) = 256^W - 1`, exact width
   parameterization `w = 2^(r+4)`, `N = 2^(w-15)` (width D = 1), and the rational-step
   no-early-hit theorem.
-/

namespace PreArithTwoAluExclusion

/-! ## Small core helpers (no Mathlib) -/

private theorem neg_emod_eq (a Q : Int) : (-(a % Q)) % Q = (-a) % Q := by
  have h1 : (-a) % Q = (-(a % Q + Q * (a / Q))) % Q := by
    have hdiv := Int.ediv_add_emod a Q
    have heq : a = a % Q + Q * (a / Q) := by omega
    conv => lhs; rw [heq]
  rw [h1]
  have h2 : -(a % Q + Q * (a / Q)) = -(a % Q) + (-(a / Q)) * Q := by
    have hm : Q * (a / Q) = (a / Q) * Q := Int.mul_comm _ _
    have hn : -((a / Q) * Q) = (-(a / Q)) * Q := (Int.neg_mul _ _).symm
    omega
  rw [h2, Int.add_emod, Int.mul_emod_left, Int.add_zero, Int.emod_emod]

private theorem one_le_pow_nat (b : Nat) (hb : 1 ≤ b) (n : Nat) : 1 ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ]
      have : 1 * 1 ≤ b ^ k * b := Nat.mul_le_mul ih hb
      simpa using this

private theorem pow2_le_pow2 {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; simp
  | succ k ih =>
      by_cases hk : a ≤ k
      · have h1 := ih hk
        rw [Nat.pow_succ]
        omega
      · have ha : a = k + 1 := by omega
        subst ha; exact Nat.le_refl _

private theorem pow2_lt_pow2 {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have hle : a + 1 ≤ b := by omega
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := pow2_le_pow2 hle
  have hpos : 1 ≤ 2 ^ a := one_le_pow_nat 2 (by omega) a
  rw [Nat.pow_succ] at h1
  omega

/-! ## Section 1 & 2: Finite Mod-8 and Alternating-Parity Classifications -/

inductive ArithG where
  | add | sub | revSub | mul
  deriving DecidableEq, Repr

inductive CursorF where
  | add | sub | revSub | mul
  | bit (tt : Fin 16)
  deriving DecidableEq, Repr

def evalG8 (g : ArithG) (y x : Fin 8) : Fin 8 :=
  match g with
  | .add    => ⟨(y.val + x.val) % 8, Nat.mod_lt _ (by omega)⟩
  | .sub    => ⟨(y.val + 8 - x.val) % 8, Nat.mod_lt _ (by omega)⟩
  | .revSub => ⟨(x.val + 8 - y.val) % 8, Nat.mod_lt _ (by omega)⟩
  | .mul    => ⟨(y.val * x.val) % 8, Nat.mod_lt _ (by omega)⟩

def bitOp1 (tt : Fin 16) (a b : Nat) : Nat :=
  let idx := 2 * (a % 2) + (b % 2)
  (tt.val / (2 ^ idx)) % 2

def evalBit8 (tt : Fin 16) (p y : Fin 8) : Fin 8 :=
  let b0 := bitOp1 tt p.val y.val
  let b1 := bitOp1 tt (p.val / 2) (y.val / 2)
  let b2 := bitOp1 tt (p.val / 4) (y.val / 4)
  ⟨b0 + 2 * b1 + 4 * b2, by
    have h0 : b0 < 2 := Nat.mod_lt _ (by omega)
    have h1 : b1 < 2 := Nat.mod_lt _ (by omega)
    have h2 : b2 < 2 := Nat.mod_lt _ (by omega)
    omega⟩

def evalF8 (f : CursorF) (p y : Fin 8) : Fin 8 :=
  match f with
  | .add    => ⟨(p.val + y.val) % 8, Nat.mod_lt _ (by omega)⟩
  | .sub    => ⟨(p.val + 8 - y.val) % 8, Nat.mod_lt _ (by omega)⟩
  | .revSub => ⟨(y.val + 8 - p.val) % 8, Nat.mod_lt _ (by omega)⟩
  | .mul    => ⟨(p.val * y.val) % 8, Nat.mod_lt _ (by omega)⟩
  | .bit tt => evalBit8 tt p y

def stepOrd1Mod8 (g : ArithG) (f : CursorF) (st : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  let y' := evalG8 g st.2 ⟨0, by omega⟩
  let p' := evalF8 f st.1 y'
  (p', y')

def stepOrd2Mod8 (g : ArithG) (f : CursorF) (st : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  let p' := evalF8 f st.1 st.2
  let y' := evalG8 g st.2 ⟨0, by omega⟩
  (p', y')

/-- Collect bitmask of visited `p` residues and check orbit closure within `steps` steps:
    returns `(closed, numDistinctP)` where `closed = true` iff the final state already
    appeared earlier in the orbit (hence the infinite orbit visits no further residues!). -/
def orbitCheck8 (step : Fin 8 × Fin 8 → Fin 8 × Fin 8) (st0 : Fin 8 × Fin 8) (steps : Nat) : Bool × Nat :=
  let rec go (n : Nat) (cur : Fin 8 × Fin 8) (seenMask : Nat) (pMask : Nat) : Bool × Nat :=
    let stIdx := cur.1.val * 8 + cur.2.val
    let stBit := 1 <<< stIdx
    let pMask' := pMask ||| (1 <<< cur.1.val)
    if (seenMask &&& stBit) != 0 then
      (true, pMask')
    else
      match n with
      | 0     => (false, pMask')
      | k + 1 => go k (step cur) (seenMask ||| stBit) pMask'
  let (closed, pMask) := go steps st0 0 0
  let cnt := (List.finRange 8).foldl (fun acc r => if (pMask &&& (1 <<< r.val)) != 0 then acc + 1 else acc) 0
  (closed, cnt)

def isFiveSurvivor (g : ArithG) (f : CursorF) : Bool :=
  match g, f with
  | .add, .add       => true
  | .add, .sub       => true
  | .sub, .add       => true
  | .sub, .sub       => true
  | .revSub, .revSub => true
  | _, _             => false

def allG : List ArithG := [.add, .sub, .revSub, .mul]
def allFArith : List CursorF := [.add, .sub, .revSub, .mul]
def allFBit : List CursorF := (List.finRange 16).map CursorF.bit

/-- Ordering 1 arithmetic non-survivors close their mod-8 orbit within 18 steps and visit
    at most 4 of 8 residues from every `(p0, y0) in (Fin 8)^2`. -/
theorem ord1_arith_non_survivor_misses_mod8 :
    allG.all (fun g =>
      allFArith.all (fun f =>
        isFiveSurvivor g f ||
        (List.finRange 8).all (fun p0 =>
          (List.finRange 8).all (fun y0 =>
            let r := orbitCheck8 (stepOrd1Mod8 g f) (p0, y0) 18
            r.1 && r.2 ≤ 4)))) = true := by
  decide

/-- Ordering 1 bitwise pairs (all 4 G x 16 bitwise F) close their mod-8 orbit within 18 steps
    and visit at most 4 of 8 residues from every `(p0, y0) in (Fin 8)^2`. -/
theorem ord1_bit_misses_mod8_add :
    allFBit.all (fun f =>
      (List.finRange 8).all (fun p0 =>
        (List.finRange 8).all (fun y0 =>
          let r := orbitCheck8 (stepOrd1Mod8 .add f) (p0, y0) 18
          r.1 && r.2 ≤ 4))) = true := by
  decide

theorem ord1_bit_misses_mod8_sub :
    allFBit.all (fun f =>
      (List.finRange 8).all (fun p0 =>
        (List.finRange 8).all (fun y0 =>
          let r := orbitCheck8 (stepOrd1Mod8 .sub f) (p0, y0) 18
          r.1 && r.2 ≤ 4))) = true := by
  decide

theorem ord1_bit_misses_mod8_revSub :
    allFBit.all (fun f =>
      (List.finRange 8).all (fun p0 =>
        (List.finRange 8).all (fun y0 =>
          let r := orbitCheck8 (stepOrd1Mod8 .revSub f) (p0, y0) 18
          r.1 && r.2 ≤ 4))) = true := by
  decide

theorem ord1_bit_misses_mod8_mul :
    allFBit.all (fun f =>
      (List.finRange 8).all (fun p0 =>
        (List.finRange 8).all (fun y0 =>
          let r := orbitCheck8 (stepOrd1Mod8 .mul f) (p0, y0) 18
          r.1 && r.2 ≤ 4))) = true := by
  decide

/-- Ordering 2 arithmetic non-survivors and bitwise pairs close within 18 steps and visit
    at most 4 of 8 residues from every `(p0, y0) in (Fin 8)^2`. -/
theorem ord2_arith_non_survivor_misses_mod8 :
    allG.all (fun g =>
      allFArith.all (fun f =>
        isFiveSurvivor g f ||
        (List.finRange 8).all (fun p0 =>
          (List.finRange 8).all (fun y0 =>
            let r := orbitCheck8 (stepOrd2Mod8 g f) (p0, y0) 18
            r.1 && r.2 ≤ 4)))) = true := by
  decide

theorem ord2_bit_misses_mod8_add :
    allFBit.all (fun f =>
      (List.finRange 8).all (fun p0 =>
        (List.finRange 8).all (fun y0 =>
          let r := orbitCheck8 (stepOrd2Mod8 .add f) (p0, y0) 18
          r.1 && r.2 ≤ 4))) = true := by
  decide

theorem ord2_bit_misses_mod8_sub :
    allFBit.all (fun f =>
      (List.finRange 8).all (fun p0 =>
        (List.finRange 8).all (fun y0 =>
          let r := orbitCheck8 (stepOrd2Mod8 .sub f) (p0, y0) 18
          r.1 && r.2 ≤ 4))) = true := by
  decide

theorem ord2_bit_misses_mod8_revSub :
    allFBit.all (fun f =>
      (List.finRange 8).all (fun p0 =>
        (List.finRange 8).all (fun y0 =>
          let r := orbitCheck8 (stepOrd2Mod8 .revSub f) (p0, y0) 18
          r.1 && r.2 ≤ 4))) = true := by
  decide

theorem ord2_bit_misses_mod8_mul :
    allFBit.all (fun f =>
      (List.finRange 8).all (fun p0 =>
        (List.finRange 8).all (fun y0 =>
          let r := orbitCheck8 (stepOrd2Mod8 .mul f) (p0, y0) 18
          r.1 && r.2 ≤ 4))) = true := by
  decide

/-- When `y0 = 0 (mod 8)` (covering `pre:A` writing `p`, or writing `x` with entry before
    `L` or `A_p`), EVERY Ordering 1 and Ordering 2 pair closes within 6 steps and visits
    at most 2 of 8 residues mod 8. -/
theorem zero_y0_misses_mod8 :
    allG.all (fun g =>
      (allFArith ++ allFBit).all (fun f =>
        (List.finRange 8).all (fun p0 =>
          let r1 := orbitCheck8 (stepOrd1Mod8 g f) (p0, ⟨0, by omega⟩) 6
          let r2 := orbitCheck8 (stepOrd2Mod8 g f) (p0, ⟨0, by omega⟩) 6
          r1.1 && r1.2 ≤ 2 && r2.1 && r2.2 ≤ 2))) = true := by
  decide

/-- For Ordering 2 (`L -> A_p -> A_y`) on the alternating-parity base (`M[even] = 0 mod 2`,
    `M[odd_in] = 1 mod 2`, `M[odd_out] = 0 mod 2`), every one of the 5 surviving pairs
    satisfies a strict Lyapunov budget `parityBudget <= 2`, proving at most 2 odd input hits
    can occur in any execution of arbitrary length `n`. -/
def evalG2 (g : ArithG) (y x : Fin 2) : Fin 2 :=
  match g with
  | .add | .sub | .revSub => ⟨(y.val + x.val) % 2, Nat.mod_lt _ (by omega)⟩
  | .mul                  => ⟨(y.val * x.val) % 2, Nat.mod_lt _ (by omega)⟩

def evalF2 (f : CursorF) (p y : Fin 2) : Fin 2 :=
  match f with
  | .add | .sub | .revSub => ⟨(p.val + y.val) % 2, Nat.mod_lt _ (by omega)⟩
  | .mul                  => ⟨(p.val * y.val) % 2, Nat.mod_lt _ (by omega)⟩
  | .bit tt               => ⟨bitOp1 tt p.val y.val, Nat.mod_lt _ (by omega)⟩

def stepOrd2Alt (g : ArithG) (f : CursorF) (xBit : Fin 2) (st : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (evalF2 f st.1 st.2, evalG2 g st.2 xBit)

def parityBudget (st : Fin 2 × Fin 2) : Nat :=
  match st.1.val, st.2.val with
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 1 => 1
  | _, _ => 2  -- (1, 0)

def runOrd2Alt (g : ArithG) (f : CursorF) (inFile : Nat → Bool) :
    Nat → Fin 2 × Fin 2 → (Fin 2 × Fin 2) × Nat
  | 0, st => (st, 0)
  | n + 1, st =>
      let isOddIn := (st.1.val == 1) && inFile 0
      let xBit : Fin 2 := if isOddIn then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let st' := stepOrd2Alt g f xBit st
      let (stEnd, hits) := runOrd2Alt g f (fun k => inFile (k + 1)) n st'
      (stEnd, hits + if isOddIn then 1 else 0)

private theorem ord2_step_budget (g : ArithG) (f : CursorF) (h5 : isFiveSurvivor g f = true)
    (st : Fin 2 × Fin 2) (inf : Bool) :
    let isOddIn := (st.1.val == 1) && inf
    let xBit : Fin 2 := if isOddIn then ⟨1, by omega⟩ else ⟨0, by omega⟩
    parityBudget (stepOrd2Alt g f xBit st) + (if isOddIn then 1 else 0) ≤ parityBudget st := by
  have hdec :
      allG.all (fun g =>
        allFArith.all (fun f =>
          !isFiveSurvivor g f ||
          (List.finRange 2).all (fun p =>
            (List.finRange 2).all (fun y =>
              [false, true].all (fun b =>
                let isOddIn := (p.val == 1) && b
                let xBit : Fin 2 := if isOddIn then ⟨1, by omega⟩ else ⟨0, by omega⟩
                decide (parityBudget (stepOrd2Alt g f xBit (p, y)) + (if isOddIn then 1 else 0) ≤ parityBudget (p, y))))))) = true := by
    decide
  rcases st with ⟨⟨p, hp⟩, ⟨y, hy⟩⟩
  have hp' : p = 0 ∨ p = 1 := by omega
  have hy' : y = 0 ∨ y = 1 := by omega
  cases g <;> cases f <;> simp [isFiveSurvivor] at h5
  all_goals
    rcases hp' with rfl | rfl <;> rcases hy' with rfl | rfl <;> cases inf <;>
    simp [stepOrd2Alt, evalF2, evalG2, parityBudget]

theorem runOrd2Alt_budget_bound
    (g : ArithG) (f : CursorF) (h5 : isFiveSurvivor g f = true) :
    ∀ (n : Nat) (inFile : Nat → Bool) (st : Fin 2 × Fin 2),
      (runOrd2Alt g f inFile n st).2 ≤ parityBudget st := by
  intro n
  induction n with
  | zero =>
      intro inFile st
      simp [runOrd2Alt]
  | succ k ih =>
      intro inFile st
      simp only [runOrd2Alt]
      have h1 := ih (fun j => inFile (j + 1))
        (stepOrd2Alt g f (if ((st.1.val == 1) && inFile 0) then ⟨1, by omega⟩ else ⟨0, by omega⟩) st)
      have h2 := ord2_step_budget g f h5 st (inFile 0)
      change parityBudget (stepOrd2Alt g f (if ((st.1.val == 1) && inFile 0) then ⟨1, by omega⟩ else ⟨0, by omega⟩) st) +
        (if ((st.1.val == 1) && inFile 0) then 1 else 0) ≤ parityBudget st at h2
      omega

/-! ## Section 3: Exact Time-Reversal Mirror and Double-Mirror Closed-Orbit Theorems -/

section StandardMap

variable (Q : Int) (sgn : Int) (M : Int → Int)

/-- One step of the standard map `y' = (y + sgn * M(p mod Q)) mod Q`, `p' = (p + y') mod Q`.
    Covers `(y+x, p+y)` and `(y-x, p-y)` (`sgn = 1`) as well as `(y-x, p+y)` and `(y+x, p-y)`
    (`sgn = -1`) after the velocity sign flip `y -> -y` for `p - y`. -/
def stepStd (st : Int × Int) : Int × Int :=
  let y' := (st.2 + sgn * M (st.1 % Q)) % Q
  let p' := (st.1 + y') % Q
  (p', y')

def iterStd : Nat → Int × Int → Int × Int
  | 0, st => st
  | n + 1, st => iterStd n (stepStd Q sgn M st)

theorem iterStd_succ (n : Nat) (st : Int × Int) :
    iterStd Q sgn M (n + 1) st = stepStd Q sgn M (iterStd Q sgn M n st) := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih => exact ih (stepStd Q sgn M st)

theorem iterStd_add (a b : Nat) (st : Int × Int) :
    iterStd Q sgn M (a + b) st = iterStd Q sgn M b (iterStd Q sgn M a st) := by
  induction a generalizing st with
  | zero => simp [iterStd]
  | succ k ih =>
      rw [Nat.succ_add]
      exact ih (stepStd Q sgn M st)

/-- Time-reversal involution on `(p, y)`: maps `(p, y)` to `(p mod Q, -(y + sgn * M(p mod Q)) mod Q)`. -/
def revStd (st : Int × Int) : Int × Int :=
  (st.1 % Q, (-(st.2 + sgn * M (st.1 % Q))) % Q)

theorem stepStd_rev_invol (st : Int × Int) :
    stepStd Q sgn M (revStd Q sgn M (stepStd Q sgn M st)) = revStd Q sgn M st := by
  rcases st with ⟨p, y⟩
  dsimp [stepStd, revStd]
  simp only [Int.emod_emod]
  let y1 := (y + sgn * M (p % Q)) % Q
  let p1 := (p + y1) % Q
  have hy_new : ((-(y1 + sgn * M p1)) % Q + sgn * M p1) % Q = (-y1) % Q := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hEq : -(y1 + sgn * M p1) + sgn * M p1 = -y1 := by omega
    rw [hEq]
  have hy1_neg : (-y1) % Q = (-(y + sgn * M (p % Q))) % Q := by
    exact neg_emod_eq (y + sgn * M (p % Q)) Q
  have hp_new : (p1 + (-y1) % Q) % Q = p % Q := by
    rw [Int.add_emod p1 ((-y1) % Q) Q, Int.emod_emod (-y1) Q]
    have hp1mod : p1 % Q = (p + y1) % Q := Int.emod_emod (p + y1) Q
    rw [hp1mod, ← Int.add_emod (p + y1) (-y1) Q]
    have hEq2 : p + y1 + -y1 = p := by omega
    rw [hEq2]
  have h1 : ((-(y1 + sgn * M p1)) % Q + sgn * M p1) % Q = (-(y + sgn * M (p % Q))) % Q := by
    rw [hy_new, hy1_neg]
  have h2 : (p1 + ((-(y1 + sgn * M p1)) % Q + sgn * M p1) % Q) % Q = p % Q := by
    rw [hy_new, hp_new]
  exact Prod.ext h2 h1

/-- Forward mirror fixed-point lemma: if the velocity produced at `st` is `0 (mod Q)`,
    then `stepStd st = revStd st`. -/
theorem mirror_hits_revStd (st : Int × Int)
    (hmirror : (st.2 + sgn * M (st.1 % Q)) % Q = 0) :
    stepStd Q sgn M st = revStd Q sgn M st := by
  rcases st with ⟨p, y⟩
  dsimp [stepStd, revStd]
  rw [hmirror]
  have hneg : (-(y + sgn * M (p % Q))) % Q = 0 := by
    rw [← neg_emod_eq, hmirror]
    simp
  rw [hneg]
  simp

/-- Exact Single-Mirror Reflection Theorem for standard maps:
    If the velocity produced at step `T` is `0 (mod Q)`, then for EVERY `0 ≤ k ≤ T`,
    `iterStd (T + 1 + k) s0 = revStd (iterStd (T - k) s0)`. -/
theorem standard_mirror_retraces (s0 : Int × Int) (T : Nat)
    (hmir : ((iterStd Q sgn M T s0).2 + sgn * M ((iterStd Q sgn M T s0).1 % Q)) % Q = 0) :
    ∀ k : Nat, k ≤ T →
      iterStd Q sgn M (T + 1 + k) s0 = revStd Q sgn M (iterStd Q sgn M (T - k) s0) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [Nat.add_zero, Nat.sub_zero]
      rw [iterStd_succ]
      exact mirror_hits_revStd Q sgn M (iterStd Q sgn M T s0) hmir
  | succ j ih =>
      intro hle
      have hj : j ≤ T := by omega
      have hprev := ih hj
      have hstep_eq : T + 1 + (j + 1) = (T + 1 + j) + 1 := by omega
      rw [hstep_eq, iterStd_succ, hprev]
      have hsub : T - j = (T - (j + 1)) + 1 := by omega
      rw [hsub, iterStd_succ]
      exact stepStd_rev_invol Q sgn M (iterStd Q sgn M (T - (j + 1)) s0)

/-- Exact Double-Mirror Closed-Orbit Theorem for standard maps:
    With a backward mirror `s_back = (p0, 0)` and a forward mirror at step `T`,
    the trajectory is strictly periodic of period `2 * (T + 1)`. -/
theorem standard_double_mirror_periodic (s_back : Int × Int) (T : Nat)
    (hback : s_back.2 % Q = 0)
    (hnorm : s_back.1 % Q = s_back.1)
    (hfwd : ((iterStd Q sgn M T s_back).2 + sgn * M ((iterStd Q sgn M T s_back).1 % Q)) % Q = 0) :
    iterStd Q sgn M (2 * (T + 1)) s_back = (s_back.1, 0) := by
  have hret := standard_mirror_retraces Q sgn M s_back T hfwd T (Nat.le_refl T)
  have h2 : 2 * (T + 1) = (T + 1 + T) + 1 := by omega
  rw [h2, iterStd_succ, hret]
  simp only [Nat.sub_self, iterStd]
  rcases s_back with ⟨p0, y0⟩
  dsimp at hback hnorm ⊢
  dsimp [stepStd, revStd]
  have hy_eq : ((-(y0 + sgn * M (p0 % Q))) % Q + sgn * M (p0 % Q % Q)) % Q = 0 := by
    rw [Int.emod_emod, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hEq : -(y0 + sgn * M (p0 % Q)) + sgn * M (p0 % Q) = -y0 := by omega
    rw [hEq, ← neg_emod_eq, hback]
    simp
  rw [hy_eq]
  simp [hnorm]

/-- Position confinement corollary: under the double-mirror hypotheses, for EVERY `t : Nat`,
    there exists `j ≤ T` such that `(iterStd t s_back).1 % Q = (iterStd j s_back).1 % Q`. -/
theorem standard_double_mirror_confined (s_back : Int × Int) (T : Nat)
    (hback : s_back.2 % Q = 0)
    (hnorm : s_back.1 % Q = s_back.1)
    (hynorm : s_back.2 = 0)
    (hfwd : ((iterStd Q sgn M T s_back).2 + sgn * M ((iterStd Q sgn M T s_back).1 % Q)) % Q = 0) :
    ∀ t : Nat, ∃ j : Nat, j ≤ T ∧
      (iterStd Q sgn M t s_back).1 % Q = (iterStd Q sgn M j s_back).1 % Q := by
  have hper : iterStd Q sgn M (2 * (T + 1)) s_back = s_back := by
    have h := standard_double_mirror_periodic Q sgn M s_back T hback hnorm hfwd
    rcases s_back with ⟨p0, y0⟩
    dsimp at hynorm h ⊢
    rw [h, hynorm]
  have hmod : ∀ t : Nat, iterStd Q sgn M t s_back = iterStd Q sgn M (t % (2 * (T + 1))) s_back := by
    intro t
    have hdiv : t = (2 * (T + 1)) * (t / (2 * (T + 1))) + t % (2 * (T + 1)) :=
      (Nat.div_add_mod t (2 * (T + 1))).symm
    conv => lhs; rw [hdiv]
    rw [iterStd_add]
    have hmul : ∀ q : Nat, iterStd Q sgn M ((2 * (T + 1)) * q) s_back = s_back := by
      intro q
      induction q with
      | zero => simp [iterStd]
      | succ k ih =>
          rw [Nat.mul_succ, iterStd_add, ih, hper]
    rw [hmul]
  intro t
  rw [hmod t]
  let r := t % (2 * (T + 1))
  have hr : r < 2 * (T + 1) := Nat.mod_lt t (by omega)
  by_cases hle : r ≤ T
  · exact ⟨r, hle, rfl⟩
  · let k := r - (T + 1)
    have hk : k ≤ T := by omega
    have hr_eq : r = T + 1 + k := by omega
    have hret := standard_mirror_retraces Q sgn M s_back T hfwd k hk
    change ∃ j, j ≤ T ∧ (iterStd Q sgn M r s_back).1 % Q = (iterStd Q sgn M j s_back).1 % Q
    rw [hr_eq, hret]
    refine ⟨T - k, by omega, ?_⟩
    dsimp [revStd]
    exact Int.emod_emod _ _

end StandardMap

section AlternatingMap

variable (Q : Int) (M : Int → Int)

/-- One step of the alternating standard map `(x - y, y - p)`:
    `y' = (M(p mod Q) - y) mod Q`, `p' = (y' - p) mod Q`. -/
def stepAlt (st : Int × Int) : Int × Int :=
  let y' := (M (st.1 % Q) - st.2) % Q
  let p' := (y' - st.1) % Q
  (p', y')

def iterAlt : Nat → Int × Int → Int × Int
  | 0, st => st
  | n + 1, st => iterAlt n (stepAlt Q M st)

theorem iterAlt_succ (n : Nat) (st : Int × Int) :
    iterAlt Q M (n + 1) st = stepAlt Q M (iterAlt Q M n st) := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih => exact ih (stepAlt Q M st)

theorem iterAlt_add (a b : Nat) (st : Int × Int) :
    iterAlt Q M (a + b) st = iterAlt Q M b (iterAlt Q M a st) := by
  induction a generalizing st with
  | zero => simp [iterAlt]
  | succ k ih =>
      rw [Nat.succ_add]
      exact ih (stepAlt Q M st)

/-- Time-reversal involution for `(x - y, y - p)`: maps `(p, y)` to `(p mod Q, (M(p mod Q) - y) mod Q)`. -/
def revAlt (st : Int × Int) : Int × Int :=
  (st.1 % Q, (M (st.1 % Q) - st.2) % Q)

theorem stepAlt_rev_invol (st : Int × Int) :
    stepAlt Q M (revAlt Q M (stepAlt Q M st)) = revAlt Q M st := by
  rcases st with ⟨p, y⟩
  dsimp [stepAlt, revAlt]
  simp only [Int.emod_emod]
  let y1 := (M (p % Q) - y) % Q
  let p1 := (y1 - p) % Q
  have hy_new : (M p1 - (M p1 - y1) % Q) % Q = y1 % Q := by
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    have hEq : M p1 - (M p1 - y1) = y1 := by omega
    rw [hEq]
  have hy1_mod : y1 % Q = y1 := Int.emod_emod _ _
  have hp_new : (y1 - p1) % Q = p % Q := by
    rw [Int.sub_emod y1 p1 Q]
    have hp1mod : p1 % Q = (y1 - p) % Q := Int.emod_emod (y1 - p) Q
    rw [hp1mod, ← Int.sub_emod y1 (y1 - p) Q]
    have hEq : y1 - (y1 - p) = p := by omega
    rw [hEq]
  have h1 : (M p1 - (M p1 - y1) % Q) % Q = y1 := by rw [hy_new, hy1_mod]
  have h2 : ((M p1 - (M p1 - y1) % Q) % Q - p1) % Q = p % Q := by rw [h1, hp_new]
  exact Prod.ext h2 h1

/-- Two-step mirror bounce for `(x - y, y - p)`:
    If `(M(p mod Q) - y) mod Q = 0` AND `M((-p) mod Q) = 0`, then two steps land at `revAlt st`. -/
theorem alt_mirror_two_step (st : Int × Int)
    (hmir : (M (st.1 % Q) - st.2) % Q = 0)
    (hout : M ((-st.1) % Q) = 0) :
    stepAlt Q M (stepAlt Q M st) = revAlt Q M st := by
  rcases st with ⟨p, y⟩
  dsimp [stepAlt, revAlt]
  rw [hmir]
  have hp1 : (0 - p) % Q = (-p) % Q := by simp
  rw [hp1]
  have hm1 : M ((-p) % Q % Q) = 0 := by rw [Int.emod_emod, hout]
  rw [hm1]
  have hy2 : (0 - 0) % Q = 0 := by simp
  rw [hy2]
  have hp2 : (0 - (-p) % Q) % Q = p % Q := by
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    have hEq : 0 - -p = p := by omega
    rw [hEq]
  rw [hp2]

/-- Exact Single-Mirror Reflection Theorem for `(x - y, y - p)`. -/
theorem alt_mirror_retraces (s0 : Int × Int) (T : Nat)
    (hmir : (M ((iterAlt Q M T s0).1 % Q) - (iterAlt Q M T s0).2) % Q = 0)
    (hout : M ((-(iterAlt Q M T s0).1) % Q) = 0) :
    ∀ k : Nat, k ≤ T →
      iterAlt Q M (T + 2 + k) s0 = revAlt Q M (iterAlt Q M (T - k) s0) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [Nat.add_zero, Nat.sub_zero]
      have h2 : T + 2 = (T + 1) + 1 := by omega
      rw [h2, iterAlt_succ, iterAlt_succ]
      exact alt_mirror_two_step Q M (iterAlt Q M T s0) hmir hout
  | succ j ih =>
      intro hle
      have hj : j ≤ T := by omega
      have hprev := ih hj
      have hstep_eq : T + 2 + (j + 1) = (T + 2 + j) + 1 := by omega
      rw [hstep_eq, iterAlt_succ, hprev]
      have hsub : T - j = (T - (j + 1)) + 1 := by omega
      rw [hsub, iterAlt_succ]
      exact stepAlt_rev_invol Q M (iterAlt Q M (T - (j + 1)) s0)

/-- Exact Double-Mirror Closed-Orbit Theorem for `(x - y, y - p)`:
    Starting at a backward mirror `(p0, 0)` (with `M((-p0) mod Q) = 0`) and hitting
    a forward mirror at step `T` (with `M((-p_T) mod Q) = 0`), the trajectory is strictly
    periodic of period `2 * T + 4`. -/
theorem alt_double_mirror_periodic (p0 : Int) (T : Nat)
    (hnorm : p0 % Q = p0)
    (hout0 : M ((-p0) % Q) = 0)
    (hmir : (M ((iterAlt Q M T (p0, 0)).1 % Q) - (iterAlt Q M T (p0, 0)).2) % Q = 0)
    (houtT : M ((-(iterAlt Q M T (p0, 0)).1) % Q) = 0) :
    iterAlt Q M (2 * T + 4) (p0, 0) = (p0, 0) := by
  have hret := alt_mirror_retraces Q M (p0, 0) T hmir houtT T (Nat.le_refl T)
  have h2 : 2 * T + 4 = ((T + 2 + T) + 1) + 1 := by omega
  rw [h2, iterAlt_succ, iterAlt_succ, hret]
  simp only [Nat.sub_self, iterAlt]
  have hmir0 : (M ((revAlt Q M (p0, 0)).1 % Q) - (revAlt Q M (p0, 0)).2) % Q = 0 := by
    dsimp [revAlt]
    rw [Int.emod_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
    have hEq : M (p0 % Q) - (M (p0 % Q) - 0) = 0 := by omega
    rw [hEq]
    simp
  have hout0' : M ((-(revAlt Q M (p0, 0)).1) % Q) = 0 := by
    dsimp [revAlt]
    rw [hnorm]
    exact hout0
  have htwo := alt_mirror_two_step Q M (revAlt Q M (p0, 0)) hmir0 hout0'
  rw [htwo]
  dsimp [revAlt]
  rw [hnorm, hnorm]
  rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  have hEq : M p0 - (M p0 - 0) = 0 := by omega
  rw [hEq]
  simp

end AlternatingMap

/-! ## Section 4: Base-256 Arithmetic, Standard Width `D = 1`, and No-Early-Hit Lemma -/

theorem dvd_255_pow256_sub_one (W : Nat) : 255 ∣ (256 ^ W - 1) := by
  induction W with
  | zero => simp
  | succ k ih =>
      rcases ih with ⟨q, hq⟩
      have hpos : 1 ≤ 256 ^ k := one_le_pow_nat 256 (by omega) k
      refine ⟨256 * q + 1, ?_⟩
      rw [Nat.pow_succ]
      omega

theorem rep255_mul_255 (W : Nat) :
    255 * ((256 ^ W - 1) / 255) = 256 ^ W - 1 :=
  Nat.mul_div_cancel' (dvd_255_pow256_sub_one W)

/-- At `w = 2^(r + 4)` (`r >= 2`, so `w >= 64` and `16 | w`) and `N = 2^(w - 15)`,
    the journal's standard width formula `16 * ceil(log2(N + 2) / 16)` equals `w`
    exactly (since `2^(w - 16) < N + 2 <= 2^w`), and `w | N`. -/
theorem standard_width_power_of_two (r : Nat) (hr : 2 ≤ r) :
    let w := 2 ^ (r + 4)
    let N := 2 ^ (w - 15)
    16 ∣ w ∧ 2 ^ (w - 16) < N + 2 ∧ N + 2 ≤ 2 ^ w ∧ w ∣ N := by
  intro w N
  have hw_ge : 64 ≤ w := by
    have h2 : 2 ^ 6 ≤ 2 ^ (r + 4) := pow2_le_pow2 (by omega)
    simpa [w] using h2
  have h16 : 16 ∣ w := by
    refine ⟨2 ^ r, ?_⟩
    show 2 ^ (r + 4) = 16 * 2 ^ r
    rw [Nat.pow_add]
    have : 2 ^ 4 = 16 := by decide
    rw [this, Nat.mul_comm]
  have hlt : 2 ^ (w - 16) < N + 2 := by
    have hpow : 2 ^ (w - 16) < 2 ^ (w - 15) := pow2_lt_pow2 (by omega)
    dsimp [N]
    omega
  have hle : N + 2 ≤ 2 ^ w := by
    have h1 : 2 ^ (w - 15) * 2 ≤ 2 ^ w := by
      rw [← Nat.pow_succ]
      exact pow2_le_pow2 (by omega)
    have h2 : 2 ≤ 2 ^ (w - 15) := by
      have : 2 ^ 1 ≤ 2 ^ (w - 15) := pow2_le_pow2 (by omega)
      simpa using this
    dsimp [N]
    omega
  have hw_dvd_N : w ∣ N := by
    have hlin : ∀ m : Nat, 6 ≤ m → m + 15 ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
          by_cases hk : 6 ≤ k
          · have h1 := ih hk
            rw [Nat.pow_succ]
            omega
          · have hk5 : k = 5 := by omega
            subst hk5
            decide
    have hle_exp : r + 4 ≤ w - 15 := by
      have := hlin (r + 4) (by omega)
      dsimp [w]
      omega
    refine ⟨2 ^ (w - 15 - (r + 4)), ?_⟩
    dsimp [w, N]
    rw [← Nat.pow_add]
    congr 1
    omega
  exact ⟨h16, hlt, hle, hw_dvd_N⟩

/-- Rational-step no-early-hit lemma:
    If `d * y = m * Q + s` with `1 <= t < d`, `¬ (d ∣ t * m)`, `0 <= a < L`,
    and `d * (L + s_abs) < Q` (with `-s_abs <= s <= s_abs`), then `(a + t * y) % Q >= L`. -/
theorem rational_step_no_early_hit
    (Q L d m t a y s s_abs : Int)
    (hQ : 0 < Q) (hd : 0 < d)
    (ht1 : 1 ≤ t) (ht2 : t < d)
    (ha0 : 0 ≤ a) (haL : a < L)
    (hy : d * y = m * Q + s)
    (hs1 : -s_abs ≤ s) (hs2 : s ≤ s_abs) (hs0 : 0 ≤ s_abs)
    (hndvd : ¬ (d ∣ t * m))
    (hgap : d * (L + s_abs) < Q) :
    L ≤ (a + t * y) % Q := by
  by_cases hok : L ≤ (a + t * y) % Q
  · exact hok
  · exfalso
    have hlt' : (a + t * y) % Q < L := by omega
    have hge0 : 0 ≤ (a + t * y) % Q := Int.emod_nonneg _ (by omega)
    let r := (a + t * y) % Q
    let q := (a + t * y) / Q
    have hdiv : a + t * y = Q * q + r :=
      (Int.ediv_add_emod (a + t * y) Q).symm
    have hmul : (d * q - t * m) * Q = d * a + t * s - d * r := by
      have h1 : d * (a + t * y) = d * (Q * q + r) := congrArg (d * ·) hdiv
      have h2 : d * (a + t * y) = d * a + t * (d * y) := by
        rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm d t, Int.mul_assoc]
      rw [hy] at h2
      have h3 : d * a + t * (m * Q + s) = t * m * Q + (d * a + t * s) := by
        rw [Int.mul_add, ← Int.mul_assoc]
        omega
      have h4 : d * (Q * q + r) = d * q * Q + d * r := by
        rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm d Q, Int.mul_assoc]
        have : Q * (d * q) = d * q * Q := Int.mul_comm _ _
        omega
      have h5 : (d * q - t * m) * Q = d * q * Q - t * m * Q := Int.sub_mul _ _ _
      omega
    have hts_up : t * s ≤ d * s_abs := by
      have h1 : t * s ≤ t * s_abs := Int.mul_le_mul_of_nonneg_left hs2 (by omega)
      have h2 : t * s_abs ≤ d * s_abs := Int.mul_le_mul_of_nonneg_right (by omega) hs0
      omega
    have hts_lo : -(d * s_abs) ≤ t * s := by
      have h1 : t * (-s_abs) ≤ t * s := Int.mul_le_mul_of_nonneg_left hs1 (by omega)
      have h2 : t * (-s_abs) = -(t * s_abs) := Int.mul_neg t s_abs
      have h3 : t * s_abs ≤ d * s_abs := Int.mul_le_mul_of_nonneg_right (by omega) hs0
      omega
    have hda : 0 ≤ d * a := Int.mul_nonneg (by omega) ha0
    have hda_lt : d * a < d * L := Int.mul_lt_mul_of_pos_left haL hd
    have hdr : 0 ≤ d * r := Int.mul_nonneg (by omega) hge0
    have hdr_lt : d * r < d * L := Int.mul_lt_mul_of_pos_left hlt' hd
    have hdist : d * L + d * s_abs = d * (L + s_abs) := (Int.mul_add d L s_abs).symm
    have hRHS_lt : d * a + t * s - d * r < Q := by omega
    have hRHS_gt : -Q < d * a + t * s - d * r := by omega
    have hzero : d * q - t * m = 0 := by
      by_cases heq0 : d * q - t * m = 0
      · exact heq0
      · exfalso
        rcases Int.lt_or_gt_of_ne heq0 with hneg | hpos
        · have hle : d * q - t * m ≤ -1 := by omega
          have hmul_le : (d * q - t * m) * Q ≤ (-1) * Q :=
            Int.mul_le_mul_of_nonneg_right hle (by omega)
          omega
        · have hge : 1 ≤ d * q - t * m := by omega
          have hmul_ge : 1 * Q ≤ (d * q - t * m) * Q :=
            Int.mul_le_mul_of_nonneg_right hge (by omega)
          omega
    have hdvd : d ∣ t * m := ⟨q, by omega⟩
    exact hndvd hdvd

end PreArithTwoAluExclusion
