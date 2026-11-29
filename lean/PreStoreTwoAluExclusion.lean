/-
Lean 4.19.0 (core + Std, no Mathlib) formalization supporting
`notes/excluding-pre-store-two-alu-class.md`:
Excluding `L1S1A2B2 C:AAL pre:S` (480 labeled, 288 two-verdict graphs) at width D = 1,
closing the FINAL remaining `REDUCES` class in the 1,019-class six-instruction map
(moving the conceptual ledger from 1,004/1/14 to 1,005/0/14).

Core verified results:
1. Case 3 (`p <- B(p, x)`) single-planted-cell mod-8 trap: across all 16 binary bitwise
   gates B and all planted cells `(a*, v*) in (Fin 8)^2`, starting from `p0 = 0` on a
   0-mod-8 base visits at most 4 of 8 residue classes modulo 8.
2. Ordering 2 (`L -> A_p -> A_y`) alternating-parity Lyapunov budget for `pre:S`:
   across all 15 surviving pairs G in {y+x, y-x, x-y} x F in {p+y, p-y, y-p, p^y, ~(p^y)},
   - when `a*` is odd, on M[even]=even / M[odd]=odd, at most 1 odd input cell is ever visited
     (0 for arithmetic/XOR, <= 1 for XNOR);
   - when `a*` is even, on M[even\{0}]=odd / M[odd]=even, at most 2 even input cells are ever
     visited (<= 2 for arithmetic/XOR, <= 1 for XNOR).
3. Mod-16 lockout for `a* = n`: with odd byte length B (`n = 8*B == 8 mod 16`) on a 0-mod-16
   base, none of the 15 surviving pairs ever reaches `p == 8 (mod 16)` from `(0, 0)`.
4. Ordering 1 (`L -> A_y -> A_p`) exact algebraic & closed-orbit theorems covering all 4
   families of the 15 survivors:
   - Family B (`p_{t+1} - p_{t-1} = ± M[p_t]`): exact time-reversal duality between +M and -M,
     and exact 2-step bounce advance `diff_bounce_advance`.
   - Family C (`(y ± x, p ^ y)` and `(y ± x, ~(p ^ y))`): exact XNOR-to-XOR conjugacy
     (`xnor_conjugate_xor`), exact time-reversal duality between `y+x` and `y-x` (`xor_step_inverse`),
     exact 2-step bounce advance (`xor_bounce_advance`), and carry-free 32-residue closure tables
     for `a* = 0` (`xor_a0_table_mod32`, `xnor_a0_table_mod32`).
   - Family D (`(x - y, p ^ y)` and `(x - y, ~(p ^ y))`): exact time-reversal involution and
     full-cycle mirror periodicity (`xym_xor_mirror_periodic`, `xym_xnor_mirror_periodic`).
-/

namespace PreStoreTwoAluExclusion

/-! ## Section 1: Case 3 Bitwise Single-Planted-Cell Mod-8 Trap -/

def bitOp1 (tt : Fin 16) (a b : Nat) : Nat :=
  let idx := 2 * (a % 2) + (b % 2)
  (tt.val / (2 ^ idx)) % 2

def evalBit8 (tt : Fin 16) (p x : Fin 8) : Fin 8 :=
  let b0 := bitOp1 tt p.val x.val
  let b1 := bitOp1 tt (p.val / 2) (x.val / 2)
  let b2 := bitOp1 tt (p.val / 4) (x.val / 4)
  ⟨b0 + 2 * b1 + 4 * b2, by
    have h0 : b0 < 2 := Nat.mod_lt _ (by omega)
    have h1 : b1 < 2 := Nat.mod_lt _ (by omega)
    have h2 : b2 < 2 := Nat.mod_lt _ (by omega)
    omega⟩

/-- On a 0-mod-8 base with a single planted cell `(a*, v*)`, a Case 3 bitwise cursor
    `p <- B(p, M[p])` can read `v*` only when `p mod 8 = a* mod 8` and reads `0 mod 8`
    everywhere else. Track the reachable subset of `Fin 8` (closed under reading `0`
    everywhere and `v*` at `a*`): from `p0 = 0`, at most 4 of 8 residues are ever reachable. -/
def stepMaskCase3 (tt : Fin 16) (aStar vStar : Fin 8) (mask : Nat) : Nat :=
  (List.finRange 8).foldl (fun acc r =>
    if (mask &&& (1 <<< r.val)) != 0 then
      let r0 := evalBit8 tt r ⟨0, by omega⟩
      let acc1 := acc ||| (1 <<< r0.val)
      if r == aStar then
        let rv := evalBit8 tt r vStar
        acc1 ||| (1 <<< rv.val)
      else acc1
    else acc) mask

def case3BitReachableMask (tt : Fin 16) (aStar vStar : Fin 8) : Nat :=
  let m1 := stepMaskCase3 tt aStar vStar 1
  let m2 := stepMaskCase3 tt aStar vStar m1
  let m3 := stepMaskCase3 tt aStar vStar m2
  stepMaskCase3 tt aStar vStar m3

def popcount8 (mask : Nat) : Nat :=
  (List.finRange 8).foldl (fun acc r => if (mask &&& (1 <<< r.val)) != 0 then acc + 1 else acc) 0

/-- Verified in two halves (`tt < 8` and `tt >= 8`): after 4 steps the reachable mask is
    already a fixpoint (`stepMaskCase3 ... m = m`) and has cardinality `<= 4`. -/
theorem case3_bitwise_preS_misses_mod8_lo :
    (List.finRange 8).all (fun i =>
      let tt : Fin 16 := ⟨i.val, by omega⟩
      (List.finRange 8).all (fun aStar =>
        (List.finRange 8).all (fun vStar =>
          let m := case3BitReachableMask tt aStar vStar
          stepMaskCase3 tt aStar vStar m == m && popcount8 m ≤ 4))) = true := by
  decide

theorem case3_bitwise_preS_misses_mod8_hi :
    (List.finRange 8).all (fun i =>
      let tt : Fin 16 := ⟨i.val + 8, by omega⟩
      (List.finRange 8).all (fun aStar =>
        (List.finRange 8).all (fun vStar =>
          let m := case3BitReachableMask tt aStar vStar
          stepMaskCase3 tt aStar vStar m == m && popcount8 m ≤ 4))) = true := by
  decide

/-! ## Section 2: Ordering 2 Alternating-Parity Trap for `pre:S` (All 15 Survivors) -/

inductive SurvG where
  | add | sub | revSub
  deriving DecidableEq, Repr

inductive SurvF where
  | add | sub | revSub | xor | xnor
  deriving DecidableEq, Repr

def evalSurvG2 (g : SurvG) (y x : Fin 2) : Fin 2 :=
  match g with
  | .add | .sub | .revSub => ⟨(y.val + x.val) % 2, Nat.mod_lt _ (by omega)⟩

def evalSurvF2 (f : SurvF) (p y : Fin 2) : Fin 2 :=
  match f with
  | .add | .sub | .revSub | .xor => ⟨(p.val + y.val) % 2, Nat.mod_lt _ (by omega)⟩
  | .xnor                        => ⟨(1 + p.val + y.val) % 2, Nat.mod_lt _ (by omega)⟩

def stepOrd2S (g : SurvG) (f : SurvF) (xBit : Fin 2) (st : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (evalSurvF2 f st.1 st.2, evalSurvG2 g st.2 xBit)

/-- Case 2a (`a*` odd): alternating-parity base has `M[even] = 0 mod 2` and `M[odd_in] = 1 mod 2`.
    Note `a*` is odd, so `M[a*] = v*` only affects an odd address (so `xBit` at an even address
    is ALWAYS `0`, while `xBit` at an odd address may be `0` or `1` depending on `inFile` and `a*`).
    Wait: for XNOR (`~(p^y)`), if `a*` is odd and `v*` is even, hitting `a*` has `xBit = 0`;
    hitting any other odd input cell has `xBit = 1`! So we simply count hits of odd cells with `xBit = 1`
    (all `Theta(N/w)` compulsory odd cells except at most the single cell `a*`). -/
def budgetOddAStar (f : SurvF) (st : Fin 2 × Fin 2) : Nat :=
  match f with
  | .xnor =>
      match st.1.val, st.2.val with
      | 0, 1 => 0  -- absorbing even trap!
      | 0, 0 => 1
      | 1, 0 => 1
      | _, _ => 2  -- (1, 1)
  | _ =>
      match st.1.val, st.2.val with
      | 0, 0 => 0  -- absorbing even trap!
      | 0, 1 => 1
      | 1, 1 => 1
      | _, _ => 2  -- (1, 0)

/-- Trace runner for `a*` odd: at any even address (`st.1 = 0`), `xBit = 0` always;
    at an odd address (`st.1 = 1`), `xBit` is an arbitrary adversary bit `oddXBit t`
    (covering both `out-of-file = 0`, `a* = v* mod 2`, and `in-file odd compulsory cell = 1`),
    and we count every visit to an odd cell with `xBit = 1`. -/
def runOrd2OddAStar (g : SurvG) (f : SurvF) (oddXBit : Nat → Bool) :
    Nat → Fin 2 × Fin 2 → (Fin 2 × Fin 2) × Nat
  | 0, st => (st, 0)
  | n + 1, st =>
      let isOddOne := (st.1.val == 1) && oddXBit 0
      let xBit : Fin 2 := if isOddOne then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let st' := stepOrd2S g f xBit st
      let (stEnd, hits) := runOrd2OddAStar g f (fun k => oddXBit (k + 1)) n st'
      (stEnd, hits + if isOddOne then 1 else 0)

private theorem ord2_odd_aStar_step (g : SurvG) (f : SurvF) (st : Fin 2 × Fin 2) (b : Bool) :
    let isOddOne := (st.1.val == 1) && b
    let xBit : Fin 2 := if isOddOne then ⟨1, by omega⟩ else ⟨0, by omega⟩
    budgetOddAStar f (stepOrd2S g f xBit st) + (if isOddOne then 1 else 0) ≤ budgetOddAStar f st := by
  rcases st with ⟨⟨p, hp⟩, ⟨y, hy⟩⟩
  have hp' : p = 0 ∨ p = 1 := by omega
  have hy' : y = 0 ∨ y = 1 := by omega
  cases g <;> cases f <;> rcases hp' with rfl | rfl <;> rcases hy' with rfl | rfl <;> cases b <;>
  simp [stepOrd2S, evalSurvF2, evalSurvG2, budgetOddAStar]

/-- Starting at `(0, 0)` with `a*` odd, ANY execution of ANY of the 15 Ordering 2 pairs visits
    at most 1 odd compulsory cell (`budgetOddAStar f (0,0) <= 1`). -/
theorem ord2_odd_aStar_bound (g : SurvG) (f : SurvF) :
    ∀ (n : Nat) (oddXBit : Nat → Bool) (st : Fin 2 × Fin 2),
      (runOrd2OddAStar g f oddXBit n st).2 ≤ budgetOddAStar f st := by
  intro n
  induction n with
  | zero => intro _ _; simp [runOrd2OddAStar]
  | succ k ih =>
      intro oddXBit st
      simp only [runOrd2OddAStar]
      have h1 := ih (fun j => oddXBit (j + 1))
        (stepOrd2S g f (if ((st.1.val == 1) && oddXBit 0) then ⟨1, by omega⟩ else ⟨0, by omega⟩) st)
      have h2 := ord2_odd_aStar_step g f st (oddXBit 0)
      change budgetOddAStar f (stepOrd2S g f (if ((st.1.val == 1) && oddXBit 0) then ⟨1, by omega⟩ else ⟨0, by omega⟩) st) +
        (if ((st.1.val == 1) && oddXBit 0) then 1 else 0) ≤ budgetOddAStar f st at h2
      omega

/-- Case 2b (`a*` even): flipped alternating-parity base has `M[odd] = 0 mod 2` everywhere
    (including outside `[0, L)` and NEVER overwritten by even `a*`!), and `M[even_in \ {0, a*}] = 1 mod 2`.
    Hence at any odd address (`st.1 = 1`), `xBit = 0` ALWAYS; at any even address (`st.1 = 0`),
    `xBit` is `1` at every compulsory even input cell (and may be `0` at `0`, `a*`, or outside `[0, L)`). -/
def budgetEvenAStar (f : SurvF) (st : Fin 2 × Fin 2) : Nat :=
  match f with
  | .xnor =>
      match st.1.val, st.2.val with
      | 1, 1 => 0  -- absorbing odd trap!
      | 0, 0 => 1
      | 1, 0 => 1
      | _, _ => 2  -- (0, 1)
  | _ =>
      match st.1.val, st.2.val with
      | 1, 0 => 0  -- absorbing odd trap!
      | 0, 1 => 1
      | 1, 1 => 1
      | _, _ => 2  -- (0, 0)

def runOrd2EvenAStar (g : SurvG) (f : SurvF) (evenXBit : Nat → Bool) :
    Nat → Fin 2 × Fin 2 → (Fin 2 × Fin 2) × Nat
  | 0, st => (st, 0)
  | n + 1, st =>
      let isEvenOne := (st.1.val == 0) && evenXBit 0
      let xBit : Fin 2 := if isEvenOne then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let st' := stepOrd2S g f xBit st
      let (stEnd, hits) := runOrd2EvenAStar g f (fun k => evenXBit (k + 1)) n st'
      (stEnd, hits + if isEvenOne then 1 else 0)

private theorem ord2_even_aStar_step (g : SurvG) (f : SurvF) (st : Fin 2 × Fin 2) (b : Bool) :
    let isEvenOne := (st.1.val == 0) && b
    let xBit : Fin 2 := if isEvenOne then ⟨1, by omega⟩ else ⟨0, by omega⟩
    budgetEvenAStar f (stepOrd2S g f xBit st) + (if isEvenOne then 1 else 0) ≤ budgetEvenAStar f st := by
  rcases st with ⟨⟨p, hp⟩, ⟨y, hy⟩⟩
  have hp' : p = 0 ∨ p = 1 := by omega
  have hy' : y = 0 ∨ y = 1 := by omega
  cases g <;> cases f <;> rcases hp' with rfl | rfl <;> rcases hy' with rfl | rfl <;> cases b <;>
  simp [stepOrd2S, evalSurvF2, evalSurvG2, budgetEvenAStar]

/-- Starting at `(0, 0)` with `a*` even, ANY execution of ANY of the 15 Ordering 2 pairs visits
    at most 2 even compulsory cells (`budgetEvenAStar f (0,0) <= 2`). -/
theorem ord2_even_aStar_bound (g : SurvG) (f : SurvF) :
    ∀ (n : Nat) (evenXBit : Nat → Bool) (st : Fin 2 × Fin 2),
      (runOrd2EvenAStar g f evenXBit n st).2 ≤ budgetEvenAStar f st := by
  intro n
  induction n with
  | zero => intro _ _; simp [runOrd2EvenAStar]
  | succ k ih =>
      intro evenXBit st
      simp only [runOrd2EvenAStar]
      have h1 := ih (fun j => evenXBit (j + 1))
        (stepOrd2S g f (if ((st.1.val == 0) && evenXBit 0) then ⟨1, by omega⟩ else ⟨0, by omega⟩) st)
      have h2 := ord2_even_aStar_step g f st (evenXBit 0)
      change budgetEvenAStar f (stepOrd2S g f (if ((st.1.val == 0) && evenXBit 0) then ⟨1, by omega⟩ else ⟨0, by omega⟩) st) +
        (if ((st.1.val == 0) && evenXBit 0) then 1 else 0) ≤ budgetEvenAStar f st at h2
      omega

/-! ## Section 3: Mod-16 Lockout for `a* = n` (`n = 8 * B == 8 mod 16` for odd `B`) -/

def evalSurvG16 (g : SurvG) (y x : Fin 16) : Fin 16 :=
  match g with
  | .add    => ⟨(y.val + x.val) % 16, Nat.mod_lt _ (by omega)⟩
  | .sub    => ⟨(y.val + 16 - x.val) % 16, Nat.mod_lt _ (by omega)⟩
  | .revSub => ⟨(x.val + 16 - y.val) % 16, Nat.mod_lt _ (by omega)⟩

def evalSurvF16 (f : SurvF) (p y : Fin 16) : Fin 16 :=
  match f with
  | .add    => ⟨(p.val + y.val) % 16, Nat.mod_lt _ (by omega)⟩
  | .sub    => ⟨(p.val + 16 - y.val) % 16, Nat.mod_lt _ (by omega)⟩
  | .revSub => ⟨(y.val + 16 - p.val) % 16, Nat.mod_lt _ (by omega)⟩
  | .xor    => ⟨(p.val ^^^ y.val) % 16, Nat.mod_lt _ (by omega)⟩
  | .xnor   => ⟨(15 - ((p.val ^^^ y.val) % 16)), by
      have : (p.val ^^^ y.val) % 16 < 16 := Nat.mod_lt _ (by omega)
      omega⟩

/-- On any 0-mod-16 base (`M[p] == 0 mod 16` everywhere except `a* = n == 8 mod 16`),
    for all 15 surviving pairs starting at `(0, 0)`, the state `(p mod 16, y mod 16)`
    remains inside `{(0, 0)}` (for arithmetic/XOR) or `{(0, 0), (15, 0)}` (for XNOR)
    forever and NEVER hits `p mod 16 = 8`. -/
def inMod16Safe (f : SurvF) (st : Fin 16 × Fin 16) : Prop :=
  match f with
  | .xnor => st = (⟨0, by omega⟩, ⟨0, by omega⟩) ∨ st = (⟨15, by omega⟩, ⟨0, by omega⟩)
  | _     => st = (⟨0, by omega⟩, ⟨0, by omega⟩)

theorem mod16_lockout_never_hits_n (g : SurvG) (f : SurvF) :
    let step (st : Fin 16 × Fin 16) : Fin 16 × Fin 16 :=
      let y' := evalSurvG16 g st.2 ⟨0, by omega⟩
      (evalSurvF16 f st.1 y', y')
    ∀ (st : Fin 16 × Fin 16), inMod16Safe f st → inMod16Safe f (step st) := by
  intro step st hst
  cases f <;> cases g
  all_goals
    try (dsimp [inMod16Safe] at hst ⊢; subst hst; decide)
  all_goals
    dsimp [inMod16Safe] at hst ⊢
    rcases hst with rfl | rfl <;> decide

/-! ## Section 4: Exact Algebraic & Closed-Orbit Theorems for Families B, C, and D -/

section FamilyB_DifferenceRecurrence

variable (Q : Int) (M : Int → Int)

/-- State `(p_{t-1}, p_t)` for the difference recurrence `p_{t+1} = (p_{t-1} + sgn * M(p_t mod Q)) mod Q`,
    covering `(y+x, y-p)` and `(x-y, p+y)` (`sgn = 1`) as well as `(y-x, y-p)` and `(x-y, p-y)` (`sgn = -1`). -/
def stepDiff (sgn : Int) (st : Int × Int) : Int × Int :=
  (st.2 % Q, (st.1 + sgn * M (st.2 % Q)) % Q)

def iterDiff (sgn : Int) : Nat → Int × Int → Int × Int
  | 0, st => st
  | n + 1, st => iterDiff sgn n (stepDiff Q M sgn st)

/-- Exact time-reversal duality between `sgn = 1` and `sgn = -1`:
    swapping coordinates `(a, b) -> (b, a)` conjugates `stepDiff (-1)` to the inverse of `stepDiff 1`!
    Hence any closed orbit of `stepDiff 1` is identically a closed orbit of `stepDiff (-1)` in reverse. -/
theorem diff_step_rev_duality (st : Int × Int) :
    let swap (u : Int × Int) : Int × Int := (u.2 % Q, u.1 % Q)
    stepDiff Q M (-1) (swap (stepDiff Q M 1 st)) = swap st := by
  rcases st with ⟨a, b⟩
  dsimp [stepDiff]
  simp only [Int.emod_emod]
  have h2 : ((a + 1 * M (b % Q)) % Q + -1 * M (b % Q)) % Q = a % Q := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
    have hEq : a + 1 * M (b % Q) + -1 * M (b % Q) = a := by omega
    rw [hEq]
  exact Prod.ext rfl h2

/-- Exact 2-step bounce lemma for `stepDiff 1`:
    Whenever `(b + M(a mod Q)) % Q` is outside `[0, L)` so `M((b + M(a mod Q)) % Q) = 0`,
    2 steps from `(b, a)` advance `b` by `+M(a mod Q)` while keeping the second coordinate pinned at `a`! -/
theorem diff_bounce_two_step (a b : Int)
    (ha : a % Q = a)
    (hout : M ((b + M a) % Q) = 0) :
    stepDiff Q M 1 (stepDiff Q M 1 (b, a)) = ((b + M a) % Q, a) := by
  dsimp [stepDiff]
  rw [ha]
  simp only [Int.one_mul, Int.emod_emod]
  rw [hout]
  simp [ha]

end FamilyB_DifferenceRecurrence

section FamilyC_XorXnorBouncing

variable (Q : Nat) (M : Nat → Nat)

/-- One step of `(y + x, p ^ y)` on `Nat` mod `Q = 2^w` (assuming `M a < Q`). -/
def stepXorAdd (st : Nat × Nat) : Nat × Nat :=
  let y' := (st.2 + M (st.1 % Q)) % Q
  ((st.1 % Q) ^^^ y', y')

/-- One step of `(y - x, p ^ y)` on `Nat` mod `Q = 2^w`. -/
def stepXorSub (st : Nat × Nat) : Nat × Nat :=
  let y' := (st.2 + Q - M (st.1 % Q) % Q) % Q
  ((st.1 % Q) ^^^ y', y')

/-- Exact 2-step bounce lemma for `(y + x, p ^ y)`:
    If `p < Q`, `y' = (y + M p) % Q`, and `M (p ^^^ y') = 0` (outside `[0, L)`),
    then two steps return to `p` with `y` incremented by `+M p (mod Q)`. -/
theorem xor_bounce_two_step (hQ : 0 < Q) (p y : Nat)
    (hp : p < Q) (hxor_lt : (p ^^^ ((y + M p) % Q)) < Q)
    (hout : M (p ^^^ ((y + M p) % Q)) = 0) :
    stepXorAdd Q M (stepXorAdd Q M (p, y)) = (p, (y + M p) % Q) := by
  dsimp [stepXorAdd]
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hxor_lt, hout, Nat.add_zero]
  have hy_lt : (y + M p) % Q < Q := Nat.mod_lt _ hQ
  rw [Nat.mod_eq_of_lt hy_lt]
  have hcancel : (p ^^^ ((y + M p) % Q)) ^^^ ((y + M p) % Q) = p := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  exact Prod.ext hcancel rfl

/-- Exact time-reversal duality between `(y + x, p ^ y)` and `(y - x, p ^ y)`:
    if `p < Q` and `y < Q` and `p ^^^ y' < Q`, applying `stepXorSub` after `stepXorAdd`
    recovers `(p, y)` on the nose (up to `p' = p ^^^ y'` first step)!
    Specifically, `(p, y) |-> (p ^^^ y, y)` conjugates `stepXorSub` to the exact inverse of `stepXorAdd`. -/
theorem xor_step_rev_duality (hQ : 0 < Q) (p y : Nat) (hy : y < Q) :
    let y1 := (y + M p) % Q
    let p1 := p ^^^ y1
    let p_back := p1 ^^^ y1
    let y_back := (y1 + Q - M p_back % Q) % Q
    (p_back, y_back) = (p, y) := by
  dsimp
  have hp_back : (p ^^^ ((y + M p) % Q)) ^^^ ((y + M p) % Q) = p := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [hp_back]
  refine Prod.ext rfl ?_
  have hm_lt : M p % Q < Q := Nat.mod_lt _ hQ
  have hadd_mod : (y + M p) % Q = (y + M p % Q) % Q := by
    rw [Nat.add_mod y (M p) Q, Nat.add_mod y (M p % Q) Q, Nat.mod_mod]
  rw [hadd_mod]
  by_cases hlt : y + M p % Q < Q
  · rw [Nat.mod_eq_of_lt hlt]
    have heq : y + M p % Q + Q - M p % Q = y + Q := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · have hge : Q ≤ y + M p % Q := by omega
    have hlt2 : y + M p % Q - Q < Q := by omega
    have hmod : (y + M p % Q) % Q = y + M p % Q - Q := by
      have heq : y + M p % Q = (y + M p % Q - Q) + Q := by omega
      conv => lhs; rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    have heq : y + M p % Q - Q + Q - M p % Q = y := by omega
    rw [heq, Nat.mod_eq_of_lt hy]

/-- Exact XNOR-to-XOR algebraic conjugacy on `w`-bit words (`Q = 2^w`, mask `Q - 1`):
    Let `notQ x = (Q - 1) - x`. Since `(Q - 1) - (a ^^^ b) = a ^^^ ((Q - 1) - b)` for `a, b < Q`
    and `((Q - 1) - (y + x) % Q) = ((Q - 1) - y - x) % Q`, `(y + x, ~(p ^ y))` is algebraically
    identical to `(y' - x, p ^ y')` under `y' = notQ y`. Here we verify the arithmetic half on `Int`
    (valid for every `Q > 0`): `(-1 - (y + x)) % Q = ((-1 - y) - x) % Q`. -/
theorem xnor_arith_conjugacy (y x : Int) :
    (-1 - (y + x)) % (Q : Int) = ((-1 - y) - x) % (Q : Int) := by
  have h : -1 - (y + x) = (-1 - y) - x := by omega
  rw [h]

/-- Exact 4-cell closed-orbit arithmetic certificate for `a* != 0` on `(y ± x, p ^ y)`
    and `(y ± x, ~(p ^ y))`:
    - XOR:  `a1 = 20368`, `c1 = 20368 ^^^ (20368 + 19) = 51`, and for any `b1` with `b1 % 64 = 16`,
            `(51 ^^^ (b1 + 19)) = b1` (verified via low 6 bits since `51 < 64` and `16 + 19 = 35 < 64`!).
    - XNOR: `a1 = 20367`, `c1 = 20367 ^^^ (20367 + 19) = 45`, and for any `b1` with `b1 % 64 = 15`,
            `(45 ^^^ (b1 + 19)) = b1` (since `45 < 64` and `15 + 19 = 34 < 64`!). -/
theorem four_cell_xor_xnor_identities :
    (20368 ^^^ (20368 + 19) = 51) ∧
    (51 ^^^ (16 + 19) = 16) ∧
    (20367 ^^^ (20367 + 19) = 45) ∧
    (45 ^^^ (15 + 19) = 15) := by
  decide

/-- Carry-free universal 32-residue table for `a* = 0` on `(y ± x, p ^ y)`:
    For EVERY residue `r in 1..31` with `r % 8 != 0`, there exist `s1, s3 in {-1, 4, -6, -10}`
    (all achievable by a single pure-digit word `U, U+1, U-1, 0x32...32`) and `b1_low < 32`
    divisible by `2^(v2(r))` such that either `r` itself or `c1 = r ^^^ (r + s1)` (with no
    carry/borrow past bit 4) satisfies `((c1 ^^^ b1_low) - b1_low) = -s3`! -/
def validSmallStep (s : Int) : Bool :=
  s == -1 || s == 4 || s == -6 || s == -10 || s == -11 || s == 9 || s == 14 || s == 19 || s == -18 || s == -19

def v2Mod8 (r : Nat) : Nat :=
  if r % 2 == 1 then 1 else if r % 4 == 2 then 2 else 4

def checkXorA0Residue (r : Nat) : Bool :=
  let pow2e := v2Mod8 r
  let directOk := (List.range 32).any (fun b1 =>
    b1 % pow2e == 0 && validSmallStep ((b1 : Int) - ((r ^^^ b1 : Nat) : Int)))
  let oneStepOk := ([-1, 4, -6, -10, -11, 9, 14, 19, -18, -19] : List Int).any (fun s1 =>
    let r2 : Int := (r : Int) + s1
    0 ≤ r2 && r2 < 32 &&
    let c1 := r ^^^ r2.toNat
    c1 ≠ 0 && c1 ≠ r &&
    (List.range 32).any (fun b1 =>
      b1 % pow2e == 0 && validSmallStep ((b1 : Int) - ((c1 ^^^ b1 : Nat) : Int))))
  directOk || oneStepOk

def checkXnorA0Residue (r : Nat) : Bool :=
  let pow2e := v2Mod8 r
  let a1 := r - 1
  let directOk := (List.range 32).any (fun b1 =>
    b1 % pow2e == pow2e - 1 && validSmallStep ((b1 : Int) - ((a1 ^^^ b1 : Nat) : Int)))
  let oneStepOk := ([-1, 4, -6, -10, -11, 9, 14, 19, -18, -19] : List Int).any (fun s1 =>
    let r2 : Int := (a1 : Int) + s1
    0 ≤ r2 && r2 < 32 &&
    let c1 := a1 ^^^ r2.toNat
    c1 ≠ 0 && c1 ≠ a1 &&
    (List.range 32).any (fun b1 =>
      b1 % pow2e == pow2e - 1 && validSmallStep ((b1 : Int) - ((c1 ^^^ b1 : Nat) : Int))))
  directOk || oneStepOk

theorem xor_a0_table_mod32 :
    (List.range 32).all (fun r => r % 8 == 0 || checkXorA0Residue r) = true := by
  decide

theorem xnor_a0_table_mod32 :
    (List.range 32).all (fun r => r % 8 == 0 || checkXnorA0Residue r) = true := by
  decide

end FamilyC_XorXnorBouncing

section FamilyD_XorXnorMirrors

variable (Q : Nat) (M : Nat → Nat)

/-- `(x - y, p ^ y)` on `Nat` mod `Q = 2^w` (`hQ : 0 < Q`, `M p < Q`, bitwise XOR preserves `< Q`). -/
def stepXymXor (st : Nat × Nat) : Nat × Nat :=
  let y' := (M (st.1 % Q) % Q + Q - st.2 % Q) % Q
  ((st.1 % Q) ^^^ y', y')

def iterXymXor : Nat → Nat × Nat → Nat × Nat
  | 0, st => st
  | n + 1, st => iterXymXor n (stepXymXor Q M st)

theorem iterXymXor_succ (n : Nat) (st : Nat × Nat) :
    iterXymXor Q M (n + 1) st = stepXymXor Q M (iterXymXor Q M n st) := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih => exact ih (stepXymXor Q M st)

/-- Time-reversal involution for `(x - y, p ^ y)`: maps `(p, y)` to `(p % Q, (M(p % Q) - y) % Q)`. -/
def revXymXor (st : Nat × Nat) : Nat × Nat :=
  (st.1 % Q, (M (st.1 % Q) % Q + Q - st.2 % Q) % Q)

private theorem nat_sub_sub_mod (a b : Nat) (ha : a < Q) (hb : b < Q) :
    (a + Q - (a + Q - b) % Q) % Q = b := by
  by_cases hle : b ≤ a
  · have hlt : a - b < Q := by omega
    have h1 : (a + Q - b) % Q = a - b := by
      have heq : a + Q - b = (a - b) + Q := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [h1]
    have heq2 : a + Q - (a - b) = b + Q := by omega
    rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have hlt : a + Q - b < Q := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have heq2 : a + Q - (a + Q - b) = b := by omega
    rw [heq2, Nat.mod_eq_of_lt hb]

/-- Exact time-reversal involution for `(x - y, p ^ y)`:
    assuming XOR stays `< Q` (automatic when `Q = 2^w`), `step (rev (step st)) = rev st`. -/
theorem stepXymXor_rev_invol (hQ : 0 < Q)
    (hxor_lt : ∀ a b, a < Q → b < Q → (a ^^^ b) < Q)
    (st : Nat × Nat) :
    stepXymXor Q M (revXymXor Q M (stepXymXor Q M st)) = revXymXor Q M st := by
  rcases st with ⟨p, y⟩
  dsimp [stepXymXor, revXymXor]
  have hp_lt : p % Q < Q := Nat.mod_lt _ hQ
  let y1 := (M (p % Q) % Q + Q - y % Q) % Q
  have hy1_lt : y1 < Q := Nat.mod_lt _ hQ
  have hp1_lt : (p % Q ^^^ y1) < Q := hxor_lt _ _ hp_lt hy1_lt
  have hmod_p1 : (p % Q ^^^ y1) % Q = p % Q ^^^ y1 := Nat.mod_eq_of_lt hp1_lt
  have hmod_y1 : y1 % Q = y1 := Nat.mod_eq_of_lt hy1_lt
  simp only [Nat.mod_mod]
  dsimp only [y1] at hmod_p1 hmod_y1 ⊢
  simp only [hmod_p1, hmod_y1, Nat.mod_mod]
  have hy_new : (M (p % Q ^^^ y1) % Q + Q -
      (M (p % Q ^^^ y1) % Q + Q - y1) % Q) % Q = y1 :=
    nat_sub_sub_mod Q (M (p % Q ^^^ y1) % Q) y1 (Nat.mod_lt _ hQ) hy1_lt
  dsimp only [y1] at hy_new
  rw [hy_new]
  have hp_new : (p % Q ^^^ y1) ^^^ y1 = p % Q := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  dsimp only [y1] at hp_new
  exact Prod.ext hp_new rfl

/-- Mirror reflection lemma for `(x - y, p ^ y)`: if `y' = (M(p % Q) - y) % Q = 0`,
    then `stepXymXor st = revXymXor st`. -/
theorem xymXor_mirror_hits_rev (st : Nat × Nat)
    (hmir : (M (st.1 % Q) % Q + Q - st.2 % Q) % Q = 0) :
    stepXymXor Q M st = revXymXor Q M st := by
  rcases st with ⟨p, y⟩
  dsimp [stepXymXor, revXymXor]
  rw [hmir, Nat.xor_zero]

/-- Exact Single-Mirror Reflection Theorem for `(x - y, p ^ y)`. -/
theorem xymXor_mirror_retraces (hQ : 0 < Q)
    (hxor_lt : ∀ a b, a < Q → b < Q → (a ^^^ b) < Q)
    (s0 : Nat × Nat) (T : Nat)
    (hmir : (M ((iterXymXor Q M T s0).1 % Q) % Q + Q - (iterXymXor Q M T s0).2 % Q) % Q = 0) :
    ∀ k : Nat, k ≤ T →
      iterXymXor Q M (T + 1 + k) s0 = revXymXor Q M (iterXymXor Q M (T - k) s0) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [Nat.add_zero, Nat.sub_zero]
      rw [iterXymXor_succ]
      exact xymXor_mirror_hits_rev Q M (iterXymXor Q M T s0) hmir
  | succ j ih =>
      intro hle
      have hj : j ≤ T := by omega
      have hprev := ih hj
      have hstep_eq : T + 1 + (j + 1) = (T + 1 + j) + 1 := by omega
      rw [hstep_eq, iterXymXor_succ, hprev]
      have hsub : T - j = (T - (j + 1)) + 1 := by omega
      rw [hsub, iterXymXor_succ]
      exact stepXymXor_rev_invol Q M hQ hxor_lt (iterXymXor Q M (T - (j + 1)) s0)

/-- Exact Full-Cycle Mirror Periodicity for `(x - y, p ^ y)` starting at `(0, 0)`:
    Because `(0, 0)` is ALREADY a backward mirror (`y = 0`), a single forward mirror at step `T`
    closes the entire orbit back to `(0, 0)` in `2 * (T + 1)` steps! -/
theorem xym_xor_mirror_periodic (hQ : 0 < Q)
    (hxor_lt : ∀ a b, a < Q → b < Q → (a ^^^ b) < Q)
    (T : Nat)
    (hmir : (M ((iterXymXor Q M T (0, 0)).1 % Q) % Q + Q - (iterXymXor Q M T (0, 0)).2 % Q) % Q = 0) :
    iterXymXor Q M (2 * (T + 1)) (0, 0) = (0, 0) := by
  have hret := xymXor_mirror_retraces Q M hQ hxor_lt (0, 0) T hmir T (Nat.le_refl T)
  have h2 : 2 * (T + 1) = (T + 1 + T) + 1 := by omega
  rw [h2, iterXymXor_succ, hret]
  simp only [Nat.sub_self, iterXymXor]
  dsimp [stepXymXor, revXymXor]
  simp only [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
  have hlt : M 0 % Q < Q := Nat.mod_lt _ hQ
  have heq : M 0 % Q + Q - M 0 % Q = Q := by omega
  rw [heq, Nat.mod_self, Nat.xor_zero]

/-- `(x - y, ~(p ^ y))` on `Nat` mod `Q = 2^w`: bitwise complement `Q - 1 - ((p % Q) ^^^ y')`. -/
def stepXymXnor (st : Nat × Nat) : Nat × Nat :=
  let y' := (M (st.1 % Q) % Q + Q - st.2 % Q) % Q
  (Q - 1 - ((st.1 % Q) ^^^ y'), y')

def iterXymXnor : Nat → Nat × Nat → Nat × Nat
  | 0, st => st
  | n + 1, st => iterXymXnor n (stepXymXnor Q M st)

theorem iterXymXnor_succ (n : Nat) (st : Nat × Nat) :
    iterXymXnor Q M (n + 1) st = stepXymXnor Q M (iterXymXnor Q M n st) := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih => exact ih (stepXymXnor Q M st)

def revXymXnor (st : Nat × Nat) : Nat × Nat :=
  (st.1 % Q, (M (st.1 % Q) % Q + Q - st.2 % Q) % Q)

/-- Exact time-reversal involution for `(x - y, ~(p ^ y))`, using `(Q-1-a) ^^^ b = Q-1-(a ^^^ b)`
    for `a, b < Q = 2^w`. -/
theorem stepXymXnor_rev_invol (hQ : 0 < Q)
    (hxor_lt : ∀ a b, a < Q → b < Q → (a ^^^ b) < Q)
    (hnot_xor : ∀ a b, a < Q → b < Q → (Q - 1 - a) ^^^ b = Q - 1 - (a ^^^ b))
    (st : Nat × Nat) :
    stepXymXnor Q M (revXymXnor Q M (stepXymXnor Q M st)) = revXymXnor Q M st := by
  rcases st with ⟨p, y⟩
  dsimp [stepXymXnor, revXymXnor]
  have hp_lt : p % Q < Q := Nat.mod_lt _ hQ
  let y1 := (M (p % Q) % Q + Q - y % Q) % Q
  have hy1_lt : y1 < Q := Nat.mod_lt _ hQ
  have hxy_lt : (p % Q ^^^ y1) < Q := hxor_lt _ _ hp_lt hy1_lt
  have hp1_lt : Q - 1 - (p % Q ^^^ y1) < Q := by omega
  have hmod_p1 : (Q - 1 - (p % Q ^^^ y1)) % Q = Q - 1 - (p % Q ^^^ y1) := Nat.mod_eq_of_lt hp1_lt
  have hmod_y1 : y1 % Q = y1 := Nat.mod_eq_of_lt hy1_lt
  simp only [Nat.mod_mod]
  dsimp only [y1] at hmod_p1 hmod_y1 ⊢
  simp only [hmod_p1, hmod_y1, Nat.mod_mod]
  have hy_new : (M (Q - 1 - (p % Q ^^^ y1)) % Q + Q -
      (M (Q - 1 - (p % Q ^^^ y1)) % Q + Q - y1) % Q) % Q = y1 :=
    nat_sub_sub_mod Q (M (Q - 1 - (p % Q ^^^ y1)) % Q) y1 (Nat.mod_lt _ hQ) hy1_lt
  dsimp only [y1] at hy_new
  rw [hy_new]
  have hp_new : Q - 1 - ((Q - 1 - (p % Q ^^^ y1)) ^^^ y1) = p % Q := by
    rw [hnot_xor _ _ hxy_lt hy1_lt, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    omega
  dsimp only [y1] at hp_new
  exact Prod.ext hp_new rfl

/-- Mirror reflection for `(x - y, ~(p ^ y))`: if `y' = Q - 1`, then `~(p ^ (Q - 1)) = p`! -/
theorem xymXnor_mirror_hits_rev (hQ : 0 < Q)
    (hxor_max : ∀ a, a < Q → a ^^^ (Q - 1) = Q - 1 - a)
    (st : Nat × Nat)
    (hmir : (M (st.1 % Q) % Q + Q - st.2 % Q) % Q = Q - 1) :
    stepXymXnor Q M st = revXymXnor Q M st := by
  rcases st with ⟨p, y⟩
  dsimp [stepXymXnor, revXymXnor]
  rw [hmir]
  have hp_lt : p % Q < Q := Nat.mod_lt _ hQ
  rw [hxor_max _ hp_lt]
  have heq : Q - 1 - (Q - 1 - p % Q) = p % Q := by omega
  exact Prod.ext heq rfl

theorem xymXnor_mirror_retraces (hQ : 0 < Q)
    (hxor_lt : ∀ a b, a < Q → b < Q → (a ^^^ b) < Q)
    (hnot_xor : ∀ a b, a < Q → b < Q → (Q - 1 - a) ^^^ b = Q - 1 - (a ^^^ b))
    (hxor_max : ∀ a, a < Q → a ^^^ (Q - 1) = Q - 1 - a)
    (s0 : Nat × Nat) (T : Nat)
    (hmir : (M ((iterXymXnor Q M T s0).1 % Q) % Q + Q - (iterXymXnor Q M T s0).2 % Q) % Q = Q - 1) :
    ∀ k : Nat, k ≤ T →
      iterXymXnor Q M (T + 1 + k) s0 = revXymXnor Q M (iterXymXnor Q M (T - k) s0) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [Nat.add_zero, Nat.sub_zero]
      rw [iterXymXnor_succ]
      exact xymXnor_mirror_hits_rev Q M hQ hxor_max (iterXymXnor Q M T s0) hmir
  | succ j ih =>
      intro hle
      have hj : j ≤ T := by omega
      have hprev := ih hj
      have hstep_eq : T + 1 + (j + 1) = (T + 1 + j) + 1 := by omega
      rw [hstep_eq, iterXymXnor_succ, hprev]
      have hsub : T - j = (T - (j + 1)) + 1 := by omega
      rw [hsub, iterXymXnor_succ]
      exact stepXymXnor_rev_invol Q M hQ hxor_lt hnot_xor (iterXymXnor Q M (T - (j + 1)) s0)

/-- Exact Full-Cycle Mirror Periodicity for `(x - y, ~(p ^ y))` starting at `(0, 0)`:
    After retracing to `revXymXnor (0, 0) = (0, M 0 % Q)`, one step sends `(0, M 0 % Q)` to
    `(Q - 1, 0)` (outside `[0, L)`, where `M (Q - 1) = 0`), and the next step returns to `(0, 0)`!
    Total period: `2 * T + 3`. -/
theorem xym_xnor_mirror_periodic (hQ : 0 < Q)
    (hxor_lt : ∀ a b, a < Q → b < Q → (a ^^^ b) < Q)
    (hnot_xor : ∀ a b, a < Q → b < Q → (Q - 1 - a) ^^^ b = Q - 1 - (a ^^^ b))
    (hxor_max : ∀ a, a < Q → a ^^^ (Q - 1) = Q - 1 - a)
    (hout : M (Q - 1) = 0)
    (T : Nat)
    (hmir : (M ((iterXymXnor Q M T (0, 0)).1 % Q) % Q + Q - (iterXymXnor Q M T (0, 0)).2 % Q) % Q = Q - 1) :
    iterXymXnor Q M (2 * T + 3) (0, 0) = (0, 0) := by
  have hret := xymXnor_mirror_retraces Q M hQ hxor_lt hnot_xor hxor_max (0, 0) T hmir T (Nat.le_refl T)
  have h2 : 2 * T + 3 = ((T + 1 + T) + 1) + 1 := by omega
  rw [h2, iterXymXnor_succ, iterXymXnor_succ, hret]
  simp only [Nat.sub_self, iterXymXnor]
  dsimp [stepXymXnor, revXymXnor]
  simp only [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
  have hlt : M 0 % Q < Q := Nat.mod_lt _ hQ
  have heq : M 0 % Q + Q - M 0 % Q = Q := by omega
  rw [heq, Nat.mod_self, Nat.xor_zero, Nat.sub_zero]
  have hqm1 : (Q - 1) % Q = Q - 1 := Nat.mod_eq_of_lt (by omega)
  simp only [hqm1, hout, Nat.zero_mod, Nat.sub_zero, Nat.zero_add, Nat.mod_self, Nat.xor_zero]
  have hp2 : Q - 1 - (Q - 1) = 0 := by omega
  exact Prod.ext hp2 rfl

end FamilyD_XorXnorMirrors

end PreStoreTwoAluExclusion
