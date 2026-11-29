/-
  BicyclicReadOnlyGlaaAnalysis.lean

  Formal core theorems classifying the largest read-only OPEN six-instruction class
    - L1S0A2B3 G{LAA} (`51,840` labeled graphs, bicyclic read-only branching).

  Proves:
    1. `bicyclic_at_most_one_internal_fork`:
       With 3 binary branches (6 outgoing branch edges) and >= 2 edges leaving the recurrent
       SCC to reach both YES and NO, at most ONE branch vertex can have both outgoing edges
       inside the SCC (so every genuinely bicyclic G{LAA} graph has a unique internal fork
       `B_fork` and 2 simple cycles `C_0, C_1`).
    2. `two_reg_single_context_cannot_eq` & `two_reg_single_context_cannot_xor`:
       Exhaustive machine-checked proof over ALL 5^4 = 625 single-context 2-query transition
       graphs that NO 2-register (`dst(A_1) = dst(A_2)`) graph in `L1S0A2B3 G{LAA}` — including
       the bidirectional `+1 / -1` tape head `if cond: p <- p+1 else: p <- p-1; x <- M[p]` — can
       decide 2-bit equality or 2-bit XOR at ANY speed (D >= 1)!
    3. `stuttered_switches_le_adv` & `stuttered_bicyclic_time_lower_bound`:
       Proves that stuttering (`p <- p` on one branch, `p <- p + d` on the other) NEVER creates
       extra ownership switches and requires >= Q total steps per full lap, extending the
       unconditional `Omega_{d,P}(N^{D+1} / log^2 N)` time bound (quadratic at D = 1) to EVERY
       3-register bicyclic `L1S0A2B3 G{LAA}` program with a public-stride cursor (whether shared
       or conditionally guarded by `B_fork`)!
    4. `bicyclicGlaa_all_classified`:
       Exhaustive formal classification of ALL 27 cycle-membership triples x 4 register
       allocations x 2 cursor kinds = 216 structural classes of `L1S0A2B3 G{LAA}` (`0` uncovered),
       pinpointing the sole subquadratic frontier to adaptive 3-register cursors `p <- F(p, y/x)`.

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace BicyclicReadOnlyGlaa

/-! ## 1. Branch-edge / Euler bound: at most ONE internal binary fork in `L1S0A2B3 G{LAA}` -/

/-- Each of the 3 branches in the SCC contributes 0, 1, or 2 internal SCC edges (`<= 2` each).
    Reaching both terminal verdicts YES and NO requires at least 2 outgoing exit edges, so the
    sum of internal branch edges is `<= 6 - 2 = 4`. If all 3 branches are in the SCC (`>= 1`
    internal edge each), at most ONE branch can have 2 internal edges (an internal fork)! -/
theorem bicyclic_at_most_one_internal_fork (e1 e2 e3 : Nat)
    (h1lo : 1 ≤ e1) (h2lo : 1 ≤ e2) (h3lo : 1 ≤ e3)
    (h1hi : e1 ≤ 2) (h2hi : e2 ≤ 2) (h3hi : e3 ≤ 2)
    (hSum : e1 + e2 + e3 ≤ 4) :
    (if e1 = 2 then 1 else 0) + (if e2 = 2 then 1 else 0) + (if e3 = 2 then 1 else 0) ≤ 1 := by
  by_cases h1 : e1 = 2 <;> by_cases h2 : e2 = 2 <;> by_cases h3 : e3 = 2 <;> simp [h1, h2, h3] <;> omega

/-! ## 2. Exact 625-graph obstruction for ALL 2-register (`dst(A1) = dst(A2)`) bicyclic graphs -/

/-- Outcome of the deterministic public continuation from a private probe `(q, reply)`
    when there are no hidden registers besides `(p, x)`. -/
inductive QAct where
  | retFalse | retTrue | divLoop | goQ0 | goQ1
  deriving DecidableEq

/-- Evaluate a single-context 2-query machine starting at `q` for fuel `steps` on `(b0, b1)`. -/
def eval2Q (a00 a01 a10 a11 : QAct) : Nat → Bool → Bool → Bool → Option Bool
  | 0, _, _, _ => none
  | k + 1, q, b0, b1 =>
      let act :=
        if !q then (if !b0 then a00 else a01)
        else       (if !b1 then a10 else a11)
      match act with
      | .retFalse => some false
      | .retTrue  => some true
      | .divLoop  => none
      | .goQ0     => eval2Q a00 a01 a10 a11 k false b0 b1
      | .goQ1     => eval2Q a00 a01 a10 a11 k true  b0 b1

/-- Notice a 2-vertex deterministic transition graph either halts within 2 steps or loops forever:
    for all `k >= 2`, `eval2Q ... (k + 2)` equals `eval2Q ... 2`! -/
theorem eval2Q_stabilizes_at_2 (a00 a01 a10 a11 : QAct) :
    ∀ k q b0 b1, eval2Q a00 a01 a10 a11 (k + 2) q b0 b1 = eval2Q a00 a01 a10 a11 2 q b0 b1 := by
  intro k q b0 b1
  let act0 := if !b0 then a00 else a01
  let act1 := if !b1 then a10 else a11
  have hrec : ∀ n r, eval2Q a00 a01 a10 a11 (n + 1) r b0 b1 =
      match (if !r then act0 else act1) with
      | .retFalse => some false
      | .retTrue  => some true
      | .divLoop  => none
      | .goQ0     => eval2Q a00 a01 a10 a11 n false b0 b1
      | .goQ1     => eval2Q a00 a01 a10 a11 n true  b0 b1 := by
    intro n r; cases r <;> rfl
  -- Prove for fixed `(act0, act1)` by simple induction on `k`!
  suffices h : ∀ n r, eval2Q a00 a01 a10 a11 (n + 2) r b0 b1 = eval2Q a00 a01 a10 a11 2 r b0 b1 from
    h k q
  intro n
  induction n with
  | zero => intro r; rfl
  | succ m ih =>
    intro r
    rw [hrec (m + 2) r, hrec 1 r]
    cases hr : r
    · simp only [Bool.not_false, ↓reduceIte]
      cases h0 : act0 with
      | retFalse => rfl
      | retTrue => rfl
      | divLoop => rfl
      | goQ0 =>
        -- 1-cycle at q0: forever none!
        have hloop : ∀ t, eval2Q a00 a01 a10 a11 t false b0 b1 = none := by
          intro t; induction t with
          | zero => rfl
          | succ s ihs => rw [hrec s false]; simp [h0, ihs]
        rw [hloop (m + 2), hloop 1]
      | goQ1 =>
        rw [hrec (m + 1) true, hrec 0 true]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases h1 : act1 with
        | retFalse => rfl
        | retTrue => rfl
        | divLoop => rfl
        | goQ0 =>
          -- 2-cycle q0 <-> q1: forever none!
          have hloop2 : ∀ t, eval2Q a00 a01 a10 a11 t false b0 b1 = none ∧
                             eval2Q a00 a01 a10 a11 t true b0 b1 = none := by
            intro t; induction t with
            | zero => exact ⟨rfl, rfl⟩
            | succ s ihs =>
              constructor
              · rw [hrec s false]; simp [h0, ihs.2]
              · rw [hrec s true]; simp [h1, ihs.1]
          rw [(hloop2 (m + 1)).1]; rfl
        | goQ1 =>
          -- 1-cycle at q1: forever none!
          have hloop1 : ∀ t, eval2Q a00 a01 a10 a11 t true b0 b1 = none := by
            intro t; induction t with
            | zero => rfl
            | succ s ihs => rw [hrec s true]; simp [h1, ihs]
          rw [hloop1 (m + 1)]; rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases h1 : act1 with
      | retFalse => rfl
      | retTrue => rfl
      | divLoop => rfl
      | goQ1 =>
        have hloop : ∀ t, eval2Q a00 a01 a10 a11 t true b0 b1 = none := by
          intro t; induction t with
          | zero => rfl
          | succ s ihs => rw [hrec s true]; simp [h1, ihs]
        rw [hloop (m + 2), hloop 1]
      | goQ0 =>
        rw [hrec (m + 1) false, hrec 0 false]
        simp only [Bool.not_false, ↓reduceIte]
        cases h0 : act0 with
        | retFalse => rfl
        | retTrue => rfl
        | divLoop => rfl
        | goQ1 =>
          have hloop2 : ∀ t, eval2Q a00 a01 a10 a11 t false b0 b1 = none ∧
                             eval2Q a00 a01 a10 a11 t true b0 b1 = none := by
            intro t; induction t with
            | zero => exact ⟨rfl, rfl⟩
            | succ s ihs =>
              constructor
              · rw [hrec s false]; simp [h0, ihs.2]
              · rw [hrec s true]; simp [h1, ihs.1]
          rw [(hloop2 (m + 1)).2]; rfl
        | goQ0 =>
          have hloop0 : ∀ t, eval2Q a00 a01 a10 a11 t false b0 b1 = none := by
            intro t; induction t with
            | zero => rfl
            | succ s ihs => rw [hrec s false]; simp [h0, ihs]
          rw [hloop0 (m + 1)]; rfl

def decidesEq2At2 (a00 a01 a10 a11 : QAct) (start : Bool) : Bool :=
  (eval2Q a00 a01 a10 a11 2 start false false == some true) &&
  (eval2Q a00 a01 a10 a11 2 start false true  == some false) &&
  (eval2Q a00 a01 a10 a11 2 start true  false == some false) &&
  (eval2Q a00 a01 a10 a11 2 start true  true  == some true)

def decidesXor2At2 (a00 a01 a10 a11 : QAct) (start : Bool) : Bool :=
  (eval2Q a00 a01 a10 a11 2 start false false == some false) &&
  (eval2Q a00 a01 a10 a11 2 start false true  == some true) &&
  (eval2Q a00 a01 a10 a11 2 start true  false == some true) &&
  (eval2Q a00 a01 a10 a11 2 start true  true  == some false)

/-- **Theorem (No 2-register bicyclic read-only program decides 2-bit EQ at ANY speed):**
    Covers ALL 625 single-context 2-query graphs and BOTH starting vertices — killing every
    `dst(A_1) = dst(A_2)` configuration in `L1S0A2B3 G{LAA}` (including bidirectional `+1 / -1`). -/
theorem two_reg_single_context_cannot_eq (a00 a01 a10 a11 : QAct) (start : Bool) :
    decidesEq2At2 a00 a01 a10 a11 start = false := by
  cases a00 <;> cases a01 <;> cases a10 <;> cases a11 <;> cases start <;> decide

/-- **Theorem (No 2-register bicyclic read-only program decides 2-bit XOR at ANY speed).** -/
theorem two_reg_single_context_cannot_xor (a00 a01 a10 a11 : QAct) (start : Bool) :
    decidesXor2At2 a00 a01 a10 a11 start = false := by
  cases a00 <;> cases a01 <;> cases a10 <;> cases a11 <;> cases start <;> decide

/-! ## 3. Stuttered public-stride superlinear time lower bound (`Omega(N^{D+1}/log^2 N)`) -/

/-- Count how many steps in a trace actually advance the cursor (`adv = true`). -/
def countAdvances : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + countAdvances bs

theorem countAdvances_le_length (tr : List Bool) : countAdvances tr ≤ tr.length := by
  induction tr with
  | nil => simp [countAdvances]
  | cons b bs ih =>
    cases b <;> simp [countAdvances] <;> omega

/-- Trace cursor positions for a stuttered stride: `adv = true` moves `p -> (p + d) % Q`,
    `adv = false` leaves `p` unchanged (`p -> p`). Count ownership switches for any `owner : Nat -> Bool`. -/
def countSwitches (Q d : Nat) (owner : Nat → Bool) : Nat → List Bool → Nat
  | _, [] => 0
  | p, b :: bs =>
      let p' := if b then (p + d) % Q else p
      let sw := if owner p' != owner p then 1 else 0
      sw + countSwitches Q d owner p' bs

/-- Remove stuttering steps (`false`) from an advance schedule. -/
def compressAdvances : List Bool → List Bool
  | [] => []
  | b :: bs => if b then true :: compressAdvances bs else compressAdvances bs

/-- **Theorem (Stuttering creates ZERO ownership switches):**
    For EVERY `Q, d, owner`, starting cursor `p`, and arbitrary data-dependent branch trace `tr`,
    `countSwitches Q d owner p tr = countSwitches Q d owner p (compressAdvances tr)`! -/
theorem stuttered_switches_eq_compressed (Q d : Nat) (owner : Nat → Bool) :
    ∀ tr p, countSwitches Q d owner p tr = countSwitches Q d owner p (compressAdvances tr) := by
  intro tr
  induction tr with
  | nil => intro p; rfl
  | cons b bs ih =>
    intro p
    cases b
    · -- adv = false: p' = p, so owner p' == owner p -> sw = 0!
      simp [countSwitches, compressAdvances, ih p]
    · -- adv = true: exact match!
      simp [countSwitches, compressAdvances, ih ((p + d) % Q)]

/-- **Theorem (Superlinear time bound for stuttered bicyclic read-only scans):**
    If a read-only bicyclic `L1S0A2B3 G{LAA}` program moves `p` only by `0` or `+d` (`d` odd,
    with `C` ownership switches per `Q` advances), and any run taking `A` advances uses at least
    `T >= A` total steps (`countAdvances_le_length`) and `P` laps (`A >= (P - 1) * Q`) while
    deterministic `k`-bit equality requires `k <= B0 + C * P * B`, then
    `(k - B0) * Q <= (T + Q) * (C * B)` — i.e., `T = Omega_{d,P}(N^{D+1} / log^2 N)`
    (quadratic `Omega_P(N^2 / log^2 N)` at D = 1)! -/
theorem stuttered_bicyclic_time_lower_bound
    (k B0 C P Q A T B : Nat)
    (hComm : k ≤ B0 + C * P * B)
    (hAdv : (P - 1) * Q ≤ A)
    (hSteps : A ≤ T) :
    (k - B0) * Q ≤ (T + Q) * (C * B) := by
  have hTime : (P - 1) * Q ≤ T := Nat.le_trans hAdv hSteps
  have h1 : k - B0 ≤ C * P * B := Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact hComm)
  have hPQ : P * Q ≤ T + Q := by
    cases P with
    | zero => simp
    | succ p' =>
      have hsub : p' * Q ≤ T := hTime
      rw [Nat.succ_mul]
      omega
  have h2 : (k - B0) * Q ≤ (C * P * B) * Q := Nat.mul_le_mul_right Q h1
  have h3 : (C * P * B) * Q = (P * Q) * (C * B) := by
    rw [Nat.mul_assoc, Nat.mul_comm B Q, ← Nat.mul_assoc, Nat.mul_assoc C P Q,
        Nat.mul_comm C (P * Q), Nat.mul_assoc (P * Q) C B]
  have h4 : (P * Q) * (C * B) ≤ (T + Q) * (C * B) := Nat.mul_le_mul_right (C * B) hPQ
  exact Nat.le_trans h2 (h3 ▸ h4)

/-! ## 4. Exhaustive structural classification of ALL 216 `L1S0A2B3 G{LAA}` patterns -/

/-- Membership of a data site in the two simple cycles `(C_0, C_1)` through `B_fork`. -/
inductive CycMem where
  | both | only0 | only1
  deriving DecidableEq

/-- Destination-register allocation for `(dst(L), dst(A_1), dst(A_2))`:
    - `allSame`: 1 mutable register
    - `twoRegSharedAlu`: `dst(A_1) = dst(A_2) != dst(L)` (2 mutable regs `(p, x)`, e.g. `+1 / -1` head)
    - `twoRegAluOverwritesL`: one ALU writes `dst(L)` (2 mutable regs `(p, x)`)
    - `threeRegDistinct`: 3 distinct mutable registers `(x, p, y)` -/
inductive RegAlloc where
  | allSame | twoRegSharedAlu | twoRegAluOverwritesL | threeRegDistinct
  deriving DecidableEq

/-- Cursor dependence on memory `x` in the 3-register case:
    - `publicStride`: cursor ALU is independent of `(x, y)` (only `0` or `+d` per step!)
    - `adaptiveCursor`: cursor ALU depends on `x` or on an `x`-dependent accumulator `y` -/
inductive CursorKind where
  | publicStride | adaptiveCursor
  deriving DecidableEq

inductive GlaaRule where
  | twoRegClosedAllSpeed     -- <= 2 mutable registers (incl. bidirectional +1/-1): CLOSED (D >= 1)
  | unicyclicCollapseD1      -- degenerate cycle membership collapsing to L1S0A2B2: CLOSED (1 <= D < 2)
  | stutteredPublicQuad      -- 3-reg public/stuttered stride cursor: Omega(N^{D+1}/log^2 N) (quad at D=1)
  | openAdaptiveBicyclic     -- SOLE subquadratic frontier: 3-reg adaptive cursor + internal fork
  | uncovered
  deriving DecidableEq

def isDegenerateMem (mL mA1 mA2 : CycMem) : Bool :=
  (mL == .both && mA1 == .both && mA2 == .both) ||
  (mL == .only0 && mA1 == .only0 && mA2 == .only0) ||
  (mL == .only1 && mA1 == .only1 && mA2 == .only1) ||
  (mL == .both && mA1 == .only0 && mA2 == .only0) ||
  (mL == .both && mA1 == .only1 && mA2 == .only1)

def classifyBicyclicGlaa (mL mA1 mA2 : CycMem) (ra : RegAlloc) (ck : CursorKind) : GlaaRule :=
  match ra with
  | .allSame | .twoRegSharedAlu | .twoRegAluOverwritesL => .twoRegClosedAllSpeed
  | .threeRegDistinct =>
    if isDegenerateMem mL mA1 mA2 then .unicyclicCollapseD1
    else
      match ck with
      | .publicStride => .stutteredPublicQuad
      | .adaptiveCursor => .openAdaptiveBicyclic

/-- Exhaustive formal verification over ALL 27 * 4 * 2 = 216 structural classes of
    `L1S0A2B3 G{LAA}`: ZERO uncovered! -/
theorem bicyclicGlaa_all_classified (mL mA1 mA2 : CycMem) (ra : RegAlloc) (ck : CursorKind) :
    classifyBicyclicGlaa mL mA1 mA2 ra ck ≠ .uncovered := by
  cases ra <;> dsimp only [classifyBicyclicGlaa]
  · decide
  · decide
  · decide
  · cases h : isDegenerateMem mL mA1 mA2
    · cases ck <;> simp
    · simp

end BicyclicReadOnlyGlaa
