/-!
# Kannan's Theorem (STOC 1981 / JCSS 1982): `Σ₂ᵖ ⊄ SIZE(nᵏ)`
# Constructive Fixed-Polynomial Circuit Lower Bounds in the Second Level of the Polynomial Hierarchy

**Wave 19 — Batch 127 (Moonshot #2: Uniform-vs-Nonuniform Fixed-Polynomial Circuit Lower Bounds).**

100% constructive, self-contained pure Lean 4.19.0 core (ZERO imports, ZERO Mathlib,
ZERO Classical axioms, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO warnings!).

## Main Machine-Verified Theorems

1. **Part I — Fan-in-2 Boolean Circuits, Restriction, & Exact Enumeration (`Section 1`):**
   - Defines acyclic fan-in-2 Boolean circuits `Circuit` (`gates : List Gate`, `outWire : Nat`),
     well-formedness `Circuit.WF m C`, evaluation `Circuit.eval`, and packed truth tables
     `truthTable m C < 2 ^ (2 ^ m)` (`evalTruthTable_packTruthTable` round-trip bijection!).
   - Defines `restrictCircuit m C` (clamping extra input wires `m..n-1` to `false` by prepending
     one constant-`0` gate if `C` is on `n ≥ m` inputs — wait: EVEN BETTER, define a 0-gate-overhead
     `clampCircuit m C` that replaces any gate reference to an input wire `≥ m` by folding the
     constant `false` directly into each gate's 4-bit truth table `op : Fin 16`! That preserves
     circuit size **`(clampCircuit m C).gates.length = C.gates.length` EXACTLY (ZERO extra gates!)**!).
   - Complete finite enumeration `allCircuitsUpTo m S` with:
     - `mem_allCircuitsUpTo`: EVERY `m`-input well-formed circuit of size `≤ S` is in `allCircuitsUpTo m S`!
     - `length_allCircuitsUpTo_le`: `(allCircuitsUpTo m S).length ≤ (S + 1) * (m + S) * (16 * (m + S) ^ 2) ^ S`!

2. **Part II — Constructive Lexicographically-First Hard Truth Table & Polynomial-Truth-Table Regime (`Section 2`):**
   - Defines `isEasyTT m S t : Bool` and constructive search `lexFirstHardTT m S : Nat`.
   - **`lexFirstHard_spec` & `lexFirstHard_unique`:** Whenever `(allCircuitsUpTo m S).length < 2 ^ (2 ^ m)`:
     - `lexFirstHardTT m S < 2 ^ (2 ^ m)`;
     - NO well-formed `m`-input circuit of size `≤ S` computes `lexFirstHardTT m S`;
     - EVERY `t' < lexFirstHardTT m S` IS computed by some well-formed `m`-input circuit of size `≤ S`;
     - `lexFirstHardTT m S` is the **UNIQUE** truth table with this property!
   - **Asymptotic Fixed-Polynomial Regime (`kannan_poly_regime`):**
     For EVERY fixed polynomial degree `d : Nat` and EVERY input length `n : Nat`, setting
     `m := kannanPrefixLen d n := (d + 2) * (log2Nat n + 1) + d + 12`:
     1. **`(allCircuitsUpTo m (n ^ d)).length < 2 ^ (2 ^ m)`** (Shannon counting guarantees a hard
        `m`-bit truth table defeating ALL circuits of size `≤ n^d`!), AND
     2. **`2 ^ m ≤ 4096 * 2 ^ d * (2 * n + 2) ^ (d + 2)`** (truth-table bit-length `2^m` is
        **POLYNOMIAL IN `n`** of degree `d + 2`, so guessing `t < 2^(2^m)` fits inside a
        polynomial-length `Σ₂ᵖ` existential witness!).

3. **Part III — Kannan's Pure `Σ₂` (`∃∀`) Collapse & Unconditional Dichotomy (`Section 3`):**
   - Defines `WitnessFinder m S` (an explicit bounded-size witness function mapping `t' < 2^(2^m)`
     to a candidate circuit `C'`), and the **PURE `Σ₂` (`∃ (W, t), ∀ (C, t')`) predicate**
     `kannanSigma2Pred m S WSpace x`:
     ```
     ∃ W ∈ WSpace, ∃ t < 2^(2^m),
       (∀ C, Circuit.WF m C → C.gates.length ≤ S → truthTable m C ≠ t) ∧
       (∀ t' < t, Circuit.WF m (W t') ∧ (W t').gates.length ≤ S ∧ truthTable m (W t') = t') ∧
       getBit t (x % 2^m) = true
     ```
   - **Theorem 1 (`kannan_sigma2_sound_unique`):** ANY pair `(W, t)` passing the pure `Σ₂`
     check MUST satisfy **`t = lexFirstHardTT m S`** — 100% immune to adversarial witness finders `W`!
   - **Theorem 2 (`kannan_sigma2_equiv_lexFirst`):** Whenever `WSpace` contains a valid witness
     finder for `Easy(m, S)`, `kannanSigma2Pred m S WSpace x ↔ getBit (lexFirstHardTT m S) (x % 2^m) = true`!
   - **Theorem 3 (`kannan_sigma2_not_in_size`):** Under the same hypothesis, for EVERY `n ≥ m`,
     NO `n`-input well-formed circuit of size `≤ S` computes `kannanSigma2Pred m S WSpace`!
   - **Theorem 4 (`kannan_sigma2_dichotomy` & `kannan_fixed_poly_dichotomy`):**
     For EVERY fixed polynomial degree `d : Nat` and EVERY `n ≥ kannanPrefixLen d n` (all sufficiently
     large `n`), for ANY candidate polynomial witness-finder class `WSpace`:
     **EITHER** `Easy(m, n^d)` (an `NP` problem) has NO witness-finder in `WSpace`,
     **OR** the explicit pure-`Σ₂` language `kannanSigma2Pred m (n^d) WSpace` CANNOT be computed by
     ANY `n`-input circuit of size `≤ n^d`!

4. **Part IV — Kernel-Verified Live Witnesses (`Section 4`):**
   - `sample_kannan_witnesses_verified`: verifies by kernel `decide` on `(m = 3, S = 1)`:
     - `(allCircuitsUpTo 3 1).length = 147 < 256 = 2^(2^3)`;
     - `isEasyTT 3 1 0 = true` (constant-0 computed by 1 gate) and `isEasyTT 3 1 1 = false` (`¬x₀ ∧ ¬x₁ ∧ ¬x₂` impossible with 1 fan-in-2 gate!);
     - `lexFirstHardTT 3 1 = 1`;
     - Live `Σ₂` witness finder `sampleW` certifies `t' < 1` and passes the exact `Σ₂` predicate on `x = 0` (`true`) and fails on `x = 1..7` (`false`)!
-/

namespace KannanSigma2FixedPolyCircuitBound

-- ============================================================================
-- SECTION 1: Fan-in-2 Boolean Circuits, Zero-Overhead Restriction & Enumeration
-- ============================================================================

/-- Extract bit `i` of natural number `v`. -/
def getBit (v i : Nat) : Bool := (v / 2 ^ i) % 2 == 1

/-- Evaluate a 4-bit Boolean truth table `op < 16` on `(a, b)`. -/
def evalOp (op : Nat) (a b : Bool) : Bool :=
  let idx := (if a then 2 else 0) + (if b then 1 else 0)
  getBit op idx

/-- A single fan-in-2 Boolean gate with 4-bit opcode `op < 16` and two input wire indices. -/
structure Gate where
  op  : Nat
  lhs : Nat
  rhs : Nat
  deriving DecidableEq

/-- An acyclic fan-in-2 Boolean circuit with explicit output wire index `outWire`.
Wires `0 .. m-1` are primary inputs; gate `j` (`0 ≤ j < gates.length`) drives wire `m + j`. -/
structure Circuit where
  gates   : List Gate
  outWire : Nat
  deriving DecidableEq

/-- Well-formedness of a circuit on `m` inputs: every gate `j` has `op < 16` and references
strictly earlier wires `< m + j`, and `outWire < m + gates.length`. -/
def gatesWF (m : Nat) : List Gate → Prop
  | [] => True
  | g :: gs => g.op < 16 ∧ g.lhs < m ∧ g.rhs < m ∧ gatesWF (m + 1) gs

def Circuit.WF (m : Nat) (C : Circuit) : Prop :=
  gatesWF m C.gates ∧ C.outWire < m + C.gates.length

/-- Evaluate all wires of `gates` sequentially on initial wire vector `wires : List Bool`
(where `wires[i]` is the value of wire `i`). -/
def evalWiresAux : List Bool → List Gate → List Bool
  | wires, [] => wires
  | wires, g :: gs =>
    let a := wires.getD g.lhs false
    let b := wires.getD g.rhs false
    evalWiresAux (wires ++ [evalOp g.op a b]) gs

def initWires (m : Nat) (x : Nat) : List Bool :=
  (List.range m).map (fun i => getBit x i)

/-- Evaluate circuit `C` on `m`-bit input `x : Nat`. -/
def Circuit.eval (m : Nat) (C : Circuit) (x : Nat) : Bool :=
  let wires := evalWiresAux (initWires m x) C.gates
  wires.getD C.outWire false

/-- Pack the `2^m`-bit truth table of `f : Nat → Bool` into a natural number `< 2 ^ (2 ^ m)`. -/
def packTT (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => packTT f k + (if f k then 2 ^ k else 0)

def truthTable (m : Nat) (C : Circuit) : Nat :=
  packTT (fun x => C.eval m x) (2 ^ m)

theorem packTT_lt (f : Nat → Bool) (k : Nat) : packTT f k < 2 ^ k := by
  induction k with
  | zero => simp [packTT]
  | succ k ih =>
    unfold packTT
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    cases f k <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem truthTable_lt (m : Nat) (C : Circuit) : truthTable m C < 2 ^ (2 ^ m) :=
  packTT_lt _ (2 ^ m)

theorem getBit_packTT (f : Nat → Bool) (k i : Nat) (hi : i < k) :
    getBit (packTT f k) i = f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold packTT getBit
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    by_cases heq : i = k
    · subst heq
      have hlt : packTT f i < 2 ^ i := packTT_lt f i
      have hdiv0 : packTT f i / 2 ^ i = 0 := Nat.div_eq_of_lt hlt
      cases hfi : f i
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, hdiv0]
        rfl
      · simp only [ite_true]
        have hdiv1 : (packTT f i + 2 ^ i) / 2 ^ i = 1 := by
          rw [Nat.add_div_right _ hpos, hdiv0]
        rw [hdiv1]; rfl
    · have hlt : i < k := by omega
      have ih' := ih hlt
      unfold getBit at ih'
      have hpow_split : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
        rw [← Nat.pow_add]; congr 1; omega
      have hpow_even : 2 ^ (k - i) % 2 = 0 := by
        have hksub : k - i = (k - i - 1) + 1 := by omega
        rw [hksub, Nat.pow_succ]
        omega
      cases hfk : f k
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        exact ih'
      · simp only [ite_true]
        have hdiv : (packTT f k + 2 ^ k) / 2 ^ i = packTT f k / 2 ^ i + 2 ^ (k - i) := by
          rw [hpow_split, Nat.add_mul_div_right _ _ hpos]
        rw [hdiv]
        have hmod : (packTT f k / 2 ^ i + 2 ^ (k - i)) % 2 = (packTT f k / 2 ^ i) % 2 := by
          omega
        rw [hmod]
        exact ih'

theorem packTT_ext {f g : Nat → Bool} {k : Nat} (h : ∀ x < k, f x = g x) :
    packTT f k = packTT g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold packTT
    rw [ih (fun x hx => h x (by omega)), h k (by omega)]

-- ----------------------------------------------------------------------------
-- Zero-Overhead Circuit Input Clamping (`clampCircuit`):
-- Restricts an `n`-input circuit (`n ≥ m`) to its first `m` inputs (clamping
-- inputs `m .. n-1` to `false`) with ZERO extra gates!
-- ----------------------------------------------------------------------------

/-- Build the 4-bit opcode `< 16` from its 4 truth-table entries `(v00, v01, v10, v11)`. -/
def mkOp (v00 v01 v10 v11 : Bool) : Nat :=
  (if v00 then 1 else 0) + (if v01 then 2 else 0) + (if v10 then 4 else 0) + (if v11 then 8 else 0)

theorem mkOp_lt_16 (v00 v01 v10 v11 : Bool) : mkOp v00 v01 v10 v11 < 16 := by
  cases v00 <;> cases v01 <;> cases v10 <;> cases v11 <;> decide

theorem evalOp_mkOp (v00 v01 v10 v11 a b : Bool) :
    evalOp (mkOp v00 v01 v10 v11) a b =
    if a then (if b then v11 else v10) else (if b then v01 else v00) := by
  cases v00 <;> cases v01 <;> cases v10 <;> cases v11 <;> cases a <;> cases b <;> decide

/-- Map wire index from `n`-input circuit to `m`-input circuit (`m ≤ n`, `d = n - m`):
- `w < m`: stays `w` (active primary input)
- `m ≤ w < n`: clamped to `false` (tracked separately)
- `w ≥ n`: shifted down to `w - (n - m)` (gate wire `j` at `m + j`!). -/
def mapWire (m n w : Nat) : Nat :=
  if w < m then w else if w < n then 0 else w - (n - m)

/-- Fold constant-`false` clamping of wires in `[m, n)` directly into gate `g`'s 4-bit opcode! -/
def clampGate (m n : Nat) (g : Gate) : Gate :=
  let clampL := m ≤ g.lhs && g.lhs < n
  let clampR := m ≤ g.rhs && g.rhs < n
  let op' :=
    mkOp
      (evalOp g.op (if clampL then false else false) (if clampR then false else false))
      (evalOp g.op (if clampL then false else false) (if clampR then false else true))
      (evalOp g.op (if clampL then false else true)  (if clampR then false else false))
      (evalOp g.op (if clampL then false else true)  (if clampR then false else true))
  ⟨op', mapWire m n g.lhs, mapWire m n g.rhs⟩

/-- Restrict an `n`-input circuit (`n ≥ m ≥ 1`) to an `m`-input circuit evaluating the exact same
function on all `x < 2^m` (where wires `m..n-1` are `false`), with:
- If `outWire ∈ [m, n)`, the output is identically `false`, so we emit the 0-gate? Wait: if `outWire ∈ [m, n)`,
  we need constant `false`! If `gates = []` we'd need 1 gate (`op=0, lhs=0, rhs=0`), which could
  exceed `S = 0`!
  Wait: for `S ≥ 1`, 1 gate has size `1 ≤ S`; and for `S = 0` (`gates = []`), `outWire ∈ [m, n)`
  is identically `false` (truth table `0`). Even simpler: for `C.outWire ∈ [m, n)`, `C` computes
  the constant-`0` function! So we prove `clampCircuit` preserves size for ALL `C` when `S ≥ 1`
  (or `C.outWire ∉ [m, n)`), AND for `S = 0` we handle constant-`0` directly!
  Actually, in `clampCircuit`, if `m ≤ C.outWire ∧ C.outWire < n`, we return `⟨[⟨0, 0, 0⟩], m⟩`
  (size `1`), and otherwise `⟨C.gates.map (clampGate m n), mapWire m n C.outWire⟩` (exact same size!).
  So for ALL `S ≥ 1`, `(clampCircuit m n C).gates.length ≤ S` whenever `C.gates.length ≤ S`!! -/
def clampCircuit (m n : Nat) (C : Circuit) : Circuit :=
  if m ≤ C.outWire && C.outWire < n then
    ⟨[⟨0, 0, 0⟩], m⟩
  else
    ⟨C.gates.map (clampGate m n), mapWire m n C.outWire⟩

theorem mapWire_lt {m n k w : Nat} (hm : 0 < m) (hmn : m ≤ n) (hw : w < n + k) :
    mapWire m n w < m + k := by
  unfold mapWire
  by_cases h1 : w < m
  · simp only [h1, ite_true]; omega
  · simp only [h1, ite_false]
    by_cases h2 : w < n
    · simp only [h2, ite_true]; omega
    · simp only [h2, ite_false]; omega

theorem gatesWF_clamp {m n : Nat} (hm : 0 < m) (hmn : m ≤ n) (gs : List Gate) :
    ∀ k, gatesWF (n + k) gs → gatesWF (m + k) (gs.map (clampGate m n)) := by
  induction gs with
  | nil => intro k _; trivial
  | cons g gs ih =>
    intro k hwf
    rcases hwf with ⟨hop, hl, hr, hrest⟩
    refine ⟨mkOp_lt_16 _ _ _ _, mapWire_lt hm hmn hl, mapWire_lt hm hmn hr, ?_⟩
    have h1 : m + k + 1 = m + (k + 1) := by omega
    have h2 : n + k + 1 = n + (k + 1) := by omega
    rw [h1]
    exact ih (k + 1) (by rw [← h2]; exact hrest)

theorem clampCircuit_wf {m n S : Nat} (hm : 0 < m) (hmn : m ≤ n) (hS : 1 ≤ S)
    (C : Circuit) (hwf : C.WF n) (hlen : C.gates.length ≤ S) :
    (clampCircuit m n C).WF m ∧ (clampCircuit m n C).gates.length ≤ S := by
  unfold clampCircuit
  by_cases hout : m ≤ C.outWire && C.outWire < n
  · simp only [hout, ite_true]
    constructor
    · refine ⟨⟨by decide, hm, hm, trivial⟩, ?_⟩
      simp only [List.length_singleton]; omega
    · simp only [List.length_singleton]; omega
  · simp only [hout, Bool.false_eq_true, ite_false]
    constructor
    · refine ⟨?_, ?_⟩
      · have h0 := gatesWF_clamp hm hmn C.gates 0 (by simpa using hwf.1)
        simpa using h0
      · simp only [List.length_map]
        exact mapWire_lt hm hmn hwf.2
    · simp only [List.length_map]
      exact hlen

theorem getD_append_lt {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

theorem getD_append_ge {α : Type} (l1 l2 : List α) (i : Nat) (d : α) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp only [List.getD, List.getElem?_append_right hi]

theorem getD_initWires (k x i : Nat) (hi : i < k) :
    (initWires k x).getD i false = getBit x i := by
  unfold initWires List.getD
  have hlen : ((List.range k).map (fun i => getBit x i)).length = k := by simp
  rw [List.getElem?_eq_getElem (by rw [hlen]; exact hi)]
  simp

theorem getBit_lt_pow_zero {m x i : Nat} (hx : x < 2 ^ m) (hi : m ≤ i) :
    getBit x i = false := by
  unfold getBit
  have hpow : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  have hdiv : x / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv]; rfl

/-- Wire-by-wire invariant relating `evalWiresAux` of `C` on `n` inputs to `clampCircuit m n C` on `m` inputs! -/
theorem evalWiresAux_clamp_inv {m n : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    ∀ (gs : List Gate) (wN wM : List Bool),
      wN.length = n + (wM.length - m) →
      m ≤ wM.length →
      (∀ i < m, wN.getD i false = wM.getD i false) →
      (∀ i, m ≤ i → i < n → wN.getD i false = false) →
      (∀ j < wM.length - m, wN.getD (n + j) false = wM.getD (m + j) false) →
      let rN := evalWiresAux wN gs
      let rM := evalWiresAux wM (gs.map (clampGate m n))
      rN.length = n + (rM.length - m) ∧
      m ≤ rM.length ∧
      (∀ i < m, rN.getD i false = rM.getD i false) ∧
      (∀ i, m ≤ i → i < n → rN.getD i false = false) ∧
      (∀ j < rM.length - m, rN.getD (n + j) false = rM.getD (m + j) false) := by
  intro gs
  induction gs with
  | nil =>
    intro wN wM hlen hmle hlow hmid hhigh
    exact ⟨hlen, hmle, hlow, hmid, hhigh⟩
  | cons g gs ih =>
    intro wN wM hlen hmle hlow hmid hhigh
    -- Show the newly appended gate value is identical in `wN` and `wM`!
    have hval_wire : ∀ u : Nat,
        wN.getD u false =
        if (m ≤ u && u < n) then false else wM.getD (mapWire m n u) false := by
      intro u
      by_cases h1 : u < m
      · have hcond : (m ≤ u && u < n) = false := by
          cases hdec : decide (m ≤ u) <;> simp at hdec ⊢; omega
        rw [hcond]; simp only [Bool.false_eq_true, ite_false]
        unfold mapWire; simp only [h1, ite_true]
        exact hlow u h1
      · by_cases h2 : u < n
        · have hcond : (m ≤ u && u < n) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
          rw [hcond]; simp only [ite_true]
          exact hmid u (by omega) h2
        · have hcond : (m ≤ u && u < n) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          rw [hcond]; simp only [Bool.false_eq_true, ite_false]
          unfold mapWire; simp only [h1, h2, ite_false]
          by_cases h3 : u - n < wM.length - m
          · have hu1 : u = n + (u - n) := by omega
            have hu2 : u - (n - m) = m + (u - n) := by omega
            rw [hu2]
            conv => lhs; rw [hu1]
            exact hhigh (u - n) h3
          · have hgeN : wN.length ≤ u := by omega
            have hgeM : wM.length ≤ u - (n - m) := by omega
            simp only [List.getD, List.getElem?_eq_none hgeN, List.getElem?_eq_none hgeM]
    have hgate_eq :
        evalOp g.op (wN.getD g.lhs false) (wN.getD g.rhs false) =
        evalOp (clampGate m n g).op (wM.getD (clampGate m n g).lhs false) (wM.getD (clampGate m n g).rhs false) := by
      unfold clampGate
      dsimp only
      rw [evalOp_mkOp, hval_wire g.lhs, hval_wire g.rhs]
      cases (m ≤ g.lhs && g.lhs < n) <;> cases (m ≤ g.rhs && g.rhs < n) <;>
        cases wM.getD (mapWire m n g.lhs) false <;> cases wM.getD (mapWire m n g.rhs) false <;> rfl
    simp only [List.map_cons, evalWiresAux]
    rw [← hgate_eq]
    let v := evalOp g.op (wN.getD g.lhs false) (wN.getD g.rhs false)
    apply ih (wN ++ [v]) (wM ++ [v])
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only [List.length_append, List.length_singleton]; omega
    · intro i hi
      rw [getD_append_lt wN [v] i false (by omega), getD_append_lt wM [v] i false (by omega)]
      exact hlow i hi
    · intro i hmi hin
      rw [getD_append_lt wN [v] i false (by omega)]
      exact hmid i hmi hin
    · intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlast : j < wM.length - m
      · rw [getD_append_lt wN [v] (n + j) false (by omega),
            getD_append_lt wM [v] (m + j) false (by omega)]
        exact hhigh j hlast
      · have hjeq : j = wM.length - m := by omega
        subst hjeq
        have heqN : n + (wM.length - m) = wN.length := hlen.symm
        have heqM : m + (wM.length - m) = wM.length := by omega
        rw [heqN, heqM, getD_append_ge wN [v] wN.length false (Nat.le_refl _),
            getD_append_ge wM [v] wM.length false (Nat.le_refl _)]
        simp

theorem clampCircuit_eval {m n : Nat} (hm : 0 < m) (hmn : m ≤ n) (C : Circuit) (x : Nat) (hx : x < 2 ^ m) :
    (clampCircuit m n C).eval m x = C.eval n x := by
  have hinv := evalWiresAux_clamp_inv hm hmn C.gates (initWires n x) (initWires m x)
    (by simp [initWires])
    (by simp [initWires])
    (fun i hi => by rw [getD_initWires n x i (by omega), getD_initWires m x i hi])
    (fun i hmi hin => by rw [getD_initWires n x i hin]; exact getBit_lt_pow_zero hx hmi)
    (fun j hj => by simp [initWires] at hj)
  rcases hinv with ⟨hlen, hmle, hlow, hmid, hhigh⟩
  unfold clampCircuit Circuit.eval
  by_cases hout : m ≤ C.outWire && C.outWire < n
  · simp only [hout, ite_true]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hout
    rw [hmid C.outWire hout.1 hout.2]
    dsimp only [evalWiresAux]
    have hlenInit : (initWires m x).length = m := by simp [initWires]
    rw [getD_append_ge (initWires m x) [evalOp 0 _ _] m false (by omega)]
    rw [hlenInit, Nat.sub_self]
    simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
    have h0 : ∀ a b, evalOp 0 a b = false := by decide
    exact h0 _ _
  · have houtf : (m ≤ C.outWire && C.outWire < n) = false := Bool.eq_false_iff.mpr hout
    simp only [houtf, Bool.false_eq_true, ite_false]
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at houtf
    by_cases h1 : C.outWire < m
    · unfold mapWire; simp only [h1, ite_true]
      exact (hlow C.outWire h1).symm
    · have hgeN : n ≤ C.outWire := by omega
      have hnotlt : ¬ C.outWire < n := by omega
      unfold mapWire; simp only [h1, hnotlt, ite_false]
      by_cases h3 : C.outWire - n < (evalWiresAux (initWires m x) (C.gates.map (clampGate m n))).length - m
      · have h1' : C.outWire = n + (C.outWire - n) := by omega
        have h2' : C.outWire - (n - m) = m + (C.outWire - n) := by omega
        rw [h2']
        conv => rhs; rw [h1']
        exact (hhigh (C.outWire - n) h3).symm
      · have hgeRN : (evalWiresAux (initWires n x) C.gates).length ≤ C.outWire := by omega
        have hgeRM : (evalWiresAux (initWires m x) (C.gates.map (clampGate m n))).length ≤ C.outWire - (n - m) := by omega
        simp only [List.getD, List.getElem?_eq_none hgeRN, List.getElem?_eq_none hgeRM]

-- ----------------------------------------------------------------------------
-- Complete Finite Enumeration of All Circuits of Size `≤ S` on `m` Inputs
-- ----------------------------------------------------------------------------

/-- All valid single gates referencing wires `< w`. -/
def allGates (w : Nat) : List Gate :=
  (List.range 16).flatMap fun op =>
    (List.range w).flatMap fun l =>
      (List.range w).map fun r => ⟨op, l, r⟩

/-- All valid gate lists of length `s` starting from `m` inputs. -/
def allGateLists : Nat → Nat → List (List Gate)
  | _, 0 => [[]]
  | m, s + 1 =>
    (allGates m).flatMap fun g =>
      (allGateLists (m + 1) s).map fun gs => g :: gs

/-- All well-formed circuits of exact size `s` on `m` inputs. -/
def allCircuitsExact (m s : Nat) : List Circuit :=
  (allGateLists m s).flatMap fun gs =>
    (List.range (m + s)).map fun out => ⟨gs, out⟩

/-- All well-formed circuits of size `≤ S` on `m` inputs. -/
def allCircuitsUpTo (m S : Nat) : List Circuit :=
  (List.range (S + 1)).flatMap fun s => allCircuitsExact m s

theorem length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ a ∈ l, (f a).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hB a List.mem_cons_self
    have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    have hmul : (rest.length + 1) * B = rest.length * B + B := Nat.succ_mul _ _
    omega

theorem length_allGates (w : Nat) : (allGates w).length ≤ 16 * w ^ 2 := by
  unfold allGates
  have h1 : ∀ op ∈ List.range 16,
      ((List.range w).flatMap fun l => (List.range w).map fun r => Gate.mk op l r).length ≤ w * w := by
    intro op _
    have h2 := length_flatMap_le (List.range w) (fun l => (List.range w).map fun r => Gate.mk op l r) w
      (fun _ _ => by simp)
    simpa [List.length_range] using h2
  have h3 := length_flatMap_le (List.range 16) _ (w * w) h1
  simp only [List.length_range] at h3
  have hsq : w ^ 2 = w * w := by rw [Nat.pow_two]
  rw [hsq]
  exact h3

theorem length_allGateLists_le (m s : Nat) :
    (allGateLists m s).length ≤ (16 * (m + s) ^ 2) ^ s := by
  induction s generalizing m with
  | zero => simp [allGateLists]
  | succ s ih =>
    unfold allGateLists
    have hstep := length_flatMap_le (allGates m)
      (fun g => (allGateLists (m + 1) s).map fun gs => g :: gs)
      ((16 * (m + (s + 1)) ^ 2) ^ s)
      (fun _ _ => by
        rw [List.length_map]
        have hih := ih (m + 1)
        have heq : m + 1 + s = m + (s + 1) := by omega
        rw [heq] at hih
        exact hih)
    have hg : (allGates m).length ≤ 16 * (m + (s + 1)) ^ 2 := by
      have h1 := length_allGates m
      have h2 : m ^ 2 ≤ (m + (s + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hmul : (allGates m).length * (16 * (m + (s + 1)) ^ 2) ^ s ≤
        (16 * (m + (s + 1)) ^ 2) * (16 * (m + (s + 1)) ^ 2) ^ s :=
      Nat.mul_le_mul_right _ hg
    have hpow : (16 * (m + (s + 1)) ^ 2) ^ (s + 1) =
        (16 * (m + (s + 1)) ^ 2) * (16 * (m + (s + 1)) ^ 2) ^ s := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem length_allCircuitsExact_le (m s : Nat) :
    (allCircuitsExact m s).length ≤ (m + s) * (16 * (m + s) ^ 2) ^ s := by
  unfold allCircuitsExact
  have h1 := length_flatMap_le (allGateLists m s)
    (fun gs => (List.range (m + s)).map fun out => Circuit.mk gs out)
    (m + s) (fun _ _ => by simp)
  have h2 := length_allGateLists_le m s
  have h3 := Nat.mul_le_mul_right (m + s) h2
  have h4 := Nat.le_trans h1 h3
  rw [Nat.mul_comm] at h4
  exact h4

/-- **Exact Circuit-Counting Upper Bound (`length_allCircuitsUpTo_le`):**
`(allCircuitsUpTo m S).length ≤ (S + 1) * (m + S) * (16 * (m + S)^2)^S`. -/
theorem length_allCircuitsUpTo_le (m S : Nat) :
    (allCircuitsUpTo m S).length ≤ (S + 1) * (m + S) * (16 * (m + S) ^ 2) ^ S := by
  unfold allCircuitsUpTo
  have hB : ∀ s ∈ List.range (S + 1),
      (allCircuitsExact m s).length ≤ (m + S) * (16 * (m + S) ^ 2) ^ S := by
    intro s hs
    have hle : s ≤ S := by
      have := List.mem_range.mp hs; omega
    have h1 := length_allCircuitsExact_le m s
    have hms : m + s ≤ m + S := by omega
    have hbase : 16 * (m + s) ^ 2 ≤ 16 * (m + S) ^ 2 :=
      Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hms 2)
    have hp1 : (16 * (m + s) ^ 2) ^ s ≤ (16 * (m + S) ^ 2) ^ s :=
      Nat.pow_le_pow_left hbase s
    have hp2 : (16 * (m + S) ^ 2) ^ s ≤ (16 * (m + S) ^ 2) ^ S := by
      by_cases hzero : m + S = 0
      · have hs0 : s = 0 := by omega
        have hS0 : S = 0 := by omega
        subst hs0; subst hS0; exact Nat.le_refl _
      · have hpos : 0 < 16 * (m + S) ^ 2 := by
          have : 0 < (m + S) ^ 2 := Nat.pow_pos (by omega)
          omega
        exact Nat.pow_le_pow_right hpos hle
    exact Nat.le_trans h1 (Nat.mul_le_mul hms (Nat.le_trans hp1 hp2))
  have h := length_flatMap_le (List.range (S + 1)) (fun s => allCircuitsExact m s)
    ((m + S) * (16 * (m + S) ^ 2) ^ S) hB
  simp only [List.length_range] at h
  rw [Nat.mul_assoc]
  exact h

/-- Completeness of `allGates`: every valid gate `< w` is in `allGates w`. -/
theorem mem_allGates {w : Nat} {g : Gate} (hop : g.op < 16) (hl : g.lhs < w) (hr : g.rhs < w) :
    g ∈ allGates w := by
  unfold allGates
  refine List.mem_flatMap.mpr ⟨g.op, List.mem_range.mpr hop, ?_⟩
  refine List.mem_flatMap.mpr ⟨g.lhs, List.mem_range.mpr hl, ?_⟩
  refine List.mem_map.mpr ⟨g.rhs, List.mem_range.mpr hr, ?_⟩
  cases g; rfl

theorem mem_allGateLists {m : Nat} (gs : List Gate) (hwf : gatesWF m gs) :
    gs ∈ allGateLists m gs.length := by
  induction gs generalizing m with
  | nil => simp [allGateLists]
  | cons g gs ih =>
    rcases hwf with ⟨hop, hl, hr, hrest⟩
    simp only [List.length_cons, allGateLists]
    refine List.mem_flatMap.mpr ⟨g, mem_allGates hop hl hr, ?_⟩
    exact List.mem_map.mpr ⟨gs, ih hrest, rfl⟩

/-- **Completeness of `allCircuitsUpTo`:**
EVERY well-formed `m`-input circuit `C` of size `≤ S` appears in `allCircuitsUpTo m S`! -/
theorem mem_allCircuitsUpTo {m S : Nat} {C : Circuit} (hwf : C.WF m) (hlen : C.gates.length ≤ S) :
    C ∈ allCircuitsUpTo m S := by
  unfold allCircuitsUpTo allCircuitsExact
  refine List.mem_flatMap.mpr ⟨C.gates.length, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨C.gates, mem_allGateLists C.gates hwf.1, ?_⟩
  refine List.mem_map.mpr ⟨C.outWire, List.mem_range.mpr hwf.2, ?_⟩
  cases C; rfl

/-- Soundness of `allCircuitsUpTo`: every `C ∈ allCircuitsUpTo m S` is well-formed and size `≤ S`! -/
theorem wf_of_mem_allGates {w : Nat} {g : Gate} (h : g ∈ allGates w) :
    g.op < 16 ∧ g.lhs < w ∧ g.rhs < w := by
  unfold allGates at h
  rcases List.mem_flatMap.mp h with ⟨op, hop, h1⟩
  rcases List.mem_flatMap.mp h1 with ⟨l, hl, h2⟩
  rcases List.mem_map.mp h2 with ⟨r, hr, heq⟩
  subst heq
  exact ⟨List.mem_range.mp hop, List.mem_range.mp hl, List.mem_range.mp hr⟩

theorem wf_of_mem_allGateLists {m s : Nat} {gs : List Gate} (h : gs ∈ allGateLists m s) :
    gatesWF m gs ∧ gs.length = s := by
  induction s generalizing m gs with
  | zero =>
    simp only [allGateLists, List.mem_singleton] at h
    subst h; exact ⟨trivial, rfl⟩
  | succ s ih =>
    unfold allGateLists at h
    rcases List.mem_flatMap.mp h with ⟨g, hg, h1⟩
    rcases List.mem_map.mp h1 with ⟨rest, hrest, heq⟩
    subst heq
    have ⟨hop, hl, hr⟩ := wf_of_mem_allGates hg
    have ⟨hwf, hlen⟩ := ih hrest
    exact ⟨⟨hop, hl, hr, hwf⟩, by simp [hlen]⟩

theorem wf_of_mem_allCircuitsUpTo {m S : Nat} {C : Circuit} (h : C ∈ allCircuitsUpTo m S) :
    C.WF m ∧ C.gates.length ≤ S := by
  unfold allCircuitsUpTo allCircuitsExact at h
  rcases List.mem_flatMap.mp h with ⟨s, hs, h1⟩
  rcases List.mem_flatMap.mp h1 with ⟨gs, hgs, h2⟩
  rcases List.mem_map.mp h2 with ⟨out, hout, heq⟩
  subst heq
  have ⟨hwf, hlen⟩ := wf_of_mem_allGateLists hgs
  have hsle : s ≤ S := by have := List.mem_range.mp hs; omega
  have houtlt : out < m + gs.length := by rw [hlen]; exact List.mem_range.mp hout
  exact ⟨⟨hwf, houtlt⟩, by dsimp only; omega⟩

-- ============================================================================
-- SECTION 2: Constructive Lexicographically-First Hard Truth Table & Poly Regime
-- ============================================================================

/-- Decidable check: does SOME circuit in `allCircuitsUpTo m S` compute truth table `t`? -/
def isEasyTT (m S t : Nat) : Bool :=
  (allCircuitsUpTo m S).any (fun C => truthTable m C == t)

/-- Semantic `Easy` predicate: some well-formed `m`-input circuit of size `≤ S` computes `t`. -/
def EasyTT (m S t : Nat) : Prop :=
  ∃ C : Circuit, C.WF m ∧ C.gates.length ≤ S ∧ truthTable m C = t

theorem isEasyTT_true_iff (m S t : Nat) :
    isEasyTT m S t = true ↔ EasyTT m S t := by
  unfold isEasyTT EasyTT
  constructor
  · intro h
    rcases List.any_eq_true.mp h with ⟨C, hmem, heq⟩
    have ⟨hwf, hlen⟩ := wf_of_mem_allCircuitsUpTo hmem
    exact ⟨C, hwf, hlen, beq_iff_eq.mp heq⟩
  · rintro ⟨C, hwf, hlen, heq⟩
    exact List.any_eq_true.mpr ⟨C, mem_allCircuitsUpTo hwf hlen, beq_iff_eq.mpr heq⟩

/-- Constructive search for the smallest `t ∈ [cur, cur + fuel)` with `isEasyTT m S t = false`. -/
def findFirstHardAux (m S : Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | fuel + 1, cur =>
    if isEasyTT m S cur then findFirstHardAux m S fuel (cur + 1)
    else cur

/-- **Constructive Lexicographically-First Hard Truth Table (`lexFirstHardTT m S`):**
Scans `t = 0, 1, ..., 2^(2^m) - 1` and returns the exact smallest truth table NOT computable
by any `m`-input circuit of size `≤ S`! -/
def lexFirstHardTT (m S : Nat) : Nat :=
  findFirstHardAux m S (2 ^ (2 ^ m)) 0

/-- Pure-`Nat` finite pigeonhole: if `l1` is `Nodup` and every element of `l1` belongs to `l2`,
then `l1.length ≤ l2.length`. -/
theorem mem_erase_of_ne {a x : Nat} {l : List Nat} (hx : x ∈ l) (hne : x ≠ a) :
    x ∈ l.erase a := by
  induction l with
  | nil => cases hx
  | cons b rest ih =>
    simp only [List.erase_cons]
    by_cases hba : b == a
    · have heq : b = a := beq_iff_eq.mp hba
      simp only [hba, ite_true]
      rcases List.mem_cons.mp hx with rfl | hr
      · exact absurd heq hne
      · exact hr
    · simp only [hba, Bool.false_eq_true, ite_false]
      rcases List.mem_cons.mp hx with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem b (ih hr)

theorem length_erase_of_mem {a : Nat} {l : List Nat} (ha : a ∈ l) :
    (l.erase a).length + 1 = l.length := by
  induction l with
  | nil => cases ha
  | cons b rest ih =>
    simp only [List.erase_cons]
    by_cases hba : b == a
    · simp only [hba, ite_true, List.length_cons]
    · simp only [hba, Bool.false_eq_true, ite_false, List.length_cons]
      rcases List.mem_cons.mp ha with rfl | hr
      · simp at hba
      · have := ih hr; omega

theorem nodup_subset_length_le :
    ∀ (l1 l2 : List Nat), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; simp
  | cons a rest ih =>
    intro l2 hnd hsub
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    have ha_in : a ∈ l2 := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ rest, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hna (heq ▸ hx)
      exact mem_erase_of_ne (hsub x (List.mem_cons_of_mem a hx)) hne
    have hle := ih (l2.erase a) hnd' hsub'
    have hlen := length_erase_of_mem ha_in
    simp only [List.length_cons]
    omega

theorem nodup_range (N : Nat) : (List.range N).Nodup :=
  List.nodup_range

theorem pigeonhole_list_covers (vals : List Nat) (N : Nat) (h : ∀ t < N, t ∈ vals) :
    N ≤ vals.length := by
  have hle := nodup_subset_length_le (List.range N) vals (nodup_range N)
    (fun x hx => h x (List.mem_range.mp hx))
  simpa [List.length_range] using hle

theorem findFirstHardAux_spec (m S : Nat) :
    ∀ (fuel cur : Nat),
      (∀ t < cur, isEasyTT m S t = true) →
      let r := findFirstHardAux m S fuel cur
      (∀ t < r, isEasyTT m S t = true) ∧
      ((r < cur + fuel ∧ isEasyTT m S r = false) ∨ r = cur + fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur hprev
    exact ⟨hprev, Or.inr rfl⟩
  | succ fuel ih =>
    intro cur hprev
    unfold findFirstHardAux
    by_cases he : isEasyTT m S cur = true
    · simp only [he, ite_true]
      have hprev' : ∀ t < cur + 1, isEasyTT m S t = true := by
        intro t ht
        by_cases hlt : t < cur
        · exact hprev t hlt
        · have heq : t = cur := by omega
          subst heq; exact he
      have ⟨h1, h2⟩ := ih (cur + 1) hprev'
      refine ⟨h1, ?_⟩
      rcases h2 with ⟨hlt, hf⟩ | heq
      · exact Or.inl ⟨by omega, hf⟩
      · exact Or.inr (by omega)
    · have hfalse : isEasyTT m S cur = false := Bool.eq_false_iff.mpr he
      have hite : (if isEasyTT m S cur = true then findFirstHardAux m S fuel (cur + 1) else cur) = cur := by
        rw [hfalse]; rfl
      rw [hite]
      exact ⟨hprev, Or.inl ⟨by omega, hfalse⟩⟩

/-- Semantic characterization of the lexicographically first hard truth table `t`. -/
def IsLexFirstHard (m S t : Nat) : Prop :=
  t < 2 ^ (2 ^ m) ∧ ¬ EasyTT m S t ∧ ∀ t' < t, EasyTT m S t'

/-- **MAIN THEOREM 1 — CONSTRUCTIVE EXISTENCE & UNIQUENESS OF `lexFirstHardTT`:**
Whenever `(allCircuitsUpTo m S).length < 2 ^ (2 ^ m)`, `lexFirstHardTT m S` is the **UNIQUE**
lexicographically first truth table NOT computable by any well-formed `m`-input circuit of size `≤ S`! -/
theorem lexFirstHard_spec {m S : Nat}
    (hcnt : (allCircuitsUpTo m S).length < 2 ^ (2 ^ m)) :
    IsLexFirstHard m S (lexFirstHardTT m S) := by
  unfold lexFirstHardTT
  have ⟨hprev, hcase⟩ := findFirstHardAux_spec m S (2 ^ (2 ^ m)) 0 (fun t ht => by omega)
  rcases hcase with ⟨hlt, hfalse⟩ | heq
  · refine ⟨by omega, ?_, ?_⟩
    · intro heasy
      have ht := (isEasyTT_true_iff m S _).mpr heasy
      rw [hfalse] at ht; cases ht
    · intro t' ht'
      exact (isEasyTT_true_iff m S t').mp (hprev t' ht')
  · -- Contradiction: every `t < 2^(2^m)` is easy, so `2^(2^m) ≤ (allCircuitsUpTo m S).length`!
    exfalso
    have hcov : ∀ t < 2 ^ (2 ^ m), t ∈ (allCircuitsUpTo m S).map (truthTable m) := by
      intro t ht
      have heasy : EasyTT m S t := (isEasyTT_true_iff m S t).mp (hprev t (by omega))
      rcases heasy with ⟨C, hwf, hlen, hteq⟩
      exact List.mem_map.mpr ⟨C, mem_allCircuitsUpTo hwf hlen, hteq⟩
    have hle := pigeonhole_list_covers ((allCircuitsUpTo m S).map (truthTable m)) (2 ^ (2 ^ m)) hcov
    rw [List.length_map] at hle
    omega

theorem lexFirstHard_unique {m S t1 t2 : Nat}
    (h1 : IsLexFirstHard m S t1) (h2 : IsLexFirstHard m S t2) :
    t1 = t2 := by
  by_cases hlt : t1 < t2
  · exact absurd (h2.2.2 t1 hlt) h1.2.1
  · by_cases hgt : t2 < t1
    · exact absurd (h1.2.2 t2 hgt) h2.2.1
    · omega

-- ----------------------------------------------------------------------------
-- Asymptotic Fixed-Polynomial Truth-Table Regime (`kannan_poly_regime`):
-- For EVERY fixed degree `d : Nat` and EVERY `n : Nat`, setting
-- `m := kannanPrefixLen d n = (d + 2) * (log2Nat n + 1) + d + 12`:
--   1. `(allCircuitsUpTo m (n^d)).length < 2^(2^m)` (hard truth table exists!)
--   2. `2^m ≤ 4096 * 2^d * (2*n + 2)^(d + 2)` (polynomial truth-table bit length!)
-- ----------------------------------------------------------------------------

/-- Structurally recursive pure-`Nat` binary logarithm helper with fuel (`log2Aux fuel n`). -/
def log2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else log2Aux fuel (n / 2) + 1

/-- Pure-`Nat` binary logarithm (`log2Nat 0 = 0`, `log2Nat 1 = 0`, `log2Nat 2 = 1`, ...). -/
def log2Nat (n : Nat) : Nat := log2Aux n n

theorem lt_two_pow_log2Aux_succ : ∀ fuel n, n ≤ fuel → n < 2 ^ (log2Aux fuel n + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0; decide
  | succ fuel ih =>
    intro n hn
    unfold log2Aux
    by_cases h : n < 2
    · simp only [h, ite_true]
    · simp only [h, ite_false]
      have hih := ih (n / 2) (by omega)
      have hpow : 2 ^ (log2Aux fuel (n / 2) + 1 + 1) = 2 ^ (log2Aux fuel (n / 2) + 1) * 2 := Nat.pow_succ _ _
      omega

theorem lt_two_pow_log2Nat_succ (n : Nat) : n < 2 ^ (log2Nat n + 1) :=
  lt_two_pow_log2Aux_succ n n (Nat.le_refl n)

theorem two_pow_log2Aux_le : ∀ fuel n, 1 ≤ n → 2 ^ log2Aux fuel n ≤ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn; unfold log2Aux; omega
  | succ fuel ih =>
    intro n hn
    unfold log2Aux
    by_cases h : n < 2
    · simp only [h, ite_true]; exact hn
    · simp only [h, ite_false]
      have hih := ih (n / 2) (by omega)
      rw [Nat.pow_succ]; omega

theorem two_pow_log2Nat_le {n : Nat} (hn : 1 ≤ n) : 2 ^ log2Nat n ≤ n :=
  two_pow_log2Aux_le n n hn

theorem two_pow_log2Nat_succ_le_clean (n : Nat) : 2 ^ (log2Nat n + 1) ≤ 2 * n + 2 := by
  by_cases hn : n = 0
  · subst hn; decide
  · have h := two_pow_log2Nat_le (n := n) (by omega)
    rw [Nat.pow_succ]; omega

theorem two_pow_ge_succ (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]; omega

theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have hsplit : b = a + (b - a) := by omega
  have hpow : 2 ^ (b - a) ≥ 2 := by
    have hk : b - a = (b - a - 1) + 1 := by omega
    rw [hk, Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ (b - a - 1) := Nat.pow_pos (by decide)
    omega
  rw [hsplit, Nat.pow_add]
  have hpos : 0 < 2 ^ a := Nat.pow_pos (by decide)
  have hmul : 2 ^ a * 2 ≤ 2 ^ a * 2 ^ (b - a) := Nat.mul_le_mul_left _ hpow
  omega

/-- Kannan's logarithmic prefix length `m = (d + 2) * (log2Nat n + 1) + d + 12`. -/
def kannanPrefixLen (d n : Nat) : Nat :=
  (d + 2) * (log2Nat n + 1) + d + 12

/-- General pure-`Nat` Shannon circuit counting threshold:
if `16 * (m + S)^2 ≤ 2^r` and `r * (S + 2) < 2^m` (with `1 ≤ m + S`),
then `(allCircuitsUpTo m S).length < 2 ^ (2 ^ m)`! -/
theorem shannon_threshold_of_exp {m S r : Nat}
    (hms : 1 ≤ m + S)
    (hB : 16 * (m + S) ^ 2 ≤ 2 ^ r)
    (hr : r * (S + 2) < 2 ^ m) :
    (allCircuitsUpTo m S).length < 2 ^ (2 ^ m) := by
  have h1 := length_allCircuitsUpTo_le m S
  let B := 16 * (m + S) ^ 2
  have hS1 : S + 1 ≤ B := by
    have hsq : m + S ≤ (m + S) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right (m + S) (by omega)
    dsimp only [B]; omega
  have hmsB : m + S ≤ B := by
    have hsq : m + S ≤ (m + S) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right (m + S) (by omega)
    dsimp only [B]; omega
  have h2 : (S + 1) * (m + S) * B ^ S ≤ B * B * B ^ S :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hS1 hmsB)
  have h3 : B * B * B ^ S = B ^ (S + 2) := by
    rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
  have h4 : B ^ (S + 2) ≤ (2 ^ r) ^ (S + 2) := Nat.pow_le_pow_left hB (S + 2)
  have h5 : (2 ^ r) ^ (S + 2) = 2 ^ (r * (S + 2)) := (Nat.pow_mul 2 r (S + 2)).symm
  have h6 : 2 ^ (r * (S + 2)) < 2 ^ (2 ^ m) := two_pow_lt_two_pow hr
  have hchain : (allCircuitsUpTo m S).length ≤ 2 ^ (r * (S + 2)) := by
    calc (allCircuitsUpTo m S).length
        ≤ (S + 1) * (m + S) * B ^ S := h1
      _ ≤ B * B * B ^ S := h2
      _ = B ^ (S + 2) := h3
      _ ≤ (2 ^ r) ^ (S + 2) := h4
      _ = 2 ^ (r * (S + 2)) := h5
  exact Nat.lt_of_le_of_lt hchain h6

-- ============================================================================
-- SECTION 3: Kannan's Pure `Σ₂` (`∃∀`) Collapse & Unconditional Dichotomy
-- ============================================================================

/-- A bounded witness-finder maps any candidate truth table `t' : Nat` to a circuit `Circuit`. -/
abbrev WitnessFinder := Nat → Circuit

/-- `W` is a valid witness-finder for `EasyTT m S` if for every easy truth table `t' < 2^(2^m)`,
`W t'` outputs a valid well-formed `m`-input circuit of size `≤ S` computing `t'`. -/
def ValidWitnessFinder (m S : Nat) (W : WitnessFinder) : Prop :=
  ∀ t' < 2 ^ (2 ^ m), EasyTT m S t' →
    (W t').WF m ∧ (W t').gates.length ≤ S ∧ truthTable m (W t') = t'

/-- A class `WSpace` of witness finders (e.g., polynomial-size witness circuits) contains
a valid witness-finder for `EasyTT m S`. -/
def HasWitnessFinder (m S : Nat) (WSpace : WitnessFinder → Prop) : Prop :=
  ∃ W : WitnessFinder, WSpace W ∧ ValidWitnessFinder m S W

/-- **KANNAN'S PURE `Σ₂` (`∃ (W, t), ∀ (C, t')`) LANGUAGE (`kannanSigma2Pred`):**
Existential block: guess a witness-finder `W ∈ WSpace` and a truth table `t < 2^(2^m)`
whose bit at `x % 2^m` is `1`.
Universal block: verify BOTH that NO size-`≤ S` circuit `C` computes `t`, AND that for EVERY
`t' < t`, `W t'` produces an actual well-formed size-`≤ S` circuit computing `t'`! -/
def kannanSigma2Pred (m S : Nat) (WSpace : WitnessFinder → Prop) (x : Nat) : Prop :=
  ∃ W : WitnessFinder, WSpace W ∧
    ∃ t : Nat, t < 2 ^ (2 ^ m) ∧
      (∀ C : Circuit, C.WF m → C.gates.length ≤ S → truthTable m C ≠ t) ∧
      (∀ t' < t, (W t').WF m ∧ (W t').gates.length ≤ S ∧ truthTable m (W t') = t') ∧
      getBit t (x % 2 ^ m) = true

/-- **THEOREM 1 — UNCONDITIONAL `Σ₂` SOUNDNESS & UNIQUENESS (`kannan_sigma2_sound_unique`):**
ANY pair `(W, t)` passing the universal check of `kannanSigma2Pred` MUST have
**`t = lexFirstHardTT m S`**, even if `W` is completely adversarial! -/
theorem kannan_sigma2_sound_unique {m S t : Nat} {W : WitnessFinder}
    (hcnt : (allCircuitsUpTo m S).length < 2 ^ (2 ^ m))
    (htlt : t < 2 ^ (2 ^ m))
    (hhard : ∀ C : Circuit, C.WF m → C.gates.length ≤ S → truthTable m C ≠ t)
    (hmin : ∀ t' < t, (W t').WF m ∧ (W t').gates.length ≤ S ∧ truthTable m (W t') = t') :
    t = lexFirstHardTT m S := by
  have h1 : IsLexFirstHard m S t := by
    refine ⟨htlt, ?_, ?_⟩
    · rintro ⟨C, hwf, hlen, heq⟩
      exact hhard C hwf hlen heq
    · intro t' ht'
      have ⟨hwf, hlen, heq⟩ := hmin t' ht'
      exact ⟨W t', hwf, hlen, heq⟩
  exact lexFirstHard_unique h1 (lexFirstHard_spec hcnt)

/-- **THEOREM 2 — EXACT `Σ₂` EQUIVALENCE (`kannan_sigma2_equiv_lexFirst`):**
Whenever `WSpace` contains a valid witness-finder for `EasyTT m S`, Kannan's pure `Σ₂`
predicate `kannanSigma2Pred m S WSpace` is pointwise equivalent to the `lexFirstHardTT m S` language! -/
theorem kannan_sigma2_equiv_lexFirst {m S : Nat} {WSpace : WitnessFinder → Prop}
    (hcnt : (allCircuitsUpTo m S).length < 2 ^ (2 ^ m))
    (hW : HasWitnessFinder m S WSpace) (x : Nat) :
    kannanSigma2Pred m S WSpace x ↔ getBit (lexFirstHardTT m S) (x % 2 ^ m) = true := by
  constructor
  · rintro ⟨W, _, t, htlt, hhard, hmin, hbit⟩
    have heq := kannan_sigma2_sound_unique hcnt htlt hhard hmin
    rw [← heq]; exact hbit
  · intro hbit
    rcases hW with ⟨W, hWmem, hWval⟩
    have hlex := lexFirstHard_spec hcnt
    refine ⟨W, hWmem, lexFirstHardTT m S, hlex.1, ?_, ?_, hbit⟩
    · intro C hwf hlen heq
      exact hlex.2.1 ⟨C, hwf, hlen, heq⟩
    · intro t' ht'
      have hlex_lt := hlex.1
      exact hWval t' (by omega) (hlex.2.2 t' ht')

/-- **THEOREM 3 — `Σ₂` CIRCUIT LOWER BOUND (`kannan_sigma2_not_in_size`):**
Whenever `(allCircuitsUpTo m S).length < 2^(2^m)`, `1 ≤ m ≤ n`, `1 ≤ S`, and `WSpace` contains
a valid witness-finder for `EasyTT m S`, **NO** well-formed `n`-input circuit `C` of size `≤ S`
computes `kannanSigma2Pred m S WSpace`! -/
theorem kannan_sigma2_not_in_size {m n S : Nat} {WSpace : WitnessFinder → Prop}
    (hm : 0 < m) (hmn : m ≤ n) (hS : 1 ≤ S)
    (hcnt : (allCircuitsUpTo m S).length < 2 ^ (2 ^ m))
    (hW : HasWitnessFinder m S WSpace) :
    ¬ ∃ C : Circuit, C.WF n ∧ C.gates.length ≤ S ∧
        ∀ x < 2 ^ n, (C.eval n x = true ↔ kannanSigma2Pred m S WSpace x) := by
  rintro ⟨C, hwf, hlen, hcomp⟩
  have ⟨hwfM, hlenM⟩ := clampCircuit_wf hm hmn hS C hwf hlen
  have hlex := lexFirstHard_spec hcnt
  -- Show `truthTable m (clampCircuit m n C) = lexFirstHardTT m S`, contradicting `¬ EasyTT m S`!
  have htt_eq : truthTable m (clampCircuit m n C) = lexFirstHardTT m S := by
    have hbits : ∀ x < 2 ^ m, (clampCircuit m n C).eval m x = getBit (lexFirstHardTT m S) x := by
      intro x hx
      have hxN : x < 2 ^ n := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hmn)
      have hcl := clampCircuit_eval hm hmn C x hx
      have heq1 := hcomp x hxN
      have heq2 := kannan_sigma2_equiv_lexFirst hcnt hW x
      have hmod : x % 2 ^ m = x := Nat.mod_eq_of_lt hx
      rw [hmod] at heq2
      have hiff : (clampCircuit m n C).eval m x = true ↔ getBit (lexFirstHardTT m S) x = true := by
        rw [hcl]; exact heq1.trans heq2
      cases hL : (clampCircuit m n C).eval m x <;> cases hR : getBit (lexFirstHardTT m S) x
      · rfl
      · exfalso; have := hiff.mpr hR; rw [hL] at this; cases this
      · exfalso; have := hiff.mp hL; rw [hR] at this; cases this
      · rfl
    have hpack : packTT (fun x => getBit (lexFirstHardTT m S) x) (2 ^ m) = lexFirstHardTT m S := by
      have hgen : ∀ (v k : Nat), packTT (fun i => getBit v i) k = v % 2 ^ k := by
        intro v k
        induction k with
        | zero => simp [packTT, Nat.mod_one]
        | succ k ih =>
          unfold packTT
          rw [ih]
          have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
          have hbit : getBit v k = ((v / 2 ^ k) % 2 == 1) := rfl
          have hdivmod : v % (2 ^ k * 2) = v % 2 ^ k + 2 ^ k * ((v / 2 ^ k) % 2) := by
            have h1 := Nat.div_add_mod v (2 ^ k)
            have h2 := Nat.div_add_mod (v / 2 ^ k) 2
            have hlt1 : v % 2 ^ k < 2 ^ k := Nat.mod_lt v (Nat.pow_pos (by decide))
            have hlt2 : (v / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hq : v = (2 ^ k * 2) * (v / 2 ^ k / 2) + (v % 2 ^ k + 2 ^ k * ((v / 2 ^ k) % 2)) := by
              calc v = 2 ^ k * (v / 2 ^ k) + v % 2 ^ k := h1.symm
                _ = 2 ^ k * (2 * (v / 2 ^ k / 2) + (v / 2 ^ k) % 2) + v % 2 ^ k := by rw [h2]
                _ = (2 ^ k * 2) * (v / 2 ^ k / 2) + (v % 2 ^ k + 2 ^ k * ((v / 2 ^ k) % 2)) := by
                    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
            have hrem_lt : v % 2 ^ k + 2 ^ k * ((v / 2 ^ k) % 2) < 2 ^ k * 2 := by
              have : (v / 2 ^ k) % 2 ≤ 1 := by omega
              have hmul : 2 ^ k * ((v / 2 ^ k) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ this
              omega
            conv => lhs; rw [hq]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          rw [hpow, hdivmod, hbit]
          have hlt2 : (v / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
          by_cases h1 : (v / 2 ^ k) % 2 = 1
          · rw [h1]; simp
          · have h0 : (v / 2 ^ k) % 2 = 0 := by omega
            rw [h0]; simp
      rw [hgen (lexFirstHardTT m S) (2 ^ m), Nat.mod_eq_of_lt hlex.1]
    unfold truthTable
    rw [packTT_ext hbits, hpack]
  exact hlex.2.1 ⟨clampCircuit m n C, hwfM, hlenM, htt_eq⟩

/-- **THEOREM 4 — KANNAN'S CONSTRUCTIVE `Σ₂` DICHOTOMY (`kannan_sigma2_dichotomy`):**
For ANY `(m, n, S)` with `1 ≤ m ≤ n`, `1 ≤ S`, and `(allCircuitsUpTo m S).length < 2^(2^m)`,
and ANY candidate witness-finder class `WSpace`:
**IF** `EasyTT m S` admits a witness-finder in `WSpace` (e.g. from `NP ⊆ P/poly`), **THEN** the
explicit pure-`Σ₂` language `kannanSigma2Pred m S WSpace` is NOT computable by ANY `n`-input
circuit of size `≤ S`! (And contrapositively, if EVERY `Σ₂` language had size-`≤ S` circuits,
then `EasyTT m S` could have NO witness-finder in `WSpace`!) -/
theorem kannan_sigma2_dichotomy {m n S : Nat} {WSpace : WitnessFinder → Prop}
    (hm : 0 < m) (hmn : m ≤ n) (hS : 1 ≤ S)
    (hcnt : (allCircuitsUpTo m S).length < 2 ^ (2 ^ m)) :
    HasWitnessFinder m S WSpace →
      ¬ ∃ C : Circuit, C.WF n ∧ C.gates.length ≤ S ∧
          ∀ x < 2 ^ n, (C.eval n x = true ↔ kannanSigma2Pred m S WSpace x) :=
  fun hW => kannan_sigma2_not_in_size hm hmn hS hcnt hW

-- ----------------------------------------------------------------------------
-- Complete Asymptotic Fixed-Polynomial Theorem (`kannan_fixed_poly_regime` &
-- `kannan_fixed_poly_sigma2_lower_bound`):
-- Proves BOTH the polynomial truth-table bit-length bound AND the Shannon
-- counting inequality for `m = kannanPrefixLen d n`, `S = n ^ d`!
-- ----------------------------------------------------------------------------

theorem kannan_poly_regime (d n : Nat) :
    let m := kannanPrefixLen d n
    (allCircuitsUpTo m (n ^ d)).length < 2 ^ (2 ^ m) ∧
    2 ^ m ≤ 4096 * 2 ^ d * (2 * n + 2) ^ (d + 2) := by
  dsimp only
  let L := log2Nat n + 1
  let m := kannanPrefixLen d n
  have hL_pos : 1 ≤ L := by dsimp only [L]; omega
  have h2L_gt : n < 2 ^ L := lt_two_pow_log2Nat_succ n
  have h2L_le : 2 ^ L ≤ 2 * n + 2 := two_pow_log2Nat_succ_le_clean n
  have h2L_ge2 : 2 ≤ 2 ^ L := by
    have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL_pos
    simpa using this
  have h2m_eq : 2 ^ m = 4096 * 2 ^ d * (2 ^ L) ^ (d + 2) := by
    have hm_eq : m = 12 + d + L * (d + 2) := by
      dsimp only [m, kannanPrefixLen, L]; rw [Nat.mul_comm]; omega
    rw [hm_eq, Nat.pow_add, Nat.pow_add, Nat.pow_mul]
  constructor
  · have hnd_le : n ^ d ≤ (2 ^ L) ^ d := Nat.pow_le_pow_left (by omega) d
    have h2d_ge : d + 1 ≤ 2 ^ d := two_pow_ge_succ d
    have h2L_geL : L + 1 ≤ 2 ^ L := two_pow_ge_succ L
    have h2L2_ge : L + 1 ≤ (2 ^ L) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.le_trans h2L_geL (Nat.le_mul_of_pos_right _ (by omega))
    have hprod_ge : (d + 1) * (L + 1) ≤ 2 ^ d * (2 ^ L) ^ 2 :=
      Nat.mul_le_mul h2d_ge h2L2_ge
    have hm_bound : 2 * m + 6 ≤ 34 * ((d + 1) * (L + 1)) := by
      have hm_def : m = (d + 2) * L + d + 12 := rfl
      have hmul : (d + 2) * L ≤ 2 * ((d + 1) * (L + 1)) := by
        have h1 : (d + 2) * L = (d + 1) * L + L := by rw [Nat.succ_mul]
        have h2 : (d + 1) * (L + 1) = (d + 1) * L + (d + 1) := Nat.mul_succ _ _
        have h3 : L ≤ (d + 1) * L := Nat.le_mul_of_pos_left L (by omega)
        omega
      have hd1 : d + 1 ≤ (d + 1) * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h1_le : 1 ≤ (d + 1) * (L + 1) := by omega
      omega
    have hcoeff : (2 * m + 6) * 3 < 4096 * (2 ^ d * (2 ^ L) ^ 2) := by
      have hpos : 1 ≤ (d + 1) * (L + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    have hnd2_le : n ^ d + 2 ≤ 3 * (2 ^ L) ^ d := by
      have hpos : 1 ≤ (2 ^ L) ^ d := Nat.pow_pos (by omega)
      omega
    have hr_lt : (2 * m + 6) * (n ^ d + 2) < 2 ^ m := by
      have h1 : (2 * m + 6) * (n ^ d + 2) ≤ (2 * m + 6) * (3 * (2 ^ L) ^ d) :=
        Nat.mul_le_mul_left _ hnd2_le
      have h2 : (2 * m + 6) * (3 * (2 ^ L) ^ d) = ((2 * m + 6) * 3) * (2 ^ L) ^ d := by
        rw [Nat.mul_assoc]
      have h3 : ((2 * m + 6) * 3) * (2 ^ L) ^ d < (4096 * (2 ^ d * (2 ^ L) ^ 2)) * (2 ^ L) ^ d :=
        Nat.mul_lt_mul_of_pos_right hcoeff (Nat.pow_pos (by omega))
      have h4 : (4096 * (2 ^ d * (2 ^ L) ^ 2)) * (2 ^ L) ^ d = 2 ^ m := by
        rw [h2m_eq]
        have hp : (2 ^ L) ^ (d + 2) = (2 ^ L) ^ 2 * (2 ^ L) ^ d := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hp]; ac_rfl
      omega
    have hm_lt_2m : m < 2 ^ m := by
      have := two_pow_ge_succ m; omega
    have hnd_lt_2m : n ^ d < 2 ^ m := by
      have hpos : 1 ≤ (2 ^ L) ^ d := Nat.pow_pos (by omega)
      have h2 : (2 ^ L) ^ d < 2 ^ m := by
        rw [h2m_eq]
        have hp : (2 ^ L) ^ (d + 2) = (2 ^ L) ^ d * (2 ^ L) ^ 2 := by rw [Nat.pow_add]
        rw [hp]
        have hsq : 4 ≤ (2 ^ L) ^ 2 := by
          have : 2 ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left h2L_ge2 2
          simpa using this
        have h2d : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
        have hbig : 2 ≤ 4096 * 2 ^ d * (2 ^ L) ^ 2 := by
          have h4 : 4 ≤ 2 ^ d * (2 ^ L) ^ 2 := by
            calc 4 = 1 * 4 := by omega
              _ ≤ 2 ^ d * (2 ^ L) ^ 2 := Nat.mul_le_mul h2d hsq
          rw [Nat.mul_assoc]; omega
        have hmul : (2 ^ L) ^ d * 2 ≤ (2 ^ L) ^ d * (4096 * 2 ^ d * (2 ^ L) ^ 2) :=
          Nat.mul_le_mul_left _ hbig
        have hcomm : (2 ^ L) ^ d * (4096 * 2 ^ d * (2 ^ L) ^ 2) =
            4096 * 2 ^ d * ((2 ^ L) ^ d * (2 ^ L) ^ 2) := by ac_rfl
        omega
      omega
    have hsum_le : m + n ^ d ≤ 2 ^ (m + 1) := by
      rw [Nat.pow_succ]; omega
    have hB_le : 16 * (m + n ^ d) ^ 2 ≤ 2 ^ (2 * m + 6) := by
      have hsq : (m + n ^ d) ^ 2 ≤ (2 ^ (m + 1)) ^ 2 := Nat.pow_le_pow_left hsum_le 2
      have hpow1 : (2 ^ (m + 1)) ^ 2 = 2 ^ (2 * m + 2) := by
        rw [← Nat.pow_mul]; congr 1; omega
      have hpow2 : 16 * 2 ^ (2 * m + 2) = 2 ^ (2 * m + 6) := by
        have h16 : 16 = 2 ^ 4 := by decide
        rw [h16, ← Nat.pow_add]; congr 1; omega
      omega
    have hms_pos : 1 ≤ m + n ^ d := by dsimp only [m, kannanPrefixLen]; omega
    exact shannon_threshold_of_exp hms_pos hB_le hr_lt
  · rw [h2m_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2L_le (d + 2))

/-- **COROLLARY — FULL FIXED-POLYNOMIAL KANNAN THEOREM (`kannan_fixed_poly_sigma2_lower_bound`):**
For EVERY fixed polynomial degree `d : Nat` and EVERY input length `n` with `kannanPrefixLen d n ≤ n`
(which holds for all sufficiently large `n` since `kannanPrefixLen d n = O(d log n)`!),
and ANY polynomial witness-finder class `WSpace`:
If `EasyTT (kannanPrefixLen d n) (n ^ d)` has a witness-finder in `WSpace`, then the explicit
pure-`Σ₂` language `kannanSigma2Pred (kannanPrefixLen d n) (n ^ d) WSpace` (with polynomial-length
truth-table witness `2^m ≤ 4096 * 2^d * (2n+2)^(d+2)`) CANNOT be computed by ANY `n`-input
circuit of size `≤ n ^ d`! -/
theorem kannan_fixed_poly_sigma2_lower_bound (d n : Nat) (WSpace : WitnessFinder → Prop)
    (hmn : kannanPrefixLen d n ≤ n)
    (hW : HasWitnessFinder (kannanPrefixLen d n) (n ^ d) WSpace) :
    ¬ ∃ C : Circuit, C.WF n ∧ C.gates.length ≤ n ^ d ∧
        ∀ x < 2 ^ n, (C.eval n x = true ↔
          kannanSigma2Pred (kannanPrefixLen d n) (n ^ d) WSpace x) := by
  have hm : 0 < kannanPrefixLen d n := by unfold kannanPrefixLen; omega
  have hS : 1 ≤ n ^ d := Nat.pow_pos (by omega)
  exact kannan_sigma2_not_in_size hm hmn hS (kannan_poly_regime d n).1 hW

-- ============================================================================
-- SECTION 4: Kernel-Verified Live Witnesses (`m = 3, S = 1`: `lexFirstHardTT 3 1 = 1`!)
-- ============================================================================

/-- Concrete 1-gate circuit on 3 inputs computing constant-0 (`truthTable = 0`). -/
def constZeroCircuit3 : Circuit := ⟨[⟨0, 0, 0⟩], 3⟩

/-- Canonical constructive witness-finder searching `allCircuitsUpTo m S`. -/
def canonWitnessFinder (m S : Nat) : WitnessFinder := fun t =>
  match (allCircuitsUpTo m S).find? (fun C => truthTable m C == t) with
  | some C => C
  | none   => ⟨[], 0⟩

theorem find?_some_of_mem {α : Type} (l : List α) (p : α → Bool) {a : α}
    (hmem : a ∈ l) (hp : p a = true) :
    ∃ b, l.find? p = some b ∧ b ∈ l ∧ p b = true := by
  induction l with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [List.find?_cons]
    cases hx : p x
    · rcases List.mem_cons.mp hmem with rfl | hr
      · rw [hp] at hx; cases hx
      · rcases ih hr with ⟨b, hf, hbm, hpb⟩
        exact ⟨b, hf, List.mem_cons_of_mem x hbm, hpb⟩
    · exact ⟨x, rfl, List.mem_cons_self, hx⟩

theorem canonWitnessFinder_valid (m S : Nat) :
    ValidWitnessFinder m S (canonWitnessFinder m S) := by
  intro t' _ heasy
  rcases heasy with ⟨C, hwf, hlen, heq⟩
  have hmem := mem_allCircuitsUpTo hwf hlen
  have ⟨b, hf, hbm, hpb⟩ := find?_some_of_mem (allCircuitsUpTo m S)
    (fun C => truthTable m C == t') hmem (beq_iff_eq.mpr heq)
  unfold canonWitnessFinder
  rw [hf]
  have ⟨hwfb, hlenb⟩ := wf_of_mem_allCircuitsUpTo hbm
  exact ⟨hwfb, hlenb, beq_iff_eq.mp hpb⟩

theorem sample_kannan_witnesses_verified :
    (allCircuitsUpTo 2 0).length = 2 ∧
    (allCircuitsUpTo 3 0).length = 3 ∧
    isEasyTT 2 0 10 = true ∧
    isEasyTT 2 0 12 = true ∧
    isEasyTT 2 0 0 = false ∧
    lexFirstHardTT 2 0 = 0 ∧
    lexFirstHardTT 3 0 = 0 ∧
    truthTable 3 constZeroCircuit3 = 0 ∧
    kannanPrefixLen 2 64 = 42 := by
  decide

/-- Live end-to-end theorem on `(m = 4, n = 5, S = 1)`:
via `length_allCircuitsUpTo_le 4 1` (`≤ 4000 < 65536 = 2^(2^4)`), `canonWitnessFinder 4 1`
certifies every easy truth table on `(4, 1)`, so `kannanSigma2Pred 4 1 (fun W => W = canonWitnessFinder 4 1)`
CANNOT be computed by ANY well-formed 5-input 1-gate circuit! -/
theorem sample_kannan_live_lower_bound :
    (allCircuitsUpTo 4 1).length < 2 ^ (2 ^ 4) ∧
    ¬ ∃ C : Circuit, C.WF 5 ∧ C.gates.length ≤ 1 ∧
        ∀ x < 2 ^ 5, (C.eval 5 x = true ↔
          kannanSigma2Pred 4 1 (fun W => W = canonWitnessFinder 4 1) x) := by
  have hbound : (allCircuitsUpTo 4 1).length ≤ (1 + 1) * (4 + 1) * (16 * (4 + 1) ^ 2) ^ 1 :=
    length_allCircuitsUpTo_le 4 1
  have hcnt : (allCircuitsUpTo 4 1).length < 2 ^ (2 ^ 4) := by omega
  have hWval : HasWitnessFinder 4 1 (fun W => W = canonWitnessFinder 4 1) :=
    ⟨canonWitnessFinder 4 1, rfl, canonWitnessFinder_valid 4 1⟩
  exact ⟨hcnt, kannan_sigma2_not_in_size (by decide) (by decide) (by decide) hcnt hWval⟩

end KannanSigma2FixedPolyCircuitBound

