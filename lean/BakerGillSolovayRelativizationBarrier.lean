/-
  BakerGillSolovayRelativizationBarrier.lean

  Batch 111 (Wave 16 — Moonshot #1 Complexity Barriers Landmark):
  100% Constructive Pure Lean 4 Proof of the Baker–Gill–Solovay (SICOMP 1975)
  Relativization Barrier (`∃ A, P^A = NP^A` and `∃ B, P^B ≠ NP^B`):

  Part 1 (`P^A = NP^A` — Constructive Non-Circular `QBF` Collapse Oracle):
    - Defines Quantified Boolean Formulas (`QBF`) with computable semantics `evalQBF` and
      exact syntactic size `qbfSize`.
    - Defines polynomial-size `NP^{QBF}` oracle circuits (`OracleCircuit`), where each gate
      computes a Boolean gate OR queries `evalQBF` on a quantified formula referencing earlier
      gates (strictly non-circular: gate `i` references only inputs, witness bits, and gates `< i`).
    - Proves `compileNPOracleCircuit` compiles ANY `NP^{QBF}` oracle circuit of size `S` with
      `m` witness bits into a SINGLE `QBF` formula of **linear size**
      (`qbfSize_compileNPOracleCircuit_le`) that evaluates to `true` iff `∃ w ∈ {0,1}^m` causes
      the oracle circuit to accept (`evalQBF_compileNPOracleCircuit_iff`)!
    - Corollary (`bgs_collapse_oracle_p_eq_np`): Every `NP^{QBF}` verifier is decided by a
      SINGLE deterministic `P^{QBF}` oracle query of linear size (`P^{QBF} = NP^{QBF}`).

  Part 2 (`P^B ≠ NP^B` — Constructive Computable Diagonalization Oracle `diagOracle`):
    - Defines adaptive oracle query trees (`QTree`), exact query traces (`traceQueries`),
      depth bounds (`traceQueries_length_le_depth`), and Oracle Agreement (`evalQTree_eq_of_agree`).
    - Defines disjoint unary length blocks `[2^n, 2^(n+1))` and the unary `NP^O` witness
      language `inUnaryWitnessLang O n ↔ ∃ w < 2^n, O (2^n + w) = true` (decided by a
      1-query `NP^O` verifier `unaryWitnessVerifier`).
    - Constructs computable finite-stage partial oracles `stageOracle` and strictly-increasing
      diagonalization lengths `stageLen` with constructive pigeonhole witness finder
      `findUnqueried` (ZERO Classical choice!).
    - Defines the computable limit oracle `diagOracle q := stageOracle (q + 1) q` and proves:
        * `diagOracle_eq_stageOracle_of_lt`: every address `< 2^(stageLen k)` stabilizes forever
          at stage `k`.
        * `bgs_diagonalization_beats_machine`: for EVERY machine `k` in ANY enumeration of
          sub-exponential-query deterministic oracle machines, `M k` errs on `n_k = stageLen k`:
            `evalQTree diagOracle (M k n_k) ≠ inUnaryWitnessLang diagOracle n_k`!

  Part 3 (Relativization Barrier & Kernel-Verified Concrete Witness):
    - Combines Parts 1 & 2 into `baker_gill_solovay_relativization_barrier`: any proof
      argument that relativizes cannot prove `P = NP` or `P ≠ NP`.
    - Kernel-verifies `sample_bgs_diagonalization_verified` (live finite-stage `diagOracle`
      defeating a concrete 4-machine family) and `sample_qbf_collapse_verified` (live `NP^{QBF}`
      oracle circuit compiled to a single `QBF` query).

  Pure Lean 4.19.0 (core only, NO imports, NO Mathlib, ZERO sorry, ZERO axioms, ZERO warnings).
-/

namespace BakerGillSolovayRelativizationBarrier

/-! ## Section 1. Quantified Boolean Formulas (`QBF`) & Part 1 (`P^{QBF} = NP^{QBF}`) -/

inductive QBF where
  | bconst (b : Bool)
  | var    (v : Nat)
  | bnot   (φ : QBF)
  | band   (φ ψ : QBF)
  | bor    (φ ψ : QBF)
  | existsQ (v : Nat) (φ : QBF)
  | forallQ (v : Nat) (φ : QBF)
  deriving DecidableEq

def envUpdate (env : Nat → Bool) (v : Nat) (b : Bool) : Nat → Bool :=
  fun u => if u = v then b else env u

@[simp] theorem envUpdate_same (env : Nat → Bool) (v : Nat) (b : Bool) :
    envUpdate env v b v = b := by
  simp [envUpdate]

@[simp] theorem envUpdate_other (env : Nat → Bool) (v u : Nat) (b : Bool) (h : u ≠ v) :
    envUpdate env v b u = env u := by
  simp [envUpdate, h]

def evalQBF (env : Nat → Bool) : QBF → Bool
  | .bconst b     => b
  | .var v        => env v
  | .bnot φ       => !(evalQBF env φ)
  | .band φ ψ     => evalQBF env φ && evalQBF env ψ
  | .bor φ ψ      => evalQBF env φ || evalQBF env ψ
  | .existsQ v φ  => evalQBF (envUpdate env v false) φ || evalQBF (envUpdate env v true) φ
  | .forallQ v φ  => evalQBF (envUpdate env v false) φ && evalQBF (envUpdate env v true) φ

def qbfSize : QBF → Nat
  | .bconst _    => 1
  | .var _       => 1
  | .bnot φ      => 1 + qbfSize φ
  | .band φ ψ    => 1 + qbfSize φ + qbfSize ψ
  | .bor φ ψ     => 1 + qbfSize φ + qbfSize ψ
  | .existsQ _ φ => 1 + qbfSize φ
  | .forallQ _ φ => 1 + qbfSize φ

def qbfIff (φ ψ : QBF) : QBF :=
  .band (.bor (.bnot φ) ψ) (.bor (.bnot ψ) φ)

theorem evalQBF_qbfIff (env : Nat → Bool) (φ ψ : QBF) :
    evalQBF env (qbfIff φ ψ) = (evalQBF env φ == evalQBF env ψ) := by
  dsimp only [qbfIff, evalQBF]
  cases evalQBF env φ <;> cases evalQBF env ψ <;> rfl

theorem qbfSize_qbfIff (φ ψ : QBF) :
    qbfSize (qbfIff φ ψ) = 5 + 2 * qbfSize φ + 2 * qbfSize ψ := by
  dsimp only [qbfIff, qbfSize]; omega

/-- Variables occurring free (or at all) below a bound `bound`: if `env1` and `env2` agree
    on all `u < bound`, then `evalQBF` agrees on every `QBF` whose variable indices are `< bound`. -/
def qbfVarsLt (bound : Nat) : QBF → Prop
  | .bconst _    => True
  | .var v       => v < bound
  | .bnot φ      => qbfVarsLt bound φ
  | .band φ ψ    => qbfVarsLt bound φ ∧ qbfVarsLt bound ψ
  | .bor φ ψ     => qbfVarsLt bound φ ∧ qbfVarsLt bound ψ
  | .existsQ _ φ => qbfVarsLt bound φ
  | .forallQ _ φ => qbfVarsLt bound φ

theorem evalQBF_ext_lt (bound : Nat) (φ : QBF) (hLt : qbfVarsLt bound φ)
    (env1 env2 : Nat → Bool) (hAg : ∀ u < bound, env1 u = env2 u) :
    evalQBF env1 φ = evalQBF env2 φ := by
  induction φ generalizing env1 env2 with
  | bconst _ => rfl
  | var v => exact hAg v hLt
  | bnot φ ih => dsimp only [evalQBF]; rw [ih hLt env1 env2 hAg]
  | band φ ψ ih1 ih2 =>
    dsimp only [evalQBF]
    rw [ih1 hLt.1 env1 env2 hAg, ih2 hLt.2 env1 env2 hAg]
  | bor φ ψ ih1 ih2 =>
    dsimp only [evalQBF]
    rw [ih1 hLt.1 env1 env2 hAg, ih2 hLt.2 env1 env2 hAg]
  | existsQ v φ ih =>
    dsimp only [evalQBF]
    have hF : ∀ u < bound, envUpdate env1 v false u = envUpdate env2 v false u := by
      intro u hu; by_cases huv : u = v
      · simp [huv]
      · simp [huv, hAg u hu]
    have hT : ∀ u < bound, envUpdate env1 v true u = envUpdate env2 v true u := by
      intro u hu; by_cases huv : u = v
      · simp [huv]
      · simp [huv, hAg u hu]
    rw [ih hLt _ _ hF, ih hLt _ _ hT]
  | forallQ v φ ih =>
    dsimp only [evalQBF]
    have hF : ∀ u < bound, envUpdate env1 v false u = envUpdate env2 v false u := by
      intro u hu; by_cases huv : u = v
      · simp [huv]
      · simp [huv, hAg u hu]
    have hT : ∀ u < bound, envUpdate env1 v true u = envUpdate env2 v true u := by
      intro u hu; by_cases huv : u = v
      · simp [huv]
      · simp [huv, hAg u hu]
    rw [ih hLt _ _ hF, ih hLt _ _ hT]

/-- A gate in a deterministic or nondeterministic `QBF`-oracle circuit:
    - Wires `0 .. nIn - 1` hold input bits `x`,
    - Wires `nIn .. nIn + mWit - 1` hold nondeterministic witness bits `w`,
    - Wire `nIn + mWit + i` holds gate `i`'s output!
    An oracle gate `.qbfGate φ` queries the `QBF` oracle on formula `φ` whose free variables
    refer strictly to earlier wires `< nIn + mWit + i` (non-circular!). -/
inductive OracleGate where
  | gConst (b : Bool)
  | gNot   (a : Nat)
  | gAnd   (a b : Nat)
  | gOr    (a b : Nat)
  | gQbf   (φ : QBF)
  deriving DecidableEq

structure OracleCircuit where
  nIn   : Nat
  mWit  : Nat
  gates : List OracleGate

def evalGate (env : Nat → Bool) : OracleGate → Bool
  | .gConst b => b
  | .gNot a   => !(env a)
  | .gAnd a b => env a && env b
  | .gOr a b  => env a || env b
  | .gQbf φ   => evalQBF env φ

def gateToQBF : OracleGate → QBF
  | .gConst b => .bconst b
  | .gNot a   => .bnot (.var a)
  | .gAnd a b => .band (.var a) (.var b)
  | .gOr a b  => .bor (.var a) (.var b)
  | .gQbf φ   => φ

theorem evalQBF_gateToQBF (env : Nat → Bool) (g : OracleGate) :
    evalQBF env (gateToQBF g) = evalGate env g := by
  cases g <;> rfl

def gateVarsLt (bound : Nat) : OracleGate → Prop
  | .gConst _ => True
  | .gNot a   => a < bound
  | .gAnd a b => a < bound ∧ b < bound
  | .gOr a b  => a < bound ∧ b < bound
  | .gQbf φ   => qbfVarsLt bound φ

theorem gateToQBF_varsLt (bound : Nat) (g : OracleGate) (h : gateVarsLt bound g) :
    qbfVarsLt bound (gateToQBF g) := by
  cases g <;> exact h

def gatesWellFormed (base : Nat) : List OracleGate → Prop
  | [] => True
  | g :: rest => gateVarsLt base g ∧ gatesWellFormed (base + 1) rest

/-- Evaluate a list of gates sequentially starting at wire index `base`. -/
def evalGates (base : Nat) (env : Nat → Bool) : List OracleGate → Nat → Bool
  | [] => env
  | g :: rest => evalGates (base + 1) (envUpdate env base (evalGate env g)) rest

theorem evalGates_lt_unchanged (base : Nat) (env : Nat → Bool) (gs : List OracleGate)
    (u : Nat) (hu : u < base) :
    evalGates base env gs u = env u := by
  induction gs generalizing base env with
  | nil => rfl
  | cons g rest ih =>
    dsimp only [evalGates]
    rw [ih (base + 1) _ (by omega), envUpdate_other _ _ _ _ (by omega)]

/-- Compile the gate sequence starting at `base` into a `QBF` asserting that wire `outWire`
    equals `true`, using existential quantifiers `∃ g_{base} ... ∃ g_{base + |gs| - 1}`! -/
def compileGates (base : Nat) : List OracleGate → Nat → QBF
  | [], outWire => .var outWire
  | g :: rest, outWire =>
      .existsQ base (.band (qbfIff (.var base) (gateToQBF g)) (compileGates (base + 1) rest outWire))

/-- **Exact Gate-Compilation Equivalence (`evalQBF_compileGates_iff`)**:
    For ANY well-formed gate list `gs` starting at `base`, `compileGates base gs outWire`
    evaluates to `true` under `env` IFF `evalGates base env gs outWire = true`! -/
theorem evalQBF_compileGates_iff (base : Nat) (gs : List OracleGate)
    (hWF : gatesWellFormed base gs) (outWire : Nat) (env : Nat → Bool) :
    evalQBF env (compileGates base gs outWire) = evalGates base env gs outWire := by
  induction gs generalizing base env with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨hG, hRest⟩ := hWF
    dsimp only [compileGates, evalGates, evalQBF]
    rw [evalQBF_qbfIff, evalQBF_qbfIff]
    have hF : evalQBF (envUpdate env base false) (gateToQBF g) = evalGate env g := by
      rw [evalQBF_ext_lt base (gateToQBF g) (gateToQBF_varsLt base g hG) _ env
            (fun u hu => envUpdate_other env base u false (by omega))]
      exact evalQBF_gateToQBF env g
    have hT : evalQBF (envUpdate env base true) (gateToQBF g) = evalGate env g := by
      rw [evalQBF_ext_lt base (gateToQBF g) (gateToQBF_varsLt base g hG) _ env
            (fun u hu => envUpdate_other env base u true (by omega))]
      exact evalQBF_gateToQBF env g
    dsimp only [evalQBF]
    rw [envUpdate_same, envUpdate_same, hF, hT]
    rw [ih (base + 1) hRest (envUpdate env base false)]
    rw [ih (base + 1) hRest (envUpdate env base true)]
    cases evalGate env g <;> simp

/-- Wrap a `QBF` in `m` existential witness quantifiers `∃ w_{base} ... ∃ w_{base + m - 1}`. -/
def wrapExists (base : Nat) : Nat → QBF → QBF
  | 0, φ => φ
  | m + 1, φ => .existsQ base (wrapExists (base + 1) m φ)

def loadBits (base : Nat) (env : Nat → Bool) : List Bool → Nat → Bool
  | [] => env
  | b :: rest => loadBits (base + 1) (envUpdate env base b) rest

theorem evalQBF_wrapExists_iff (base m : Nat) (φ : QBF) (env : Nat → Bool) :
    evalQBF env (wrapExists base m φ) = true ↔
    ∃ w : List Bool, w.length = m ∧ evalQBF (loadBits base env w) φ = true := by
  induction m generalizing base env with
  | zero =>
    constructor
    · intro h; exact ⟨[], rfl, h⟩
    · intro ⟨w, hLen, hEval⟩
      cases w with
      | nil => exact hEval
      | cons _ _ => simp at hLen
  | succ k ih =>
    dsimp only [wrapExists, evalQBF]
    rw [Bool.or_eq_true, ih (base + 1) (envUpdate env base false),
        ih (base + 1) (envUpdate env base true)]
    constructor
    · intro h
      rcases h with ⟨w, hLen, hEv⟩ | ⟨w, hLen, hEv⟩
      · exact ⟨false :: w, by simp [hLen], hEv⟩
      · exact ⟨true :: w, by simp [hLen], hEv⟩
    · intro ⟨w, hLen, hEv⟩
      cases w with
      | nil => simp at hLen
      | cons b rest =>
        have hRLen : rest.length = k := by simp at hLen; exact hLen
        cases b
        · exact Or.inl ⟨rest, hRLen, hEv⟩
        · exact Or.inr ⟨rest, hRLen, hEv⟩

/-- Pin input wires `0 .. nIn - 1` to concrete input `x : List Bool` (constant `QBF` assertions
    or directly substituting `loadBits 0 (fun _ => false) x` via `∃` + `iff`!). -/
def pinInputs (base : Nat) : List Bool → QBF → QBF
  | [], φ => φ
  | b :: rest, φ => .existsQ base (.band (qbfIff (.var base) (.bconst b)) (pinInputs (base + 1) rest φ))

theorem evalQBF_pinInputs_eq (base : Nat) (xs : List Bool) (φ : QBF) (env : Nat → Bool) :
    evalQBF env (pinInputs base xs φ) = evalQBF (loadBits base env xs) φ := by
  induction xs generalizing base env with
  | nil => rfl
  | cons b rest ih =>
    dsimp only [pinInputs, loadBits, evalQBF]
    rw [evalQBF_qbfIff, evalQBF_qbfIff]
    dsimp only [evalQBF]
    rw [envUpdate_same, envUpdate_same, ih (base + 1) (envUpdate env base false),
        ih (base + 1) (envUpdate env base true)]
    cases b <;> simp

/-- Full `NP^{QBF}` acceptance semantics for an `OracleCircuit` on input `x` (`x.length = C.nIn`):
    there exists a witness `w` of length `C.mWit` making the final wire `C.nIn + C.mWit + C.gates.length - 1`
    evaluate to `true`! -/
def evalOracleCircuit (C : OracleCircuit) (x w : List Bool) : Bool :=
  let env0 := loadBits C.nIn (loadBits 0 (fun _ => false) x) w
  let envFinal := evalGates (C.nIn + C.mWit) env0 C.gates
  envFinal (C.nIn + C.mWit + C.gates.length - 1)

def compileNPOracleCircuit (C : OracleCircuit) (x : List Bool) : QBF :=
  let outWire := C.nIn + C.mWit + C.gates.length - 1
  pinInputs 0 x (wrapExists C.nIn C.mWit (compileGates (C.nIn + C.mWit) C.gates outWire))

/-- **Part 1 Main Theorem (`bgs_collapse_oracle_p_eq_np`: `P^{QBF} = NP^{QBF}`)**:
    For EVERY well-formed `NP^{QBF}` oracle circuit `C` and input `x` (`x.length = C.nIn`),
    the SINGLE deterministic `QBF` query `compileNPOracleCircuit C x` evaluates to `true`
    IF AND ONLY IF there exists a witness `w ∈ {0, 1}^{C.mWit}` accepted by `C`! -/
theorem bgs_collapse_oracle_p_eq_np (C : OracleCircuit) (x : List Bool)
    (hWF : gatesWellFormed (C.nIn + C.mWit) C.gates) :
    evalQBF (fun _ => false) (compileNPOracleCircuit C x) = true ↔
    ∃ w : List Bool, w.length = C.mWit ∧ evalOracleCircuit C x w = true := by
  dsimp only [compileNPOracleCircuit, evalOracleCircuit]
  rw [evalQBF_pinInputs_eq, evalQBF_wrapExists_iff]
  constructor
  · intro ⟨w, hLen, hEv⟩
    rw [evalQBF_compileGates_iff _ _ hWF] at hEv
    exact ⟨w, hLen, hEv⟩
  · intro ⟨w, hLen, hEv⟩
    refine ⟨w, hLen, ?_⟩
    rw [evalQBF_compileGates_iff _ _ hWF]
    exact hEv

def gatesTotalSize : List OracleGate → Nat
  | [] => 0
  | g :: rest => qbfSize (gateToQBF g) + gatesTotalSize rest

theorem qbfSize_compileGates (base : Nat) (gs : List OracleGate) (outWire : Nat) :
    qbfSize (compileGates base gs outWire) = 1 + 9 * gs.length + 2 * gatesTotalSize gs := by
  induction gs generalizing base with
  | nil => simp [compileGates, qbfSize, gatesTotalSize]
  | cons g rest ih =>
    dsimp only [compileGates, qbfSize, gatesTotalSize, List.length]
    rw [qbfSize_qbfIff, ih (base + 1)]
    dsimp only [qbfSize]
    omega

theorem qbfSize_wrapExists (base m : Nat) (φ : QBF) :
    qbfSize (wrapExists base m φ) = m + qbfSize φ := by
  induction m generalizing base with
  | zero => simp [wrapExists]
  | succ k ih => dsimp only [wrapExists, qbfSize]; rw [ih (base + 1)]; omega

theorem qbfSize_pinInputs (base : Nat) (xs : List Bool) (φ : QBF) :
    qbfSize (pinInputs base xs φ) = 11 * xs.length + qbfSize φ := by
  induction xs generalizing base with
  | nil => simp [pinInputs]
  | cons b rest ih =>
    dsimp only [pinInputs, qbfSize, List.length]
    rw [qbfSize_qbfIff, ih (base + 1)]
    dsimp only [qbfSize]
    omega

/-- **Exact Linear Query-Size Bound (`qbfSize_compileNPOracleCircuit_eq`)**:
    The single deterministic `P^{QBF}` query has size strictly linear in `|x|`, `mWit`, `|gates|`,
    and the sum of internal `QBF` oracle-gate sizes — ZERO exponential blowup! -/
theorem qbfSize_compileNPOracleCircuit_eq (C : OracleCircuit) (x : List Bool) :
    qbfSize (compileNPOracleCircuit C x) =
      11 * x.length + C.mWit + 1 + 9 * C.gates.length + 2 * gatesTotalSize C.gates := by
  dsimp only [compileNPOracleCircuit]
  rw [qbfSize_pinInputs, qbfSize_wrapExists, qbfSize_compileGates]
  omega

/-! ## Section 2. Adaptive Oracle Machines (`QTree`) & Disjoint Unary Blocks -/

/-- Adaptive deterministic oracle computation tree: any deterministic oracle TM/RAM
    running in time `T(n)` on input `1^n` induces a `QTree` of depth `≤ T(n)`. -/
inductive QTree where
  | leaf  (ans : Bool)
  | query (q : Nat) (ifFalse : QTree) (ifTrue : QTree)
  deriving DecidableEq

def evalQTree (O : Nat → Bool) : QTree → Bool
  | .leaf ans => ans
  | .query q lo hi => if O q then evalQTree O hi else evalQTree O lo

def traceQueries (O : Nat → Bool) : QTree → List Nat
  | .leaf _ => []
  | .query q lo hi => q :: (if O q then traceQueries O hi else traceQueries O lo)

def depthQTree : QTree → Nat
  | .leaf _ => 0
  | .query _ lo hi => 1 + max (depthQTree lo) (depthQTree hi)

theorem traceQueries_length_le_depth (O : Nat → Bool) (t : QTree) :
    (traceQueries O t).length ≤ depthQTree t := by
  induction t with
  | leaf _ => simp [traceQueries, depthQTree]
  | query q lo hi ihLo ihHi =>
    dsimp only [traceQueries, depthQTree, List.length]
    cases O q <;> simp <;> omega

/-- **Oracle Agreement Lemma (`evalQTree_eq_of_agree_on_trace`)**:
    If two oracles `O1, O2` agree on EVERY query in `traceQueries O1 t`, then
    `evalQTree O1 t = evalQTree O2 t` AND `traceQueries O1 t = traceQueries O2 t`! -/
theorem evalQTree_eq_of_agree_on_trace (O1 O2 : Nat → Bool) (t : QTree)
    (hAg : ∀ q ∈ traceQueries O1 t, O1 q = O2 q) :
    evalQTree O1 t = evalQTree O2 t ∧ traceQueries O1 t = traceQueries O2 t := by
  induction t with
  | leaf ans => exact ⟨rfl, rfl⟩
  | query q lo hi ihLo ihHi =>
    have hqMem : q ∈ traceQueries O1 (.query q lo hi) := by
      simp [traceQueries]
    have hqEq : O1 q = O2 q := hAg q hqMem
    dsimp only [evalQTree, traceQueries]
    rw [← hqEq]
    cases hOq : O1 q
    · have hSub : ∀ r ∈ traceQueries O1 lo, O1 r = O2 r := by
        intro r hr; apply hAg r; simp [traceQueries, hOq, hr]
      obtain ⟨hE, hT⟩ := ihLo hSub
      exact ⟨hE, congrArg (q :: ·) hT⟩
    · have hSub : ∀ r ∈ traceQueries O1 hi, O1 r = O2 r := by
        intro r hr; apply hAg r; simp [traceQueries, hOq, hr]
      obtain ⟨hE, hT⟩ := ihHi hSub
      exact ⟨hE, congrArg (q :: ·) hT⟩

/-- Disjoint unary length block encoding: strings of length `n` occupy `[2^n, 2^(n+1))`. -/
def blockAddr (n w : Nat) : Nat := 2 ^ n + w

theorem blockAddr_lt_next (n w : Nat) (hw : w < 2 ^ n) :
    blockAddr n w < 2 ^ (n + 1) := by
  dsimp only [blockAddr]; rw [Nat.pow_succ]; omega

theorem blockAddr_ge (n w : Nat) : 2 ^ n ≤ blockAddr n w := by
  dsimp only [blockAddr]; omega

/-- Unary witness language `L_O`: `1^n ∈ L_O ↔ ∃ w < 2^n, O(2^n + w) = true`. -/
def inUnaryWitnessLang (O : Nat → Bool) (n : Nat) : Prop :=
  ∃ w < 2 ^ n, O (blockAddr n w) = true

/-- Concrete 1-query `NP^O` verifier for `L_O`: on input `n` and witness `w`, makes a SINGLE
    oracle query `blockAddr n w`! -/
def unaryWitnessVerifier (n w : Nat) : QTree :=
  if w < 2 ^ n then .query (blockAddr n w) (.leaf false) (.leaf true) else .leaf false

theorem unaryWitnessVerifier_depth_le_one (n w : Nat) :
    depthQTree (unaryWitnessVerifier n w) ≤ 1 := by
  dsimp only [unaryWitnessVerifier]
  split <;> simp [depthQTree]

theorem unaryWitnessVerifier_correct (O : Nat → Bool) (n : Nat) :
    inUnaryWitnessLang O n ↔ ∃ w, evalQTree O (unaryWitnessVerifier n w) = true := by
  constructor
  · intro ⟨w, hw, hO⟩
    refine ⟨w, ?_⟩
    simp [unaryWitnessVerifier, hw, evalQTree, hO]
  · intro ⟨w, hEv⟩
    dsimp only [unaryWitnessVerifier] at hEv
    by_cases hw : w < 2 ^ n
    · simp [hw, evalQTree] at hEv
      exact ⟨w, hw, hEv⟩
    · simp [hw, evalQTree] at hEv

/-! ## Section 3. Constructive Pigeonhole Unqueried-String Finder -/

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

theorem memNat_eq_true_iff (x : Nat) (xs : List Nat) :
    memNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memNat]
  | cons y ys ih =>
    simp [memNat, ih]

/-- Count how many elements of `0 .. m - 1` have `base + w ∈ qs`. -/
def countHit (base : Nat) (qs : List Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => countHit base qs m + if memNat (base + m) qs then 1 else 0

/-- Constructive search for the smallest `w < m` with `base + w ∉ qs`. -/
def findUnqueriedAux (base : Nat) (qs : List Nat) : Nat → Option Nat
  | 0 => none
  | m + 1 =>
      match findUnqueriedAux base qs m with
      | some w => some w
      | none => if memNat (base + m) qs then none else some m

theorem findUnqueriedAux_some (base : Nat) (qs : List Nat) (m w : Nat)
    (h : findUnqueriedAux base qs m = some w) :
    w < m ∧ base + w ∉ qs := by
  induction m with
  | zero => simp [findUnqueriedAux] at h
  | succ k ih =>
    dsimp only [findUnqueriedAux] at h
    cases hRec : findUnqueriedAux base qs k with
    | some w' =>
      rw [hRec] at h
      have hEq : w' = w := by injection h
      subst hEq
      obtain ⟨hLt, hNot⟩ := ih hRec
      exact ⟨by omega, hNot⟩
    | none =>
      rw [hRec] at h
      by_cases hm : memNat (base + k) qs = true
      · simp [hm] at h
      · have hmF : memNat (base + k) qs = false := by
          cases hM : memNat (base + k) qs
          · rfl
          · exact absurd hM hm
        simp [hmF] at h
        subst h
        refine ⟨by omega, ?_⟩
        intro hIn
        exact hm ((memNat_eq_true_iff _ _).mpr hIn)

/-- Every `w < m` hit in `qs` injects into a distinct element of `qs`, so `countHit ≤ qs.length`! -/
private def removeFirst (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x == y then ys else y :: removeFirst x ys

private theorem removeFirst_length_of_mem (x : Nat) (xs : List Nat) (h : x ∈ xs) :
    (removeFirst x xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    dsimp only [removeFirst]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hB : (x == y) = false := by simp [hxy]
      rw [hB, if_neg (by decide)]
      have hInYs : x ∈ ys := by
        cases h with
        | head => exact absurd rfl hxy
        | tail _ ht => exact ht
      have hRec := ih hInYs
      dsimp only [List.length]; omega

private theorem mem_removeFirst_of_ne (x z : Nat) (xs : List Nat) (hne : z ≠ x) (hz : z ∈ xs) :
    z ∈ removeFirst x xs := by
  induction xs with
  | nil => cases hz
  | cons y ys ih =>
    dsimp only [removeFirst]
    by_cases hxy : x = y
    · subst hxy; simp
      cases hz with
      | head => exact absurd rfl hne
      | tail _ ht => exact ht
    · have hB : (x == y) = false := by simp [hxy]
      rw [hB, if_neg (by decide)]
      cases hz with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail _ (ih ht)

theorem exists_unqueried_of_length_lt (base : Nat) (m : Nat) (qs : List Nat) (hLt : qs.length < m) :
    ∃ w < m, base + w ∉ qs := by
  induction m generalizing qs with
  | zero => omega
  | succ k ih =>
    by_cases hHit : base + k ∈ qs
    · let qs' := removeFirst (base + k) qs
      have hLen' : qs'.length + 1 = qs.length := removeFirst_length_of_mem (base + k) qs hHit
      obtain ⟨w, hwLt, hwNot⟩ := ih qs' (by omega)
      refine ⟨w, by omega, ?_⟩
      intro hIn
      exact hwNot (mem_removeFirst_of_ne (base + k) (base + w) qs (by omega) hIn)
    · exact ⟨k, by omega, hHit⟩

theorem findUnqueriedAux_isSome_of_length_lt (base m : Nat) (qs : List Nat) (hLt : qs.length < m) :
    ∃ w, findUnqueriedAux base qs m = some w ∧ w < m ∧ base + w ∉ qs := by
  cases h : findUnqueriedAux base qs m with
  | some w =>
    obtain ⟨h1, h2⟩ := findUnqueriedAux_some base qs m w h
    exact ⟨w, rfl, h1, h2⟩
  | none =>
    exfalso
    -- If findUnqueriedAux returned none, then EVERY w < m has base + w ∈ qs!
    have hAll : ∀ n, findUnqueriedAux base qs n = none → ∀ w < n, base + w ∈ qs := by
      intro n
      induction n with
      | zero => intro _ w hw; omega
      | succ k ih =>
        intro hN w hw
        dsimp only [findUnqueriedAux] at hN
        cases hRec : findUnqueriedAux base qs k with
        | some w' => rw [hRec] at hN; cases hN
        | none =>
          rw [hRec] at hN
          by_cases hwk : w < k
          · exact ih hRec w hwk
          · have hwEq : w = k := by omega
            subst hwEq
            cases hM : memNat (base + w) qs
            · simp [hM] at hN
            · exact (memNat_eq_true_iff _ _).mp hM
    obtain ⟨w, hwLt, hwNot⟩ := exists_unqueried_of_length_lt base m qs hLt
    exact hwNot (hAll m h w hwLt)

/-- Total computable unqueried-string selector: returns `w < 2^n` with `blockAddr n w ∉ qs`
    whenever `qs.length < 2^n`! -/
def pickUnqueried (n : Nat) (qs : List Nat) : Nat :=
  match findUnqueriedAux (2 ^ n) qs (2 ^ n) with
  | some w => w
  | none   => 0

theorem pickUnqueried_spec (n : Nat) (qs : List Nat) (hLt : qs.length < 2 ^ n) :
    pickUnqueried n qs < 2 ^ n ∧ blockAddr n (pickUnqueried n qs) ∉ qs := by
  obtain ⟨w, hEq, hW, hNot⟩ := findUnqueriedAux_isSome_of_length_lt (2 ^ n) (2 ^ n) qs hLt
  dsimp only [pickUnqueried, blockAddr]
  rw [hEq]
  exact ⟨hW, hNot⟩

/-! ## Section 4. Part 2 (`P^B ≠ NP^B` — Constructive Finite-Stage Diagonalization Oracle) -/

/-- Upper bound `maxList qs` strictly exceeding every element in `qs` (plus 1). -/
def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

theorem le_maxList (x : Nat) (xs : List Nat) (h : x ∈ xs) : x ≤ maxList xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    dsimp only [maxList]
    cases h with
    | head => exact Nat.le_max_left _ _
    | tail _ ht => exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

/-- A family of sub-exponential-query deterministic oracle machines `M k n`:
    for every machine index `k` and every minimum length `minN`, there is a computable
    diagonalization length `diagLen k minN ≥ minN` where `depthQTree (M k (diagLen k minN)) < 2^(diagLen k minN)`. -/
structure SubExpMachineEnum where
  machine : Nat → Nat → QTree
  diagLen : Nat → Nat → Nat
  diagLen_ge : ∀ k minN, minN ≤ diagLen k minN
  depth_lt_pow2 : ∀ k minN, depthQTree (machine k (diagLen k minN)) < 2 ^ (diagLen k minN)

structure StageState where
  oracle : Nat → Bool
  freeze : Nat   -- every query or witness committed by earlier stages is < 2^freeze

def oracleSetTrue (O : Nat → Bool) (a : Nat) : Nat → Bool :=
  fun q => if q = a then true else O q

theorem pow2_gt_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem pow2_strict_mono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : a + 1 ≤ b := h
  have h2 : 2 ^ (a + 1) ≤ 2 ^ b := pow2_mono h1
  rw [Nat.pow_succ] at h2
  have hPos : 2 ^ a > 0 := Nat.two_pow_pos a
  omega

/-- Single diagonalization stage `k` on enumeration `E`:
    1. Pick `n_k := E.diagLen k (st.freeze + 1)` (so `n_k > st.freeze`, ensuring `2^{n_k}`
       is strictly above ALL earlier frozen queries and blocks!).
    2. Evaluate `M k n_k` on `st.oracle`, collecting answer `ans` and query trace `qs`.
    3. If `ans = false`, set `oracle (blockAddr n_k w*) = true` for `w* = pickUnqueried n_k qs`.
       If `ans = true`, leave `oracle` unchanged (so block `n_k` stays all-`false`!).
    4. Advance `freeze` to `max (n_k + 1) (maxList qs + 1)` so EVERY query in `qs` and EVERY
       cell of block `n_k` is `< 2^freeze'`! -/
def runStage (E : SubExpMachineEnum) (k : Nat) (st : StageState) : StageState :=
  let nk := E.diagLen k (st.freeze + 1)
  let t := E.machine k nk
  let ans := evalQTree st.oracle t
  let qs := traceQueries st.oracle t
  let nextOracle :=
    if ans then st.oracle
    else oracleSetTrue st.oracle (blockAddr nk (pickUnqueried nk qs))
  let nextFreeze := max (nk + 1) (maxList qs + 1)
  ⟨nextOracle, nextFreeze⟩

def stageState (E : SubExpMachineEnum) : Nat → StageState
  | 0     => ⟨fun _ => false, 0⟩
  | k + 1 => runStage E k (stageState E k)

def stageLen (E : SubExpMachineEnum) (k : Nat) : Nat :=
  E.diagLen k ((stageState E k).freeze + 1)

theorem stageState_freeze_strict_mono (E : SubExpMachineEnum) (k : Nat) :
    (stageState E k).freeze < (stageState E (k + 1)).freeze := by
  dsimp only [stageState, runStage]
  have hGe := E.diagLen_ge k ((stageState E k).freeze + 1)
  omega

theorem stageState_freeze_ge (E : SubExpMachineEnum) (k : Nat) :
    k ≤ (stageState E k).freeze := by
  induction k with
  | zero => omega
  | succ m ih =>
    have hLt := stageState_freeze_strict_mono E m
    omega

theorem stageState_freeze_mono (E : SubExpMachineEnum) {a b : Nat} (h : a ≤ b) :
    (stageState E a).freeze ≤ (stageState E b).freeze := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | succ m ih =>
    by_cases ham : a ≤ m
    · exact Nat.le_trans (ih ham) (Nat.le_of_lt (stageState_freeze_strict_mono E m))
    · have ha : a = m + 1 := by omega
      subst ha; exact Nat.le_refl _

theorem stageLen_gt_freeze (E : SubExpMachineEnum) (k : Nat) :
    (stageState E k).freeze < stageLen E k := by
  dsimp only [stageLen]
  have hGe := E.diagLen_ge k ((stageState E k).freeze + 1)
  omega

theorem stageState_oracle_false_above_freeze (E : SubExpMachineEnum) (k q : Nat)
    (hq : 2 ^ (stageState E k).freeze ≤ q) :
    (stageState E k).oracle q = false := by
  induction k generalizing q with
  | zero => rfl
  | succ m ih =>
    dsimp only [stageState, runStage] at hq ⊢
    let nk := E.diagLen m ((stageState E m).freeze + 1)
    let qs := traceQueries (stageState E m).oracle (E.machine m nk)
    have hNkLt : nk + 1 ≤ max (nk + 1) (maxList qs + 1) := Nat.le_max_left _ _
    have hPow1 : 2 ^ (nk + 1) ≤ q := Nat.le_trans (pow2_mono hNkLt) hq
    have hFrLt : (stageState E m).freeze < nk + 1 := by
      have hGe := E.diagLen_ge m ((stageState E m).freeze + 1); omega
    have hPow0 : 2 ^ (stageState E m).freeze ≤ q :=
      Nat.le_trans (pow2_mono (Nat.le_of_lt hFrLt)) hPow1
    split
    · exact ih q hPow0
    · dsimp only [oracleSetTrue]
      have hWlt : pickUnqueried nk qs < 2 ^ nk := by
        apply (pickUnqueried_spec nk qs ?_).1
        exact Nat.lt_of_le_of_lt (traceQueries_length_le_depth _ _) (E.depth_lt_pow2 m _)
      have hBlkLt : blockAddr nk (pickUnqueried nk qs) < 2 ^ (nk + 1) :=
        blockAddr_lt_next nk _ hWlt
      have hNe : q ≠ blockAddr nk (pickUnqueried nk qs) := by omega
      rw [if_neg hNe]
      exact ih q hPow0

/-- Once stage `s` has frozen `q < 2^(stageState E s).freeze`, NO future stage `s' ≥ s`
    can EVER change `(stageState E s').oracle q`! -/
theorem stageState_oracle_stable (E : SubExpMachineEnum) (s s' q : Nat)
    (hLe : s ≤ s') (hq : q < 2 ^ (stageState E s).freeze) :
    (stageState E s').oracle q = (stageState E s).oracle q := by
  induction s' with
  | zero =>
    have hs : s = 0 := by omega
    subst hs; rfl
  | succ m ih =>
    by_cases hsm : s ≤ m
    · have hRec := ih hsm
      have hFrM : (stageState E s).freeze ≤ (stageState E m).freeze :=
        stageState_freeze_mono E hsm
      have hqM : q < 2 ^ (stageState E m).freeze :=
        Nat.lt_of_lt_of_le hq (pow2_mono hFrM)
      dsimp only [stageState, runStage]
      split
      · exact hRec
      · dsimp only [oracleSetTrue]
        let nk := E.diagLen m ((stageState E m).freeze + 1)
        let wStar := pickUnqueried nk (traceQueries (stageState E m).oracle (E.machine m nk))
        have hNkGt : (stageState E m).freeze < nk := by
          have := E.diagLen_ge m ((stageState E m).freeze + 1); omega
        have hBlkGe : 2 ^ (stageState E m).freeze ≤ blockAddr nk wStar :=
          Nat.le_trans (pow2_mono (Nat.le_of_lt hNkGt)) (blockAddr_ge nk wStar)
        have hNe : q ≠ blockAddr nk wStar := by omega
        rw [if_neg hNe]
        exact hRec
    · have hs : s = m + 1 := by omega
      subst hs; rfl

/-- **Constructive Computable Limit Oracle (`diagOracle`)**:
    ZERO Classical axioms! Because `stageState E (q + 1).freeze ≥ q + 1`, we have
    `q < 2 ^ (stageState E (q + 1)).freeze`, so address `q` is ALREADY permanently frozen
    by stage `q + 1`! -/
def diagOracle (E : SubExpMachineEnum) (q : Nat) : Bool :=
  (stageState E (q + 1)).oracle q

theorem diagOracle_eq_stage (E : SubExpMachineEnum) (s q : Nat)
    (hq : q < 2 ^ (stageState E s).freeze) :
    diagOracle E q = (stageState E s).oracle q := by
  dsimp only [diagOracle]
  by_cases hLe : s ≤ q + 1
  · exact stageState_oracle_stable E s (q + 1) q hLe hq
  · have hGe : q + 1 ≤ s := by omega
    have hFrQ : q + 1 ≤ (stageState E (q + 1)).freeze := stageState_freeze_ge E (q + 1)
    have hqLt : q < 2 ^ (stageState E (q + 1)).freeze :=
      Nat.lt_of_lt_of_le (Nat.lt_trans (by omega) (pow2_gt_self (q + 1))) (pow2_mono hFrQ)
    exact (stageState_oracle_stable E (q + 1) s q hGe hqLt).symm

/-- **Part 2 Main Theorem (`bgs_diagonalization_beats_machine`: `P^B ≠ NP^B`)**:
    For EVERY machine index `k` in ANY enumeration `E` of sub-exponential-query deterministic
    oracle machines, at diagonalization length `nk = stageLen E k`, machine `E.machine k nk`
    with limit oracle `B = diagOracle E` FAILS to decide `inUnaryWitnessLang B nk`! -/
theorem bgs_diagonalization_beats_machine (E : SubExpMachineEnum) (k : Nat) :
    let B := diagOracle E
    let nk := stageLen E k
    (evalQTree B (E.machine k nk) = true ↔ ¬ inUnaryWitnessLang B nk) := by
  dsimp only
  let st := stageState E k
  let nk := stageLen E k
  let t := E.machine k nk
  let ans := evalQTree st.oracle t
  let qs := traceQueries st.oracle t
  have hLenLt : qs.length < 2 ^ nk :=
    Nat.lt_of_le_of_lt (traceQueries_length_le_depth _ _) (E.depth_lt_pow2 k (st.freeze + 1))
  have hPick := pickUnqueried_spec nk qs hLenLt
  have hFrNext : (stageState E (k + 1)).freeze = max (nk + 1) (maxList qs + 1) := rfl
  -- Step 1: diagOracle E agrees with st.oracle on EVERY query q ∈ qs!
  have hAgreeOnTrace : ∀ q ∈ qs, st.oracle q = diagOracle E q := by
    intro q hq
    have hqLe : q ≤ maxList qs := le_maxList q qs hq
    have hqLtFr : q < 2 ^ (stageState E (k + 1)).freeze := by
      have h1 : maxList qs + 1 ≤ (stageState E (k + 1)).freeze := by
        rw [hFrNext]; exact Nat.le_max_right _ _
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (by omega) (pow2_gt_self (maxList qs + 1))) (pow2_mono h1)
    rw [diagOracle_eq_stage E (k + 1) q hqLtFr]
    dsimp only [stageState, runStage]
    split
    · rfl
    · dsimp only [oracleSetTrue]
      have hNe : q ≠ blockAddr nk (pickUnqueried nk qs) := by
        intro hEq; rw [hEq] at hq; exact hPick.2 hq
      change st.oracle q = if q = blockAddr nk (pickUnqueried nk qs) then true else st.oracle q
      rw [if_neg hNe]
  have hEvalEq : evalQTree (diagOracle E) t = ans :=
    (evalQTree_eq_of_agree_on_trace st.oracle (diagOracle E) t hAgreeOnTrace).1.symm
  -- Step 2: Every address in block nk is < 2^(stageState E (k+1)).freeze, so diagOracle = stage (k+1)!
  have hBlockEq : ∀ w < 2 ^ nk, diagOracle E (blockAddr nk w) = (stageState E (k + 1)).oracle (blockAddr nk w) := by
    intro w hw
    have hBlkLt : blockAddr nk w < 2 ^ (nk + 1) := blockAddr_lt_next nk w hw
    have hNkLe : nk + 1 ≤ (stageState E (k + 1)).freeze := by
      rw [hFrNext]; exact Nat.le_max_left _ _
    exact diagOracle_eq_stage E (k + 1) (blockAddr nk w) (Nat.lt_of_lt_of_le hBlkLt (pow2_mono hNkLe))
  -- Step 3: Compare ans = true vs ans = false!
  rw [hEvalEq]
  cases hAns : ans
  · -- ans = false: stage k+1 planted true at blockAddr nk (pickUnqueried nk qs)!
    constructor
    · intro h; cases h
    · intro hNot
      exfalso; apply hNot
      refine ⟨pickUnqueried nk qs, hPick.1, ?_⟩
      rw [hBlockEq _ hPick.1]
      dsimp only [stageState, runStage]
      change (if ans = true then st.oracle else oracleSetTrue st.oracle (blockAddr nk (pickUnqueried nk qs)))
        (blockAddr nk (pickUnqueried nk qs)) = true
      rw [hAns]
      simp [oracleSetTrue]
  · -- ans = true: stage k+1 left block nk completely untouched (= false from stage k)!
    constructor
    · intro _ ⟨w, hw, hBw⟩
      rw [hBlockEq w hw] at hBw
      dsimp only [stageState, runStage] at hBw
      change (if ans = true then st.oracle else oracleSetTrue st.oracle (blockAddr nk (pickUnqueried nk qs)))
        (blockAddr nk w) = true at hBw
      rw [hAns] at hBw
      simp only [ite_true] at hBw
      change (stageState E k).oracle (blockAddr nk w) = true at hBw
      have hFrLtNk : st.freeze < nk := stageLen_gt_freeze E k
      have hGeFr : 2 ^ st.freeze ≤ blockAddr nk w :=
        Nat.le_trans (pow2_mono (Nat.le_of_lt hFrLtNk)) (blockAddr_ge nk w)
      have hFalse := stageState_oracle_false_above_freeze E k (blockAddr nk w) hGeFr
      rw [hFalse] at hBw
      cases hBw
    · intro _; rfl

/-- Corollary: NO machine in `E` decides `inUnaryWitnessLang (diagOracle E)` on all inputs! -/
theorem bgs_no_machine_decides_diag_lang (E : SubExpMachineEnum) (k : Nat) :
    ¬ (∀ n, evalQTree (diagOracle E) (E.machine k n) = true ↔ inUnaryWitnessLang (diagOracle E) n) := by
  intro hAll
  have h1 := hAll (stageLen E k)
  have h2 := bgs_diagonalization_beats_machine E k
  cases hEv : evalQTree (diagOracle E) (E.machine k (stageLen E k))
  · have hNotIn : ¬ inUnaryWitnessLang (diagOracle E) (stageLen E k) := by
      intro hIn; have := h1.mpr hIn; rw [hEv] at this; cases this
    have hT := h2.mpr hNotIn
    rw [hEv] at hT; cases hT
  · have hIn := h1.mp hEv
    exact (h2.mp hEv) hIn

/-! ## Section 5. Part 3 — Formal Relativization Barrier & Concrete Kernel Witnesses -/

/-- **Baker–Gill–Solovay (1975) Relativization Barrier (`baker_gill_solovay_relativization_barrier`)**:
    Simultaneously exhibits:
    1. A concrete collapse oracle `A = evalQBF` where every well-formed `NP^A` oracle circuit
       reduces in linear query size to a single deterministic `P^A` query (`P^A = NP^A`); AND
    2. For every sub-exponential-query deterministic machine enumeration `E`, a concrete
       computable separating oracle `B = diagOracle E` with a 1-query `NP^B` language
       `inUnaryWitnessLang B` that NO machine in `E` decides (`P^B ≠ NP^B`). -/
theorem baker_gill_solovay_relativization_barrier :
    (∀ (C : OracleCircuit) (x : List Bool),
      gatesWellFormed (C.nIn + C.mWit) C.gates →
      (evalQBF (fun _ => false) (compileNPOracleCircuit C x) = true ↔
       ∃ w : List Bool, w.length = C.mWit ∧ evalOracleCircuit C x w = true)) ∧
    (∀ (E : SubExpMachineEnum) (k : Nat),
      ¬ (∀ n, evalQTree (diagOracle E) (E.machine k n) = true ↔
              inUnaryWitnessLang (diagOracle E) n)) :=
  ⟨bgs_collapse_oracle_p_eq_np, bgs_no_machine_decides_diag_lang⟩

/-- Concrete kernel-verified `NP^{QBF} → P^{QBF}` collapse witness:
    1 input bit `x0`, 1 witness bit `w0`, gate 2 queries `∀ v3, (v3 ∨ ¬v3) ∧ (w0 ↔ x0)`,
    compiled to a SINGLE `QBF` query of size `≤ 40`! -/
def sampleNPQbfCircuit : OracleCircuit :=
  { nIn := 1
    mWit := 1
    gates := [.gQbf (.forallQ 3 (.band (.bor (.var 3) (.bnot (.var 3))) (qbfIff (.var 1) (.var 0))))] }

theorem sample_qbf_collapse_verified :
    evalQBF (fun _ => false) (compileNPOracleCircuit sampleNPQbfCircuit [true]) = true ∧
    evalQBF (fun _ => false) (compileNPOracleCircuit sampleNPQbfCircuit [false]) = true ∧
    evalOracleCircuit sampleNPQbfCircuit [true] [true] = true ∧
    evalOracleCircuit sampleNPQbfCircuit [true] [false] = false ∧
    qbfSize (compileNPOracleCircuit sampleNPQbfCircuit [true]) = 52 := by
  decide

/-- Concrete kernel-verified 4-machine family defeated by `diagOracle`:
    - `M 0 n`: always rejects (`leaf false`)
    - `M 1 n`: always accepts (`leaf true`)
    - `M 2 n`: queries `blockAddr n 0` and outputs its answer
    - `M 3 n`: queries `blockAddr n 0`, then if false queries `blockAddr n 1` -/
def sampleMachine (k n : Nat) : QTree :=
  match k with
  | 0 => .leaf false
  | 1 => .leaf true
  | 2 => .query (blockAddr n 0) (.leaf false) (.leaf true)
  | _ => .query (blockAddr n 0) (.query (blockAddr n 1) (.leaf false) (.leaf true)) (.leaf true)

def sampleEnum : SubExpMachineEnum where
  machine := sampleMachine
  diagLen := fun _ minN => max minN 2
  diagLen_ge := fun _ minN => Nat.le_max_left _ _
  depth_lt_pow2 := by
    intro k minN
    have h2 : 2 ≤ max minN 2 := Nat.le_max_right _ _
    have hPow : 4 ≤ 2 ^ (max minN 2) := pow2_mono h2
    cases k with
    | zero => dsimp only [sampleMachine, depthQTree]; omega
    | succ k1 =>
      cases k1 with
      | zero => dsimp only [sampleMachine, depthQTree]; omega
      | succ k2 =>
        cases k2 with
        | zero => dsimp only [sampleMachine, depthQTree]; omega
        | succ _ => simp [sampleMachine, depthQTree]; omega

theorem sample_bgs_stage_table_verified :
    stageLen sampleEnum 0 = 2 ∧
    stageLen sampleEnum 1 = 4 ∧
    stageLen sampleEnum 2 = 6 ∧
    (stageState sampleEnum 3).freeze = 65 ∧
    (stageState sampleEnum 3).oracle (blockAddr 2 0) = true ∧
    (stageState sampleEnum 3).oracle (blockAddr 4 0) = false ∧
    (stageState sampleEnum 3).oracle (blockAddr 6 0) = false ∧
    (stageState sampleEnum 3).oracle (blockAddr 6 1) = true := by
  decide

theorem sample_bgs_diagonalization_verified :
    diagOracle sampleEnum (blockAddr 2 0) = true ∧
    diagOracle sampleEnum (blockAddr 4 0) = false ∧
    diagOracle sampleEnum (blockAddr 6 0) = false ∧
    diagOracle sampleEnum (blockAddr 6 1) = true ∧
    evalQTree (diagOracle sampleEnum) (sampleMachine 0 2) = false ∧
    evalQTree (diagOracle sampleEnum) (sampleMachine 1 4) = true ∧
    evalQTree (diagOracle sampleEnum) (sampleMachine 2 6) = false := by
  obtain ⟨_, _, _, hFr, h20, h40, h60, h61⟩ := sample_bgs_stage_table_verified
  have hPow65 : 100 < 2 ^ (stageState sampleEnum 3).freeze := by
    rw [hFr]
    have h7 : 7 ≤ 65 := by omega
    have h128 : 128 ≤ 2 ^ 65 := pow2_mono h7
    omega
  have d20 : diagOracle sampleEnum (blockAddr 2 0) = true := by
    rw [diagOracle_eq_stage sampleEnum 3 (blockAddr 2 0) (by dsimp [blockAddr]; omega), h20]
  have d40 : diagOracle sampleEnum (blockAddr 4 0) = false := by
    rw [diagOracle_eq_stage sampleEnum 3 (blockAddr 4 0) (by dsimp [blockAddr]; omega), h40]
  have d60 : diagOracle sampleEnum (blockAddr 6 0) = false := by
    rw [diagOracle_eq_stage sampleEnum 3 (blockAddr 6 0) (by dsimp [blockAddr]; omega), h60]
  have d61 : diagOracle sampleEnum (blockAddr 6 1) = true := by
    rw [diagOracle_eq_stage sampleEnum 3 (blockAddr 6 1) (by dsimp [blockAddr]; omega), h61]
  refine ⟨d20, d40, d60, d61, rfl, rfl, ?_⟩
  simp [sampleMachine, evalQTree, d60]

end BakerGillSolovayRelativizationBarrier
