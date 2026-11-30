/-!
# Cook–Levin Theorem: Linear Tseitin `Circuit-SAT ≤_p 3-SAT` and Quadratic 1-Tape NTM Tableau Compilation to `3-SAT`

This file provides a **100% constructive, zero-Mathlib, zero-axiom** Lean 4.19.0 proof
of both pillars of the Cook–Levin NP-completeness theorem for `3-SAT`:

1. **Part 1 — Linear-Size Tseitin Transformation (`Circuit-SAT ≤_p 3-SAT`):**
   - General Boolean DAG circuits `Circ` over `{const, not, and, or, xor}` gates.
   - `tseitin3Sat n gates outWire` compiles any well-formed `g`-gate circuit into a
     `3-CNF` formula (`Is3CNF`, every clause has width `≤ 3`) with at most `4 * g + 1`
     clauses (`tseitin3Sat_clause_bound`).
   - Proves exact bidirectional equisatisfiability (`tseitin3Sat_equisatisfiable`) with
     constructive witness maps in both directions (`wireAssign` forward, restriction backward).

2. **Part 2 — Linear-Gate Shared-Wire `exactlyOne` & Circuit Builder (`CB`):**
   - Constructive DAG builder `CB` preserving all earlier wire semantics (`evalWire_prefix`).
   - Linear-size `addExactlyOne` (`≤ 4 * m + 2` gates, NO exponential blowup!) checking
     that exactly one wire in a list `ws` is `true` (`evalWire_addExactlyOne_iff`).
   - Formula AST `BExpr` + `compileBExpr` for clean local transition/frame constraints.

3. **Part 3 — Bounded-Time 1-Tape Nondeterministic Turing Machine (`NTM`) & Quadratic Cook–Levin Compilation (`NTIME(T) ≤_p Circuit-SAT ≤_p 3-SAT`):**
   - Explicit 1-tape NTM operational semantics `NTMStep` and `NTMAcceptsIn M x T`.
   - `cookLevinCB M x T` builds a well-formed Boolean circuit of size strictly quadratic in `T`,
     `O((T + 1)^2)` for any fixed machine `(Q, A)`, verifying the complete `(T + 1) × (T + 1)`
     computation tableau (one-hot symbol/head/state, initial config, accepting config, frame
     invariance, and local head transitions).
   - Composing with Part 1 yields `cookLevin3Sat M x T`:
     * `cookLevin3Sat_is3CNF`: every clause has width `≤ 3`.
     * `cookLevin3Sat_quadratic_size`: explicit `O((T + 1)^2)` clause upper bound.
     * **`cook_levin_ntm_to_3sat`**:
       `NTMAcceptsIn M x T ↔ ∃ α : Nat → Bool, evalCNF α (cookLevin3Sat M x T) = true`!
   - Concrete kernel-verified NTM witness (`sampleNTM_accepts_3sat_sat` and
     `sampleNTM_rejects_3sat_unsat`).

All proofs use core Lean 4.19.0 only (no Mathlib, no Classical axioms, zero `sorry`, zero `admit`).
-/

namespace CookLevinCircuitTo3Sat

/-! ==========================================================================
    SECTION 1: 3-CNF FORMULAS AND GENERAL BOOLEAN DAG CIRCUITS (TSEITIN)
    ========================================================================== -/

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause

def evalLit (α : Nat → Bool) (l : Lit) : Bool :=
  if l.2 then α l.1 else !(α l.1)

def evalClause (α : Nat → Bool) (c : Clause) : Bool :=
  c.any (evalLit α)

def evalCNF (α : Nat → Bool) (F : CNF) : Bool :=
  F.all (evalClause α)

def Is3CNF (F : CNF) : Prop :=
  ∀ c ∈ F, c.length ≤ 3

theorem evalCNF_append (α : Nat → Bool) (F1 F2 : CNF) :
    evalCNF α (F1 ++ F2) = (evalCNF α F1 && evalCNF α F2) := by
  simp [evalCNF, List.all_append]

theorem is3CNF_append {F1 F2 : CNF} (h1 : Is3CNF F1) (h2 : Is3CNF F2) :
    Is3CNF (F1 ++ F2) := by
  intro c hc
  rcases List.mem_append.mp hc with hm1 | hm2
  · exact h1 c hm1
  · exact h2 c hm2

inductive Gate where
  | const (b : Bool)
  | not   (i : Nat)
  | and   (i j : Nat)
  | or    (i j : Nat)
  | xor   (i j : Nat)
  deriving Repr, DecidableEq

/-- Well-formedness of a gate at wire index `bound`: all input wire indices are `< bound`. -/
def WFGate (bound : Nat) : Gate → Prop
  | Gate.const _ => True
  | Gate.not i   => i < bound
  | Gate.and i j => i < bound ∧ j < bound
  | Gate.or i j  => i < bound ∧ j < bound
  | Gate.xor i j => i < bound ∧ j < bound

theorem wfGate_mono {b1 b2 : Nat} (hle : b1 ≤ b2) {g : Gate} (h : WFGate b1 g) :
    WFGate b2 g := by
  cases g with
  | const _ => trivial
  | not i => exact Nat.lt_of_lt_of_le h hle
  | and i j => exact ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2 hle⟩
  | or i j => exact ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2 hle⟩
  | xor i j => exact ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2 hle⟩

def evalGateFn (α : Nat → Bool) : Gate → Bool
  | Gate.const b => b
  | Gate.not i   => !(α i)
  | Gate.and i j => α i && α j
  | Gate.or i j  => α i || α j
  | Gate.xor i j => xor (α i) (α j)

theorem evalGateFn_congr (bound : Nat) (g : Gate) (hwf : WFGate bound g)
    (α β : Nat → Bool) (h : ∀ w < bound, α w = β w) :
    evalGateFn α g = evalGateFn β g := by
  cases g with
  | const _ => rfl
  | not i => simp only [evalGateFn, h i hwf]
  | and i j => simp only [evalGateFn, h i hwf.1, h j hwf.2]
  | or i j => simp only [evalGateFn, h i hwf.1, h j hwf.2]
  | xor i j => simp only [evalGateFn, h i hwf.1, h j hwf.2]

/-- Tseitin 3-CNF encoding of `α w ↔ evalGateFn α g` (at most 4 clauses, each of width `≤ 3`). -/
def gateClauses (w : Nat) : Gate → CNF
  | Gate.const true  => [[(w, true)]]
  | Gate.const false => [[(w, false)]]
  | Gate.not i       => [[(w, false), (i, false)], [(w, true), (i, true)]]
  | Gate.and i j     => [[(w, false), (i, true)], [(w, false), (j, true)],
                         [(w, true), (i, false), (j, false)]]
  | Gate.or i j      => [[(w, true), (i, false)], [(w, true), (j, false)],
                         [(w, false), (i, true), (j, true)]]
  | Gate.xor i j     => [[(w, false), (i, true), (j, true)],
                         [(w, false), (i, false), (j, false)],
                         [(w, true), (i, false), (j, true)],
                         [(w, true), (i, true), (j, false)]]

theorem gateClauses_is3CNF (w : Nat) (g : Gate) : Is3CNF (gateClauses w g) := by
  cases g with
  | const b => cases b <;> (intro c hc; simp [gateClauses] at hc; subst hc; simp)
  | not i => intro c hc; simp [gateClauses] at hc; rcases hc with rfl | rfl <;> simp
  | and i j => intro c hc; simp [gateClauses] at hc; rcases hc with rfl | rfl | rfl <;> simp
  | or i j => intro c hc; simp [gateClauses] at hc; rcases hc with rfl | rfl | rfl <;> simp
  | xor i j => intro c hc; simp [gateClauses] at hc; rcases hc with rfl | rfl | rfl | rfl <;> simp

theorem gateClauses_length_le (w : Nat) (g : Gate) : (gateClauses w g).length ≤ 4 := by
  cases g with
  | const b => cases b <;> simp [gateClauses]
  | not _ => simp [gateClauses]
  | and _ _ => simp [gateClauses]
  | or _ _ => simp [gateClauses]
  | xor _ _ => simp [gateClauses]

theorem evalCNF_gateClauses_iff (α : Nat → Bool) (w : Nat) (g : Gate) :
    evalCNF α (gateClauses w g) = true ↔ α w = evalGateFn α g := by
  cases g with
  | const b =>
    cases b <;> cases hw : α w <;> simp [gateClauses, evalCNF, evalClause, evalLit, evalGateFn, hw]
  | not i =>
    cases hw : α w <;> cases hi : α i <;> simp [gateClauses, evalCNF, evalClause, evalLit, evalGateFn, hw, hi]
  | and i j =>
    cases hw : α w <;> cases hi : α i <;> cases hj : α j <;>
      simp [gateClauses, evalCNF, evalClause, evalLit, evalGateFn, hw, hi, hj]
  | or i j =>
    cases hw : α w <;> cases hi : α i <;> cases hj : α j <;>
      simp [gateClauses, evalCNF, evalClause, evalLit, evalGateFn, hw, hi, hj]
  | xor i j =>
    cases hw : α w <;> cases hi : α i <;> cases hj : α j <;>
      simp [gateClauses, evalCNF, evalClause, evalLit, evalGateFn, hw, hi, hj]

/-- Well-formedness of a gate list starting at wire index `start`. -/
def WFGates : Nat → List Gate → Prop
  | _, [] => True
  | start, g :: rest => WFGate start g ∧ WFGates (start + 1) rest

theorem wfGates_append : ∀ (start : Nat) (g1 g2 : List Gate),
    WFGates start g1 → WFGates (start + g1.length) g2 → WFGates start (g1 ++ g2) := by
  intro start g1
  induction g1 generalizing start with
  | nil => intro g2 _ h2; simpa using h2
  | cons g rest ih =>
    intro g2 h1 h2
    simp only [List.cons_append, WFGates]
    refine ⟨h1.1, ih (start + 1) g2 h1.2 ?_⟩
    have heq : start + 1 + rest.length = start + (g :: rest).length := by simp; omega
    rw [heq]; exact h2

/-- Forward deterministic wire evaluation: computes the full wire assignment `Nat → Bool`
    starting from `α` (preserving all wires `< start` and assigning `start + k` to gate `k`). -/
def wireAssignFrom : Nat → List Gate → (Nat → Bool) → (Nat → Bool)
  | _, [], α => α
  | start, g :: rest, α =>
    let val := evalGateFn α g
    wireAssignFrom (start + 1) rest (fun w => if w = start then val else α w)

def wireAssign (n : Nat) (gates : List Gate) (inp : Nat → Bool) : Nat → Bool :=
  wireAssignFrom n gates inp

theorem wireAssignFrom_lt : ∀ (start : Nat) (gates : List Gate) (α : Nat → Bool) (w : Nat),
    w < start → wireAssignFrom start gates α w = α w := by
  intro start gates
  induction gates generalizing start with
  | nil => intro _ _ _; rfl
  | cons g rest ih =>
    intro α w hw
    simp only [wireAssignFrom]
    rw [ih (start + 1) _ w (by omega)]
    have hne : w ≠ start := by omega
    simp [hne]

theorem wireAssignFrom_append : ∀ (start : Nat) (g1 g2 : List Gate) (α : Nat → Bool),
    wireAssignFrom start (g1 ++ g2) α =
    wireAssignFrom (start + g1.length) g2 (wireAssignFrom start g1 α) := by
  intro start g1
  induction g1 generalizing start with
  | nil => intro g2 α; simp [wireAssignFrom]
  | cons g rest ih =>
    intro g2 α
    simp only [List.cons_append, wireAssignFrom]
    rw [ih (start + 1) g2]
    have heq : start + 1 + rest.length = start + (g :: rest).length := by simp; omega
    rw [heq]

theorem wireAssignFrom_congr_inp : ∀ (start : Nat) (gates : List Gate),
    WFGates start gates →
    ∀ (α β : Nat → Bool), (∀ w < start, α w = β w) →
      ∀ w < start + gates.length, wireAssignFrom start gates α w = wireAssignFrom start gates β w := by
  intro start gates
  induction gates generalizing start with
  | nil =>
    intro _ α β h w hw
    simp only [wireAssignFrom, List.length_nil, Nat.add_zero] at hw ⊢
    exact h w hw
  | cons g rest ih =>
    intro hwf α β h w hw
    simp only [wireAssignFrom]
    have hval : evalGateFn α g = evalGateFn β g := evalGateFn_congr start g hwf.1 α β h
    apply ih (start + 1) hwf.2 _ _ ?_ w (by simp at hw; omega)
    intro u hu
    by_cases hus : u = start
    · subst hus; simp [hval]
    · simp only [hus, ↓reduceIte]; exact h u (by omega)

/-- Tseitin CNF for a gate list starting at wire `start`. -/
def gatesClauses : Nat → List Gate → CNF
  | _, [] => []
  | start, g :: rest => gateClauses start g ++ gatesClauses (start + 1) rest

theorem gatesClauses_is3CNF : ∀ (start : Nat) (gates : List Gate),
    Is3CNF (gatesClauses start gates) := by
  intro start gates
  induction gates generalizing start with
  | nil => intro c hc; cases hc
  | cons g rest ih =>
    exact is3CNF_append (gateClauses_is3CNF start g) (ih (start + 1))

theorem gatesClauses_length_le : ∀ (start : Nat) (gates : List Gate),
    (gatesClauses start gates).length ≤ 4 * gates.length := by
  intro start gates
  induction gates generalizing start with
  | nil => simp [gatesClauses]
  | cons g rest ih =>
    simp only [gatesClauses, List.length_append, List.length_cons]
    have h1 := gateClauses_length_le start g
    have h2 := ih (start + 1)
    omega

/-- Complete Tseitin `3-SAT` formula for circuit `(n, gates, outWire)`. -/
def tseitin3Sat (n : Nat) (gates : List Gate) (outWire : Nat) : CNF :=
  [(outWire, true)] :: gatesClauses n gates

theorem tseitin3Sat_is3CNF (n : Nat) (gates : List Gate) (outWire : Nat) :
    Is3CNF (tseitin3Sat n gates outWire) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hrest
  · simp
  · exact gatesClauses_is3CNF n gates c hrest

theorem tseitin3Sat_clause_bound (n : Nat) (gates : List Gate) (outWire : Nat) :
    (tseitin3Sat n gates outWire).length ≤ 4 * gates.length + 1 := by
  simp only [tseitin3Sat, List.length_cons]
  have := gatesClauses_length_le n gates
  omega

/-- Forward soundness: `wireAssignFrom` satisfies every Tseitin gate clause! -/
theorem evalCNF_gatesClauses_wireAssignFrom : ∀ (start : Nat) (gates : List Gate),
    WFGates start gates →
    ∀ α : Nat → Bool, evalCNF (wireAssignFrom start gates α) (gatesClauses start gates) = true := by
  intro start gates
  induction gates generalizing start with
  | nil => intro _ _; rfl
  | cons g rest ih =>
    intro hwf α
    simp only [gatesClauses, evalCNF_append, Bool.and_eq_true, wireAssignFrom]
    let α1 := fun w => if w = start then evalGateFn α g else α w
    refine ⟨?_, ih (start + 1) hwf.2 α1⟩
    rw [evalCNF_gateClauses_iff]
    have hstart : wireAssignFrom (start + 1) rest α1 start = evalGateFn α g := by
      rw [wireAssignFrom_lt (start + 1) rest α1 start (by omega)]
      simp [α1]
    have hcongr : evalGateFn (wireAssignFrom (start + 1) rest α1) g = evalGateFn α g := by
      apply evalGateFn_congr start g hwf.1
      intro w hw
      rw [wireAssignFrom_lt (start + 1) rest α1 w (by omega)]
      have hne : w ≠ start := by omega
      simp [α1, hne]
    rw [hstart, hcongr]

/-- Backward soundness: any satisfying assignment `α` of `gatesClauses` MUST agree with
    `wireAssignFrom start gates α` on every wire `< start + gates.length`! -/
theorem sat_gatesClauses_eq_wireAssignFrom : ∀ (start : Nat) (gates : List Gate),
    WFGates start gates →
    ∀ α : Nat → Bool, evalCNF α (gatesClauses start gates) = true →
      ∀ w < start + gates.length, α w = wireAssignFrom start gates α w := by
  intro start gates
  induction gates generalizing start with
  | nil => intro _ α _ w _; rfl
  | cons g rest ih =>
    intro hwf α hsat w hw
    simp only [gatesClauses, evalCNF_append, Bool.and_eq_true] at hsat
    have hgate : α start = evalGateFn α g := (evalCNF_gateClauses_iff α start g).mp hsat.1
    let α1 := fun u => if u = start then evalGateFn α g else α u
    have hα1_eq : ∀ u, α1 u = α u := by
      intro u
      by_cases hus : u = start
      · subst hus; simp [α1, hgate]
      · simp [α1, hus]
    have hfun_eq : α1 = α := funext hα1_eq
    simp only [wireAssignFrom]
    change α w = wireAssignFrom (start + 1) rest α1 w
    rw [hfun_eq]
    exact ih (start + 1) hwf.2 α hsat.2 w (by simp at hw; omega)

def evalCirc (n : Nat) (gates : List Gate) (outWire : Nat) (inp : Nat → Bool) : Bool :=
  wireAssign n gates inp outWire

/-- **Theorem 1 (Linear Tseitin `Circuit-SAT ≤_p 3-SAT` Equisatisfiability):**
    For EVERY well-formed Boolean DAG circuit `(n, gates, outWire)` (`outWire < n + gates.length`),
    `tseitin3Sat n gates outWire` is a `3-CNF` of size `≤ 4 * gates.length + 1` that is
    satisfiable iff the circuit is satisfiable! -/
theorem tseitin3Sat_equisatisfiable (n : Nat) (gates : List Gate) (outWire : Nat)
    (hwf : WFGates n gates) (hout : outWire < n + gates.length) :
    (∃ inp : Nat → Bool, evalCirc n gates outWire inp = true) ↔
    (∃ α : Nat → Bool, evalCNF α (tseitin3Sat n gates outWire) = true) := by
  constructor
  · rintro ⟨inp, hsat⟩
    refine ⟨wireAssign n gates inp, ?_⟩
    simp only [tseitin3Sat, evalCNF, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, evalCNF_gatesClauses_wireAssignFrom n gates hwf inp⟩
    simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, ↓reduceIte]
    exact hsat
  · rintro ⟨α, hsat⟩
    simp only [tseitin3Sat, evalCNF, List.all_cons, Bool.and_eq_true] at hsat
    have hout_t : α outWire = true := by
      simpa [evalClause, evalLit] using hsat.1
    have hagree := sat_gatesClauses_eq_wireAssignFrom n gates hwf α hsat.2 outWire hout
    refine ⟨α, ?_⟩
    unfold evalCirc wireAssign
    rw [← hagree, hout_t]

/-! ==========================================================================
    SECTION 2: CIRCUIT BUILDER `CB`, LINEAR `exactlyOne`, AND `BExpr` COMPILER
    ========================================================================== -/

structure CB where
  numIn : Nat
  gates : List Gate

def CB.nextWire (b : CB) : Nat := b.numIn + b.gates.length

def CB.WF (b : CB) : Prop := WFGates b.numIn b.gates

def CB.eval (b : CB) (inp : Nat → Bool) (w : Nat) : Bool :=
  wireAssign b.numIn b.gates inp w

/-- A builder `b2` extends `b1` if it keeps `numIn` and only appends gates to `b1.gates`. -/
def CB.Extends (b1 b2 : CB) : Prop :=
  b2.numIn = b1.numIn ∧ ∃ extra : List Gate, b2.gates = b1.gates ++ extra

theorem cb_extends_refl (b : CB) : CB.Extends b b :=
  ⟨rfl, [], by simp⟩

theorem cb_extends_trans {b1 b2 b3 : CB} (h12 : CB.Extends b1 b2) (h23 : CB.Extends b2 b3) :
    CB.Extends b1 b3 := by
  rcases h12 with ⟨hn12, e1, hg12⟩
  rcases h23 with ⟨hn23, e2, hg23⟩
  refine ⟨by omega, e1 ++ e2, ?_⟩
  rw [hg23, hg12, List.append_assoc]

theorem cb_extends_nextWire_le {b1 b2 : CB} (h : CB.Extends b1 b2) :
    b1.nextWire ≤ b2.nextWire := by
  rcases h with ⟨hn, e, hg⟩
  simp only [CB.nextWire, hn, hg, List.length_append]
  omega

/-- Key modularity lemma: appending gates to `b1` NEVER changes the value of any earlier wire! -/
theorem cb_eval_of_extends {b1 b2 : CB} (hext : CB.Extends b1 b2) (inp : Nat → Bool)
    (w : Nat) (hw : w < b1.nextWire) :
    b2.eval inp w = b1.eval inp w := by
  rcases hext with ⟨hn, extra, hg⟩
  unfold CB.eval wireAssign
  rw [hn, hg, wireAssignFrom_append]
  exact wireAssignFrom_lt (b1.numIn + b1.gates.length) extra (wireAssignFrom b1.numIn b1.gates inp) w hw

def CB.addGate (b : CB) (g : Gate) : CB × Nat :=
  ({ numIn := b.numIn, gates := b.gates ++ [g] }, b.nextWire)

theorem cb_addGate_props (b : CB) (g : Gate) (hbwf : b.WF) (hgwf : WFGate b.nextWire g) :
    let res := b.addGate g
    CB.Extends b res.1 ∧
    res.1.WF ∧
    res.2 = b.nextWire ∧
    res.2 < res.1.nextWire ∧
    res.1.gates.length = b.gates.length + 1 ∧
    (∀ inp : Nat → Bool, res.1.eval inp res.2 = evalGateFn (b.eval inp) g) := by
  dsimp only [CB.addGate, CB.nextWire]
  refine ⟨⟨rfl, [g], rfl⟩, ?_, rfl, by simp [CB.nextWire], by simp, ?_⟩
  · exact wfGates_append b.numIn b.gates [g] hbwf ⟨hgwf, trivial⟩
  · intro inp
    unfold CB.eval wireAssign
    rw [wireAssignFrom_append]
    simp only [wireAssignFrom, ↓reduceIte]

/-- Boolean expression AST for clean local circuit gadgets (no exponential sharing needed for fixed-size gadgets). -/
inductive BExpr where
  | wire  (w : Nat)
  | const (b : Bool)
  | not   (e : BExpr)
  | and   (e1 e2 : BExpr)
  | or    (e1 e2 : BExpr)
  | xor   (e1 e2 : BExpr)

def BExpr.eval (val : Nat → Bool) : BExpr → Bool
  | BExpr.wire w    => val w
  | BExpr.const b   => b
  | BExpr.not e     => !(e.eval val)
  | BExpr.and e1 e2 => e1.eval val && e2.eval val
  | BExpr.or e1 e2  => e1.eval val || e2.eval val
  | BExpr.xor e1 e2 => Bool.xor (e1.eval val) (e2.eval val)

def BExpr.WF (bound : Nat) : BExpr → Prop
  | BExpr.wire w    => w < bound
  | BExpr.const _   => True
  | BExpr.not e     => e.WF bound
  | BExpr.and e1 e2 => e1.WF bound ∧ e2.WF bound
  | BExpr.or e1 e2  => e1.WF bound ∧ e2.WF bound
  | BExpr.xor e1 e2 => e1.WF bound ∧ e2.WF bound

theorem bExpr_wf_mono {b1 b2 : Nat} (hle : b1 ≤ b2) : ∀ e : BExpr, e.WF b1 → e.WF b2 := by
  intro e; induction e with
  | wire w => intro h; exact Nat.lt_of_lt_of_le h hle
  | const _ => intro _; trivial
  | not e ih => intro h; exact ih h
  | and e1 e2 ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | or e1 e2 ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | xor e1 e2 ih1 ih2 => intro h; exact ⟨ih1 h.1, ih2 h.2⟩

theorem bExpr_eval_congr {bound : Nat} (e : BExpr) (hwf : e.WF bound)
    (v1 v2 : Nat → Bool) (h : ∀ w < bound, v1 w = v2 w) :
    e.eval v1 = e.eval v2 := by
  induction e with
  | wire w => exact h w hwf
  | const _ => rfl
  | not e ih => simp only [BExpr.eval, ih hwf]
  | and e1 e2 ih1 ih2 => simp only [BExpr.eval, ih1 hwf.1, ih2 hwf.2]
  | or e1 e2 ih1 ih2 => simp only [BExpr.eval, ih1 hwf.1, ih2 hwf.2]
  | xor e1 e2 ih1 ih2 => simp only [BExpr.eval, ih1 hwf.1, ih2 hwf.2]

def BExpr.size : BExpr → Nat
  | BExpr.wire _    => 0
  | BExpr.const _   => 1
  | BExpr.not e     => e.size + 1
  | BExpr.and e1 e2 => e1.size + e2.size + 1
  | BExpr.or e1 e2  => e1.size + e2.size + 1
  | BExpr.xor e1 e2 => e1.size + e2.size + 1

def compileBExpr (b : CB) : BExpr → CB × Nat
  | BExpr.wire w    => (b, w)
  | BExpr.const v   => b.addGate (Gate.const v)
  | BExpr.not e     =>
    let r1 := compileBExpr b e
    r1.1.addGate (Gate.not r1.2)
  | BExpr.and e1 e2 =>
    let r1 := compileBExpr b e1
    let r2 := compileBExpr r1.1 e2
    r2.1.addGate (Gate.and r1.2 r2.2)
  | BExpr.or e1 e2  =>
    let r1 := compileBExpr b e1
    let r2 := compileBExpr r1.1 e2
    r2.1.addGate (Gate.or r1.2 r2.2)
  | BExpr.xor e1 e2 =>
    let r1 := compileBExpr b e1
    let r2 := compileBExpr r1.1 e2
    r2.1.addGate (Gate.xor r1.2 r2.2)

theorem compileBExpr_props : ∀ (e : BExpr) (b : CB),
    b.WF → e.WF b.nextWire →
    let res := compileBExpr b e
    CB.Extends b res.1 ∧
    res.1.WF ∧
    res.2 < res.1.nextWire ∧
    res.1.gates.length = b.gates.length + e.size ∧
    (∀ inp : Nat → Bool, res.1.eval inp res.2 = e.eval (b.eval inp)) := by
  intro e
  induction e with
  | wire w =>
    intro b hbwf hwf
    exact ⟨cb_extends_refl b, hbwf, hwf, by simp [compileBExpr, BExpr.size], fun _ => rfl⟩
  | const v =>
    intro b hbwf _
    rcases cb_addGate_props b (Gate.const v) hbwf trivial with ⟨hext, hwf', _, hlt, hlen, hev⟩
    exact ⟨hext, hwf', hlt, hlen, hev⟩
  | not e ih =>
    intro b hbwf hwf
    rcases ih b hbwf hwf with ⟨hext1, hwf1, hlt1, hlen1, hev1⟩
    let r1 := compileBExpr b e
    rcases cb_addGate_props r1.1 (Gate.not r1.2) hwf1 hlt1 with ⟨hext2, hwf2, _, hlt2, hlen2, hev2⟩
    refine ⟨cb_extends_trans hext1 hext2, hwf2, hlt2, ?_, fun inp => ?_⟩
    · simp only [compileBExpr, BExpr.size]; dsimp only [r1] at hlen2; omega
    · simp only [compileBExpr, BExpr.eval]; rw [hev2 inp]; simp only [evalGateFn]; rw [hev1 inp]
  | and e1 e2 ih1 ih2 =>
    intro b hbwf hwf
    rcases ih1 b hbwf hwf.1 with ⟨hext1, hwf1, hlt1, hlen1, hev1⟩
    let r1 := compileBExpr b e1
    have he2wf : e2.WF r1.1.nextWire := bExpr_wf_mono (cb_extends_nextWire_le hext1) e2 hwf.2
    rcases ih2 r1.1 hwf1 he2wf with ⟨hext2, hwf2, hlt2, hlen2, hev2⟩
    let r2 := compileBExpr r1.1 e2
    have hlt1' : r1.2 < r2.1.nextWire := Nat.lt_of_lt_of_le hlt1 (cb_extends_nextWire_le hext2)
    rcases cb_addGate_props r2.1 (Gate.and r1.2 r2.2) hwf2 ⟨hlt1', hlt2⟩ with ⟨hext3, hwf3, _, hlt3, hlen3, hev3⟩
    refine ⟨cb_extends_trans hext1 (cb_extends_trans hext2 hext3), hwf3, hlt3, ?_, fun inp => ?_⟩
    · simp only [compileBExpr, BExpr.size]; dsimp only [r1, r2] at hlen2 hlen3; omega
    · simp only [compileBExpr, BExpr.eval]
      change (r2.1.addGate (Gate.and r1.2 r2.2)).1.eval inp (r2.1.addGate (Gate.and r1.2 r2.2)).2 = _
      rw [hev3 inp]; simp only [evalGateFn]
      rw [cb_eval_of_extends hext2 inp r1.2 hlt1, hev1 inp, hev2 inp]
      rw [bExpr_eval_congr e2 hwf.2 (r1.1.eval inp) (b.eval inp) (fun w hw => cb_eval_of_extends hext1 inp w hw)]
  | or e1 e2 ih1 ih2 =>
    intro b hbwf hwf
    rcases ih1 b hbwf hwf.1 with ⟨hext1, hwf1, hlt1, hlen1, hev1⟩
    let r1 := compileBExpr b e1
    have he2wf : e2.WF r1.1.nextWire := bExpr_wf_mono (cb_extends_nextWire_le hext1) e2 hwf.2
    rcases ih2 r1.1 hwf1 he2wf with ⟨hext2, hwf2, hlt2, hlen2, hev2⟩
    let r2 := compileBExpr r1.1 e2
    have hlt1' : r1.2 < r2.1.nextWire := Nat.lt_of_lt_of_le hlt1 (cb_extends_nextWire_le hext2)
    rcases cb_addGate_props r2.1 (Gate.or r1.2 r2.2) hwf2 ⟨hlt1', hlt2⟩ with ⟨hext3, hwf3, _, hlt3, hlen3, hev3⟩
    refine ⟨cb_extends_trans hext1 (cb_extends_trans hext2 hext3), hwf3, hlt3, ?_, fun inp => ?_⟩
    · simp only [compileBExpr, BExpr.size]; dsimp only [r1, r2] at hlen2 hlen3; omega
    · simp only [compileBExpr, BExpr.eval]
      change (r2.1.addGate (Gate.or r1.2 r2.2)).1.eval inp (r2.1.addGate (Gate.or r1.2 r2.2)).2 = _
      rw [hev3 inp]; simp only [evalGateFn]
      rw [cb_eval_of_extends hext2 inp r1.2 hlt1, hev1 inp, hev2 inp]
      rw [bExpr_eval_congr e2 hwf.2 (r1.1.eval inp) (b.eval inp) (fun w hw => cb_eval_of_extends hext1 inp w hw)]
  | xor e1 e2 ih1 ih2 =>
    intro b hbwf hwf
    rcases ih1 b hbwf hwf.1 with ⟨hext1, hwf1, hlt1, hlen1, hev1⟩
    let r1 := compileBExpr b e1
    have he2wf : e2.WF r1.1.nextWire := bExpr_wf_mono (cb_extends_nextWire_le hext1) e2 hwf.2
    rcases ih2 r1.1 hwf1 he2wf with ⟨hext2, hwf2, hlt2, hlen2, hev2⟩
    let r2 := compileBExpr r1.1 e2
    have hlt1' : r1.2 < r2.1.nextWire := Nat.lt_of_lt_of_le hlt1 (cb_extends_nextWire_le hext2)
    rcases cb_addGate_props r2.1 (Gate.xor r1.2 r2.2) hwf2 ⟨hlt1', hlt2⟩ with ⟨hext3, hwf3, _, hlt3, hlen3, hev3⟩
    refine ⟨cb_extends_trans hext1 (cb_extends_trans hext2 hext3), hwf3, hlt3, ?_, fun inp => ?_⟩
    · simp only [compileBExpr, BExpr.size]; dsimp only [r1, r2] at hlen2 hlen3; omega
    · simp only [compileBExpr, BExpr.eval]
      change (r2.1.addGate (Gate.xor r1.2 r2.2)).1.eval inp (r2.1.addGate (Gate.xor r1.2 r2.2)).2 = _
      rw [hev3 inp]; simp only [evalGateFn]
      rw [cb_eval_of_extends hext2 inp r1.2 hlt1, hev1 inp, hev2 inp]
      rw [bExpr_eval_congr e2 hwf.2 (r1.1.eval inp) (b.eval inp) (fun w hw => cb_eval_of_extends hext1 inp w hw)]

/-- Helper: `BExpr` combinators `imp`, `iff`, `bigAnd`, `bigOr`. -/
def bImp (a b : BExpr) : BExpr := BExpr.or (BExpr.not a) b
def bIff (a b : BExpr) : BExpr := BExpr.not (BExpr.xor a b)

def bigAnd : List BExpr → BExpr
  | []      => BExpr.const true
  | e :: es => BExpr.and e (bigAnd es)

def bigOr : List BExpr → BExpr
  | []      => BExpr.const false
  | e :: es => BExpr.or e (bigOr es)

theorem eval_bImp (val : Nat → Bool) (a b : BExpr) :
    (bImp a b).eval val = true ↔ (a.eval val = true → b.eval val = true) := by
  cases ha : a.eval val <;> cases hb : b.eval val <;> simp [bImp, BExpr.eval, ha, hb]

theorem eval_bIff (val : Nat → Bool) (a b : BExpr) :
    (bIff a b).eval val = true ↔ a.eval val = b.eval val := by
  cases ha : a.eval val <;> cases hb : b.eval val <;> simp [bIff, BExpr.eval, ha, hb]

theorem eval_bigAnd (val : Nat → Bool) (es : List BExpr) :
    (bigAnd es).eval val = true ↔ ∀ e ∈ es, e.eval val = true := by
  induction es with
  | nil => simp [bigAnd, BExpr.eval]
  | cons e rest ih =>
    simp only [bigAnd, BExpr.eval, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨he, hr⟩ x (rfl | hx); exact he; exact hr x hx
    · intro h; exact ⟨h e (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

theorem eval_bigOr (val : Nat → Bool) (es : List BExpr) :
    (bigOr es).eval val = true ↔ ∃ e ∈ es, e.eval val = true := by
  induction es with
  | nil => simp [bigOr, BExpr.eval]
  | cons e rest ih =>
    simp only [bigOr, BExpr.eval, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (he | ⟨x, hx, hxt⟩); exact ⟨e, Or.inl rfl, he⟩; exact ⟨x, Or.inr hx, hxt⟩
    · rintro ⟨x, (rfl | hx), hxt⟩; exact Or.inl hxt; exact Or.inr ⟨x, hx, hxt⟩

theorem wf_bigAnd (bound : Nat) (es : List BExpr) (h : ∀ e ∈ es, e.WF bound) :
    (bigAnd es).WF bound := by
  induction es with
  | nil => trivial
  | cons e rest ih => exact ⟨h e List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem e hx))⟩

theorem wf_bigOr (bound : Nat) (es : List BExpr) (h : ∀ e ∈ es, e.WF bound) :
    (bigOr es).WF bound := by
  induction es with
  | nil => trivial
  | cons e rest ih => exact ⟨h e List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem e hx))⟩

theorem bigAnd_size_le (es : List BExpr) (B : Nat) (h : ∀ e ∈ es, e.size ≤ B) :
    (bigAnd es).size ≤ es.length * (B + 1) + 1 := by
  induction es with
  | nil => simp [bigAnd, BExpr.size]
  | cons e rest ih =>
    simp only [bigAnd, BExpr.size, List.length_cons, Nat.succ_mul]
    have h1 := h e List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem e hx))
    omega

theorem bigOr_size_le (es : List BExpr) (B : Nat) (h : ∀ e ∈ es, e.size ≤ B) :
    (bigOr es).size ≤ es.length * (B + 1) + 1 := by
  induction es with
  | nil => simp [bigOr, BExpr.size]
  | cons e rest ih =>
    simp only [bigOr, BExpr.size, List.length_cons, Nat.succ_mul]
    have h1 := h e List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem e hx))
    omega

/-- **Linear-Size Shared-Wire `exactlyOne` Gadget (`3 * m + 4` gates!):**
    Tracks running `(seenW, dupW)` across wire list `ws` using DAG wire sharing,
    so checking one-hotness over `m` wires costs ONLY `3 * m + 4` gates (strictly linear!). -/
def addExactlyOneLoop (b : CB) (seenW dupW : Nat) : List Nat → CB × Nat × Nat
  | [] => (b, seenW, dupW)
  | w :: rest =>
    let r1 := b.addGate (Gate.and seenW w)
    let r2 := r1.1.addGate (Gate.or dupW r1.2)
    let r3 := r2.1.addGate (Gate.or seenW w)
    addExactlyOneLoop r3.1 r3.2 r2.2 rest

def addExactlyOne (b : CB) (ws : List Nat) : CB × Nat :=
  let r0 := b.addGate (Gate.const false)
  let r1 := r0.1.addGate (Gate.const false)
  let rl := addExactlyOneLoop r1.1 r0.2 r1.2 ws
  let rNot := rl.1.addGate (Gate.not rl.2.2)
  rNot.1.addGate (Gate.and rl.2.1 rNot.2)

/-- Count how many entries of `ws` evaluate to `true` under `val`. -/
def countTrue (val : Nat → Bool) : List Nat → Nat
  | [] => 0
  | w :: rest => (if val w then 1 else 0) + countTrue val rest

theorem addExactlyOneLoop_props : ∀ (ws : List Nat) (b : CB) (seenW dupW : Nat),
    b.WF → seenW < b.nextWire → dupW < b.nextWire → (∀ w ∈ ws, w < b.nextWire) →
    let res := addExactlyOneLoop b seenW dupW ws
    CB.Extends b res.1 ∧
    res.1.WF ∧
    res.2.1 < res.1.nextWire ∧
    res.2.2 < res.1.nextWire ∧
    res.1.gates.length = b.gates.length + 3 * ws.length ∧
    (∀ inp : Nat → Bool,
      (res.1.eval inp res.2.1 = true ↔ (b.eval inp seenW = true ∨ countTrue (b.eval inp) ws ≥ 1)) ∧
      (res.1.eval inp res.2.2 = true ↔ (b.eval inp dupW = true ∨
        (b.eval inp seenW = true ∧ countTrue (b.eval inp) ws ≥ 1) ∨
        countTrue (b.eval inp) ws ≥ 2))) := by
  intro ws
  induction ws with
  | nil =>
    intro b seenW dupW hbwf hs hd _
    refine ⟨cb_extends_refl b, hbwf, hs, hd, by simp [addExactlyOneLoop], fun inp => ?_⟩
    simp [addExactlyOneLoop, countTrue]
  | cons w rest ih =>
    intro b seenW dupW hbwf hs hd hws
    have hw : w < b.nextWire := hws w List.mem_cons_self
    rcases cb_addGate_props b (Gate.and seenW w) hbwf ⟨hs, hw⟩ with ⟨he1, hwf1, _, hlt1, hlen1, hev1⟩
    let r1 := b.addGate (Gate.and seenW w)
    have hd1 : dupW < r1.1.nextWire := Nat.lt_of_lt_of_le hd (cb_extends_nextWire_le he1)
    rcases cb_addGate_props r1.1 (Gate.or dupW r1.2) hwf1 ⟨hd1, hlt1⟩ with ⟨he2, hwf2, _, hlt2, hlen2, hev2⟩
    let r2 := r1.1.addGate (Gate.or dupW r1.2)
    have he12 := cb_extends_trans he1 he2
    have hs2 : seenW < r2.1.nextWire := Nat.lt_of_lt_of_le hs (cb_extends_nextWire_le he12)
    have hw2 : w < r2.1.nextWire := Nat.lt_of_lt_of_le hw (cb_extends_nextWire_le he12)
    rcases cb_addGate_props r2.1 (Gate.or seenW w) hwf2 ⟨hs2, hw2⟩ with ⟨he3, hwf3, _, hlt3, hlen3, hev3⟩
    let r3 := r2.1.addGate (Gate.or seenW w)
    have he123 := cb_extends_trans he12 he3
    have hlt2' : r2.2 < r3.1.nextWire := Nat.lt_of_lt_of_le hlt2 (cb_extends_nextWire_le he3)
    have hrest_wf : ∀ u ∈ rest, u < r3.1.nextWire := fun u hu =>
      Nat.lt_of_lt_of_le (hws u (List.mem_cons_of_mem w hu)) (cb_extends_nextWire_le he123)
    rcases ih r3.1 r3.2 r2.2 hwf3 hlt3 hlt2' hrest_wf with ⟨he4, hwf4, hs4, hd4, hlen4, hev4⟩
    refine ⟨cb_extends_trans he123 he4, hwf4, hs4, hd4, ?_, fun inp => ?_⟩
    · simp only [addExactlyOneLoop, List.length_cons]
      dsimp only [r1, r2, r3] at hlen2 hlen3 hlen4; omega
    · have hseen3 : r3.1.eval inp r3.2 = (b.eval inp seenW || b.eval inp w) := by
        rw [hev3 inp]; simp only [evalGateFn]
        rw [cb_eval_of_extends he12 inp seenW hs, cb_eval_of_extends he12 inp w hw]
      have hdup3 : r3.1.eval inp r2.2 = (b.eval inp dupW || (b.eval inp seenW && b.eval inp w)) := by
        rw [cb_eval_of_extends he3 inp r2.2 hlt2, hev2 inp]; simp only [evalGateFn]
        rw [cb_eval_of_extends he1 inp dupW hd, hev1 inp]; simp only [evalGateFn]
      have hcnt_eq : countTrue (r3.1.eval inp) rest = countTrue (b.eval inp) rest := by
        have hgen : ∀ L : List Nat, (∀ u ∈ L, u < b.nextWire) → countTrue (r3.1.eval inp) L = countTrue (b.eval inp) L := by
          intro L; induction L with
          | nil => intro _; rfl
          | cons u us ihL =>
            intro hL
            dsimp only [countTrue]
            rw [cb_eval_of_extends he123 inp u (hL u List.mem_cons_self),
                ihL (fun v hv => hL v (List.mem_cons_of_mem u hv))]
        exact hgen rest (fun u hu => hws u (List.mem_cons_of_mem w hu))
      have hS : (addExactlyOneLoop r3.1 r3.2 r2.2 rest).1.eval inp (addExactlyOneLoop r3.1 r3.2 r2.2 rest).2.1 = true ↔
          (r3.1.eval inp r3.2 = true ∨ countTrue (r3.1.eval inp) rest ≥ 1) := (hev4 inp).1
      have hD : (addExactlyOneLoop r3.1 r3.2 r2.2 rest).1.eval inp (addExactlyOneLoop r3.1 r3.2 r2.2 rest).2.2 = true ↔
          (r3.1.eval inp r2.2 = true ∨ (r3.1.eval inp r3.2 = true ∧ countTrue (r3.1.eval inp) rest ≥ 1) ∨
           countTrue (r3.1.eval inp) rest ≥ 2) := (hev4 inp).2
      rw [hseen3, hcnt_eq] at hS
      rw [hseen3, hdup3, hcnt_eq] at hD
      simp only [countTrue]
      constructor
      · change (addExactlyOneLoop r3.1 r3.2 r2.2 rest).1.eval inp (addExactlyOneLoop r3.1 r3.2 r2.2 rest).2.1 = true ↔ _
        rw [hS]
        cases b.eval inp seenW <;> cases b.eval inp w <;> simp <;> omega
      · change (addExactlyOneLoop r3.1 r3.2 r2.2 rest).1.eval inp (addExactlyOneLoop r3.1 r3.2 r2.2 rest).2.2 = true ↔ _
        rw [hD]
        cases b.eval inp dupW <;> cases b.eval inp seenW <;> cases b.eval inp w <;> simp <;> omega

theorem addExactlyOne_props (b : CB) (ws : List Nat) (hbwf : b.WF) (hws : ∀ w ∈ ws, w < b.nextWire) :
    let res := addExactlyOne b ws
    CB.Extends b res.1 ∧
    res.1.WF ∧
    res.2 < res.1.nextWire ∧
    res.1.gates.length = b.gates.length + 3 * ws.length + 4 ∧
    (∀ inp : Nat → Bool, res.1.eval inp res.2 = true ↔ countTrue (b.eval inp) ws = 1) := by
  rcases cb_addGate_props b (Gate.const false) hbwf trivial with ⟨he0, hwf0, _, hlt0, hlen0, hev0⟩
  let r0 := b.addGate (Gate.const false)
  rcases cb_addGate_props r0.1 (Gate.const false) hwf0 trivial with ⟨he1, hwf1, _, hlt1, hlen1, hev1⟩
  let r1 := r0.1.addGate (Gate.const false)
  have he01 := cb_extends_trans he0 he1
  have hlt0' : r0.2 < r1.1.nextWire := Nat.lt_of_lt_of_le hlt0 (cb_extends_nextWire_le he1)
  have hws1 : ∀ w ∈ ws, w < r1.1.nextWire := fun w hw => Nat.lt_of_lt_of_le (hws w hw) (cb_extends_nextWire_le he01)
  rcases addExactlyOneLoop_props ws r1.1 r0.2 r1.2 hwf1 hlt0' hlt1 hws1 with ⟨hel, hwfl, hsl, hdl, hlenl, hevl⟩
  let rl := addExactlyOneLoop r1.1 r0.2 r1.2 ws
  rcases cb_addGate_props rl.1 (Gate.not rl.2.2) hwfl hdl with ⟨hen, hwfn, _, hltn, hlenn, hevn⟩
  let rNot := rl.1.addGate (Gate.not rl.2.2)
  have hsl' : rl.2.1 < rNot.1.nextWire := Nat.lt_of_lt_of_le hsl (cb_extends_nextWire_le hen)
  rcases cb_addGate_props rNot.1 (Gate.and rl.2.1 rNot.2) hwfn ⟨hsl', hltn⟩ with ⟨hea, hwfa, _, hlta, hlena, heva⟩
  refine ⟨cb_extends_trans he01 (cb_extends_trans hel (cb_extends_trans hen hea)), hwfa, hlta, ?_, fun inp => ?_⟩
  · simp only [addExactlyOne]; dsimp only [r0, r1, rl, rNot] at hlen1 hlenl hlenn hlena; omega
  · change (rNot.1.addGate (Gate.and rl.2.1 rNot.2)).1.eval inp (rNot.1.addGate (Gate.and rl.2.1 rNot.2)).2 = true ↔ _
    rw [heva inp]; simp only [evalGateFn, Bool.and_eq_true]
    rw [cb_eval_of_extends hen inp rl.2.1 hsl, hevn inp]; simp only [evalGateFn, Bool.not_eq_true']
    rcases hevl inp with ⟨hS, hD⟩
    have hr0f : r1.1.eval inp r0.2 = false := by rw [cb_eval_of_extends he1 inp r0.2 hlt0, hev0 inp]; rfl
    have hr1f : r1.1.eval inp r1.2 = false := by rw [hev1 inp]; rfl
    have hcnt : countTrue (r1.1.eval inp) ws = countTrue (b.eval inp) ws := by
      have hgen : ∀ L : List Nat, (∀ u ∈ L, u < b.nextWire) → countTrue (r1.1.eval inp) L = countTrue (b.eval inp) L := by
        intro L; induction L with
        | nil => intro _; rfl
        | cons u us ihL =>
          intro hL
          dsimp only [countTrue]
          rw [cb_eval_of_extends he01 inp u (hL u List.mem_cons_self),
              ihL (fun v hv => hL v (List.mem_cons_of_mem u hv))]
      exact hgen ws hws
    have hS : rl.1.eval inp rl.2.1 = true ↔ (r1.1.eval inp r0.2 = true ∨ countTrue (r1.1.eval inp) ws ≥ 1) := (hevl inp).1
    have hD : rl.1.eval inp rl.2.2 = true ↔ (r1.1.eval inp r1.2 = true ∨
        (r1.1.eval inp r0.2 = true ∧ countTrue (r1.1.eval inp) ws ≥ 1) ∨ countTrue (r1.1.eval inp) ws ≥ 2) := (hevl inp).2
    rw [hr0f, hcnt] at hS
    rw [hr0f, hr1f, hcnt] at hD
    have hD_false : rl.1.eval inp rl.2.2 = false ↔ ¬(countTrue (b.eval inp) ws ≥ 2) := by
      constructor
      · intro hf hge
        have ht := hD.mpr (Or.inr (Or.inr hge))
        rw [hf] at ht; cases ht
      · intro hnot
        cases hd : rl.1.eval inp rl.2.2
        · rfl
        · exfalso
          rcases hD.mp hd with h1 | ⟨h2, _⟩ | h3
          · cases h1
          · cases h2
          · exact hnot h3
    rw [hS, hD_false]
    simp only [Bool.false_eq_true, false_or]
    omega

/-- Helper: `countTrue` on a `map` of `List.range m` equals `1` iff there is a unique `k < m` with `val (f k) = true`. -/
theorem countTrue_range_eq_one_iff (val : Nat → Bool) (f : Nat → Nat) :
    ∀ m : Nat,
      countTrue val ((List.range m).map f) = 1 ↔
      ∃ k < m, val (f k) = true ∧ ∀ j < m, val (f j) = true → j = k := by
  intro m
  have hcount_append : ∀ L1 L2 : List Nat, countTrue val (L1 ++ L2) = countTrue val L1 + countTrue val L2 := by
    intro L1 L2; induction L1 with
    | nil => simp [countTrue]
    | cons a rest ih => simp only [List.cons_append, countTrue, ih]; omega
  have hcount_zero : ∀ L : List Nat, countTrue val L = 0 ↔ ∀ w ∈ L, val w = false := by
    intro L; induction L with
    | nil => simp [countTrue]
    | cons a rest ih =>
      simp only [countTrue, List.mem_cons]
      cases ha : val a
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
        exact ⟨fun h w hw => by rcases hw with rfl | hr; exact ha; exact h w hr,
               fun h w hw => h w (Or.inr hw)⟩
      · simp only [↓reduceIte]
        exact ⟨fun h => by omega, fun h => by have := h a (Or.inl rfl); rw [ha] at this; cases this⟩
  induction m with
  | zero => simp [countTrue]
  | succ m' ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, hcount_append]
    simp only [countTrue, Nat.add_zero]
    cases hm : val (f m')
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      constructor
      · rintro ⟨k, hk, hkt, huniq⟩
        refine ⟨k, by omega, hkt, fun j hj hjt => ?_⟩
        by_cases hjm : j = m'
        · subst hjm; rw [hm] at hjt; cases hjt
        · exact huniq j (by omega) hjt
      · rintro ⟨k, hk, hkt, huniq⟩
        have hkm : k ≠ m' := fun heq => by subst heq; rw [hm] at hkt; cases hkt
        exact ⟨k, by omega, hkt, fun j hj hjt => huniq j (by omega) hjt⟩
    · simp only [↓reduceIte]
      constructor
      · intro hsum
        have hz : countTrue val ((List.range m').map f) = 0 := by omega
        have hall := (hcount_zero _).mp hz
        refine ⟨m', by omega, hm, fun j hj hjt => ?_⟩
        by_cases hjm : j = m'
        · exact hjm
        · exfalso
          have hmem : f j ∈ (List.range m').map f := List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
          have hf := hall (f j) hmem
          rw [hjt] at hf; cases hf
      · rintro ⟨k, hk, hkt, huniq⟩
        have hkm : m' = k := huniq m' (by omega) hm
        subst hkm
        have hall : ∀ w ∈ (List.range m').map f, val w = false := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
          have hjlt := List.mem_range.mp hj
          cases hfj : val (f j)
          · rfl
          · exfalso; have := huniq j (by omega) hfj; omega
        rw [(hcount_zero _).mpr hall]

/-- Conjoin a list of already-allocated wires into a single wire (`≤ ws.length + 1` gates). -/
def addAndList (b : CB) : List Nat → CB × Nat
  | [] => b.addGate (Gate.const true)
  | [w] => (b, w)
  | w :: rest =>
    let r1 := addAndList b rest
    r1.1.addGate (Gate.and w r1.2)

theorem addAndList_props : ∀ (ws : List Nat) (b : CB),
    b.WF → (∀ w ∈ ws, w < b.nextWire) →
    let res := addAndList b ws
    CB.Extends b res.1 ∧
    res.1.WF ∧
    res.2 < res.1.nextWire ∧
    res.1.gates.length ≤ b.gates.length + ws.length + 1 ∧
    (∀ inp : Nat → Bool, res.1.eval inp res.2 = true ↔ ∀ w ∈ ws, b.eval inp w = true) := by
  intro ws
  induction ws with
  | nil =>
    intro b hbwf _
    rcases cb_addGate_props b (Gate.const true) hbwf trivial with ⟨he, hwf, _, hlt, hlen, hev⟩
    exact ⟨he, hwf, hlt, by simp [addAndList]; omega, fun inp => by simp [addAndList, hev, evalGateFn]⟩
  | cons w rest ih =>
    intro b hbwf hws
    cases rest with
    | nil =>
      refine ⟨cb_extends_refl b, hbwf, hws w List.mem_cons_self, by simp [addAndList]; omega, fun inp => ?_⟩
      simp [addAndList]
    | cons w2 rest2 =>
      rcases ih b hbwf (fun u hu => hws u (List.mem_cons_of_mem w hu)) with ⟨he1, hwf1, hlt1, hlen1, hev1⟩
      let r1 := addAndList b (w2 :: rest2)
      have hw : w < b.nextWire := hws w List.mem_cons_self
      have hw1 : w < r1.1.nextWire := Nat.lt_of_lt_of_le hw (cb_extends_nextWire_le he1)
      rcases cb_addGate_props r1.1 (Gate.and w r1.2) hwf1 ⟨hw1, hlt1⟩ with ⟨he2, hwf2, _, hlt2, hlen2, hev2⟩
      refine ⟨cb_extends_trans he1 he2, hwf2, hlt2, ?_, fun inp => ?_⟩
      · have h1 : r1.1.gates.length ≤ b.gates.length + (w2 :: rest2).length + 1 := hlen1
        have h2 : (r1.1.addGate (Gate.and w r1.2)).1.gates.length = r1.1.gates.length + 1 := hlen2
        change (r1.1.addGate (Gate.and w r1.2)).1.gates.length ≤ b.gates.length + (w :: w2 :: rest2).length + 1
        simp only [List.length_cons] at h1 ⊢; omega
      · change (r1.1.addGate (Gate.and w r1.2)).1.eval inp (r1.1.addGate (Gate.and w r1.2)).2 = true ↔ _
        rw [hev2 inp]; simp only [evalGateFn, Bool.and_eq_true]
        rw [cb_eval_of_extends he1 inp w hw, hev1 inp]
        constructor
        · rintro ⟨hw', hr⟩ u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hw'
          · exact hr u hu'
        · intro h
          exact ⟨h w List.mem_cons_self, fun u hu => h u (List.mem_cons_of_mem w hu)⟩

/-! ==========================================================================
    SECTION 3: 1-TAPE NONDETERMINISTIC TURING MACHINE & COOK–LEVIN COMPILATION
    ========================================================================== -/

/-- A 1-tape Nondeterministic Turing Machine with `Q` states (`0` = start, `1` = accept),
    `A` tape symbols (`0` = blank), and transition relation `trans q a q' a' dir`
    (`dir = 0` Left, `dir = 1` Stay, `dir = 2` Right). -/
structure NTM where
  Q : Nat
  A : Nat
  hQ : Q ≥ 2
  hA : A ≥ 2
  trans : Nat → Nat → Nat → Nat → Nat → Bool

structure Config where
  state : Nat
  head  : Nat
  tape  : Nat → Nat

def moveHead (i dir : Nat) : Nat :=
  if dir = 0 then i - 1 else if dir = 1 then i else i + 1

def NTMStep (M : NTM) (T : Nat) (c1 c2 : Config) : Prop :=
  c1.state < M.Q ∧ c2.state < M.Q ∧
  c1.head ≤ T ∧ c2.head ≤ T ∧
  (∀ i ≤ T, c1.tape i < M.A ∧ c2.tape i < M.A) ∧
  (∃ dir < 3,
    M.trans c1.state (c1.tape c1.head) c2.state (c2.tape c1.head) dir = true ∧
    c2.head = moveHead c1.head dir) ∧
  (∀ i ≤ T, i ≠ c1.head → c2.tape i = c1.tape i)

def initSym (x : List Nat) (i : Nat) : Nat :=
  x.getD i 0

def NTMAcceptsIn (M : NTM) (x : List Nat) (T : Nat) : Prop :=
  ∃ run : Nat → Config,
    (run 0).state = 0 ∧
    (run 0).head = 0 ∧
    (∀ i ≤ T, (run 0).tape i = initSym x i) ∧
    (∀ t < T, NTMStep M T (run t) (run (t + 1))) ∧
    (run T).state = 1

/-! ### 3A. Tableau Variable Layout (Strict Injectivity & Bounds) -/

/-- Total number of input variables in the `(T + 1) × (T + 1)` Cook–Levin tableau:
    - Symbols: `(T + 1) * (T + 1) * A` variables (`symVar`)
    - Head:    `(T + 1) * (T + 1)` variables (`headVar`)
    - State:   `(T + 1) * Q` variables (`stateVar`) -/
def symBlock (M : NTM) (T : Nat) : Nat := (T + 1) * (T + 1) * M.A
def headBlock (T : Nat) : Nat := (T + 1) * (T + 1)
def stateBlock (M : NTM) (T : Nat) : Nat := (T + 1) * M.Q

def tableauNumIn (M : NTM) (T : Nat) : Nat :=
  symBlock M T + headBlock T + stateBlock M T

def symVar (M : NTM) (T t i a : Nat) : Nat :=
  (t * (T + 1) + i) * M.A + a

def headVar (M : NTM) (T t i : Nat) : Nat :=
  symBlock M T + (t * (T + 1) + i)

def stateVar (M : NTM) (T t q : Nat) : Nat :=
  symBlock M T + headBlock T + (t * M.Q + q)

theorem symVar_lt (M : NTM) (T t i a : Nat) (ht : t ≤ T) (hi : i ≤ T) (ha : a < M.A) :
    symVar M T t i a < tableauNumIn M T := by
  have hcell : t * (T + 1) + i < (T + 1) * (T + 1) := by
    have h1 : t * (T + 1) + (T + 1) ≤ (T + 1) * (T + 1) := by
      have : (t + 1) * (T + 1) ≤ (T + 1) * (T + 1) := Nat.mul_le_mul_right (T + 1) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    omega
  have hmul : (t * (T + 1) + i) * M.A + M.A ≤ (T + 1) * (T + 1) * M.A := by
    have : (t * (T + 1) + i + 1) * M.A ≤ (T + 1) * (T + 1) * M.A := Nat.mul_le_mul_right M.A hcell
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  unfold symVar tableauNumIn symBlock; omega

theorem headVar_lt (M : NTM) (T t i : Nat) (ht : t ≤ T) (hi : i ≤ T) :
    headVar M T t i < tableauNumIn M T := by
  have hcell : t * (T + 1) + i < (T + 1) * (T + 1) := by
    have h1 : t * (T + 1) + (T + 1) ≤ (T + 1) * (T + 1) := by
      have : (t + 1) * (T + 1) ≤ (T + 1) * (T + 1) := Nat.mul_le_mul_right (T + 1) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    omega
  unfold headVar tableauNumIn headBlock; omega

theorem stateVar_lt (M : NTM) (T t q : Nat) (ht : t ≤ T) (hq : q < M.Q) :
    stateVar M T t q < tableauNumIn M T := by
  have h1 : t * M.Q + M.Q ≤ (T + 1) * M.Q := by
    have : (t + 1) * M.Q ≤ (T + 1) * M.Q := Nat.mul_le_mul_right M.Q (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  unfold stateVar tableauNumIn stateBlock; omega

/-- Helper: injectivity of `x * B + y` for `y < B`. -/
theorem pair_encode_inj {B x1 y1 x2 y2 : Nat} (hy1 : y1 < B) (hy2 : y2 < B)
    (heq : x1 * B + y1 = x2 * B + y2) : x1 = x2 ∧ y1 = y2 := by
  have hB : B > 0 := by omega
  have h1 : (B * x1 + y1) / B = x1 := by
    rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hy1, Nat.add_zero]
  have h2 : (B * x2 + y2) / B = x2 := by
    rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hy2, Nat.add_zero]
  have hx : x1 = x2 := by
    rw [Nat.mul_comm x1 B, Nat.mul_comm x2 B] at heq
    rw [← h1, heq, h2]
  subst hx
  exact ⟨rfl, by omega⟩

/-- Constructive tableau truth assignment from an accepting NTM run `run : Nat → Config`. -/
def runToInp (M : NTM) (T : Nat) (run : Nat → Config) (w : Nat) : Bool :=
  if w < symBlock M T then
    let cell := w / M.A
    let a := w % M.A
    let t := cell / (T + 1)
    let i := cell % (T + 1)
    decide ((run t).tape i = a)
  else if w < symBlock M T + headBlock T then
    let cell := w - symBlock M T
    let t := cell / (T + 1)
    let i := cell % (T + 1)
    decide ((run t).head = i)
  else
    let off := w - (symBlock M T + headBlock T)
    let t := off / M.Q
    let q := off % M.Q
    decide ((run t).state = q)

theorem runToInp_symVar (M : NTM) (T : Nat) (run : Nat → Config)
    (t i a : Nat) (ht : t ≤ T) (hi : i ≤ T) (ha : a < M.A) :
    runToInp M T run (symVar M T t i a) = decide ((run t).tape i = a) := by
  have hApos : M.A > 0 := by have := M.hA; omega
  have hTpos : T + 1 > 0 := by omega
  have hlt : symVar M T t i a < symBlock M T := by
    have hcell : t * (T + 1) + i < (T + 1) * (T + 1) := by
      have : (t + 1) * (T + 1) ≤ (T + 1) * (T + 1) := Nat.mul_le_mul_right (T + 1) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have : (t * (T + 1) + i + 1) * M.A ≤ (T + 1) * (T + 1) * M.A := Nat.mul_le_mul_right M.A hcell
    rw [Nat.add_mul, Nat.one_mul] at this; unfold symVar symBlock; omega
  have hdiv1 : symVar M T t i a / M.A = t * (T + 1) + i := by
    unfold symVar; rw [Nat.mul_comm _ M.A, Nat.mul_add_div hApos, Nat.div_eq_of_lt ha, Nat.add_zero]
  have hmod1 : symVar M T t i a % M.A = a := by
    unfold symVar; rw [Nat.mul_comm _ M.A, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  have hdiv2 : (t * (T + 1) + i) / (T + 1) = t := by
    rw [Nat.mul_comm t (T + 1), Nat.mul_add_div hTpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod2 : (t * (T + 1) + i) % (T + 1) = i := by
    rw [Nat.mul_comm t (T + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold runToInp
  simp only [hlt, ↓reduceIte, hdiv1, hmod1, hdiv2, hmod2]

theorem runToInp_headVar (M : NTM) (T : Nat) (run : Nat → Config)
    (t i : Nat) (ht : t ≤ T) (hi : i ≤ T) :
    runToInp M T run (headVar M T t i) = decide ((run t).head = i) := by
  have hTpos : T + 1 > 0 := by omega
  have hge : ¬(headVar M T t i < symBlock M T) := by unfold headVar; omega
  have hcell : t * (T + 1) + i < (T + 1) * (T + 1) := by
    have : (t + 1) * (T + 1) ≤ (T + 1) * (T + 1) := Nat.mul_le_mul_right (T + 1) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hlt : headVar M T t i < symBlock M T + headBlock T := by unfold headVar headBlock; omega
  have hsub : headVar M T t i - symBlock M T = t * (T + 1) + i := by unfold headVar; omega
  have hdiv2 : (t * (T + 1) + i) / (T + 1) = t := by
    rw [Nat.mul_comm t (T + 1), Nat.mul_add_div hTpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod2 : (t * (T + 1) + i) % (T + 1) = i := by
    rw [Nat.mul_comm t (T + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold runToInp
  simp only [hge, hlt, ↓reduceIte, hsub, hdiv2, hmod2]

theorem runToInp_stateVar (M : NTM) (T : Nat) (run : Nat → Config)
    (t q : Nat) (hq : q < M.Q) :
    runToInp M T run (stateVar M T t q) = decide ((run t).state = q) := by
  have hQpos : M.Q > 0 := by have := M.hQ; omega
  have hge1 : ¬(stateVar M T t q < symBlock M T) := by unfold stateVar; omega
  have hge2 : ¬(stateVar M T t q < symBlock M T + headBlock T) := by unfold stateVar; omega
  have hsub : stateVar M T t q - (symBlock M T + headBlock T) = t * M.Q + q := by unfold stateVar; omega
  have hdiv : (t * M.Q + q) / M.Q = t := by
    rw [Nat.mul_comm t M.Q, Nat.mul_add_div hQpos, Nat.div_eq_of_lt hq, Nat.add_zero]
  have hmod : (t * M.Q + q) % M.Q = q := by
    rw [Nat.mul_comm t M.Q, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  unfold runToInp
  simp only [hge1, hge2, ↓reduceIte, hsub, hdiv, hmod]

/-! ### 3B. Quadratic-Size Cook–Levin Tableau Circuit Compiler (`cookLevinCB`) -/

/-- Local frame constraint at `(t, i)`: if the head is NOT at `i` at time `t`, then
    for every `a < A`, `symVar t i a ↔ symVar (t + 1) i a`. -/
def frameExpr (M : NTM) (T t i : Nat) : BExpr :=
  bImp (BExpr.not (BExpr.wire (headVar M T t i)))
    (bigAnd ((List.range M.A).map (fun a =>
      bIff (BExpr.wire (symVar M T t i a)) (BExpr.wire (symVar M T (t + 1) i a)))))

/-- Valid transitions `(q, a, q', a', dir)` out of `(t, i)`. -/
def validTransExprs (M : NTM) (T t i : Nat) : List BExpr :=
  (List.range M.Q).flatMap (fun q =>
    (List.range M.A).flatMap (fun a =>
      (List.range M.Q).flatMap (fun q' =>
        (List.range M.A).flatMap (fun a' =>
          (List.range 3).filterMap (fun dir =>
            if M.trans q a q' a' dir && decide (moveHead i dir ≤ T) then
              some (BExpr.and (BExpr.wire (stateVar M T t q))
                (BExpr.and (BExpr.wire (symVar M T t i a))
                  (BExpr.and (BExpr.wire (stateVar M T (t + 1) q'))
                    (BExpr.and (BExpr.wire (symVar M T (t + 1) i a'))
                      (BExpr.wire (headVar M T (t + 1) (moveHead i dir)))))))
            else none)))))

/-- Local active-head transition constraint at `(t, i)`: if head IS at `i` at time `t`,
    then some legal transition fires! -/
def activeExpr (M : NTM) (T t i : Nat) : BExpr :=
  bImp (BExpr.wire (headVar M T t i)) (bigOr (validTransExprs M T t i))

/-- Local step constraint at `(t, i)` (both frame and active). -/
def cellStepExpr (M : NTM) (T t i : Nat) : BExpr :=
  BExpr.and (frameExpr M T t i) (activeExpr M T t i)

theorem frameExpr_wf (M : NTM) (T t i : Nat) (ht : t < T) (hi : i ≤ T) :
    (frameExpr M T t i).WF (tableauNumIn M T) := by
  refine ⟨headVar_lt M T t i (by omega) hi, wf_bigAnd _ _ ?_⟩
  intro e he
  rcases List.mem_map.mp he with ⟨a, ha, rfl⟩
  have ha' := List.mem_range.mp ha
  exact ⟨symVar_lt M T t i a (by omega) hi ha', symVar_lt M T (t + 1) i a (by omega) hi ha'⟩

theorem validTransExprs_wf (M : NTM) (T t i : Nat) (ht : t < T) (hi : i ≤ T) :
    ∀ e ∈ validTransExprs M T t i, e.WF (tableauNumIn M T) := by
  intro e he
  unfold validTransExprs at he
  rcases List.mem_flatMap.mp he with ⟨q, hq, he1⟩
  rcases List.mem_flatMap.mp he1 with ⟨a, ha, he2⟩
  rcases List.mem_flatMap.mp he2 with ⟨q', hq', he3⟩
  rcases List.mem_flatMap.mp he3 with ⟨a', ha', he4⟩
  rcases List.mem_filterMap.mp he4 with ⟨dir, _, hopt⟩
  cases hcond : (M.trans q a q' a' dir && decide (moveHead i dir ≤ T))
  · rw [hcond] at hopt; simp at hopt
  · rw [hcond] at hopt; simp only [↓reduceIte, Option.some.injEq] at hopt
    subst hopt
    have hdir_le : moveHead i dir ≤ T := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).2
    exact ⟨stateVar_lt M T t q (by omega) (List.mem_range.mp hq),
           ⟨symVar_lt M T t i a (by omega) hi (List.mem_range.mp ha),
            ⟨stateVar_lt M T (t + 1) q' (by omega) (List.mem_range.mp hq'),
             ⟨symVar_lt M T (t + 1) i a' (by omega) hi (List.mem_range.mp ha'),
              headVar_lt M T (t + 1) (moveHead i dir) (by omega) hdir_le⟩⟩⟩⟩

theorem cellStepExpr_wf (M : NTM) (T t i : Nat) (ht : t < T) (hi : i ≤ T) :
    (cellStepExpr M T t i).WF (tableauNumIn M T) :=
  ⟨frameExpr_wf M T t i ht hi,
   ⟨headVar_lt M T t i (by omega) hi, wf_bigOr _ _ (validTransExprs_wf M T t i ht hi)⟩⟩

/-- Size bound of `cellStepExpr` (depends ONLY on `(M.Q, M.A)`, completely independent of `T`!). -/
def localStepGateBound (M : NTM) : Nat :=
  3 * M.A + 15 * M.Q * M.Q * M.A * M.A + 10

theorem cellStepExpr_size_le (M : NTM) (T t i : Nat) :
    (cellStepExpr M T t i).size ≤ localStepGateBound M := by
  have hframe : (frameExpr M T t i).size ≤ 3 * M.A + 4 := by
    simp only [frameExpr, bImp, BExpr.size]
    have h1 := bigAnd_size_le ((List.range M.A).map (fun a =>
      bIff (BExpr.wire (symVar M T t i a)) (BExpr.wire (symVar M T (t + 1) i a)))) 2 (by
      intro e he; rcases List.mem_map.mp he with ⟨a, _, rfl⟩; simp [bIff, BExpr.size])
    simp only [List.length_map, List.length_range] at h1
    omega
  have htrans_len : (validTransExprs M T t i).length ≤ 3 * M.Q * M.Q * M.A * M.A := by
    have hfm_le : ∀ (L : List Nat) (f : Nat → Option BExpr), (L.filterMap f).length ≤ L.length := by
      intro L f; induction L with
      | nil => simp
      | cons x xs ih => simp only [List.filterMap_cons, List.length_cons]; cases f x <;> simp <;> omega
    have hflat_le : ∀ {α β : Type} (L : List α) (f : α → List β) (B : Nat),
        (∀ x ∈ L, (f x).length ≤ B) → (L.flatMap f).length ≤ L.length * B := by
      intro α β L f B; induction L with
      | nil => intro _; simp
      | cons x xs ih =>
        intro h; simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 := h x List.mem_cons_self
        have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
        omega
    unfold validTransExprs
    have h1 : ∀ q ∈ List.range M.Q,
        ((List.range M.A).flatMap (fun a => (List.range M.Q).flatMap (fun q' =>
          (List.range M.A).flatMap (fun a' => (List.range 3).filterMap (fun dir =>
            if M.trans q a q' a' dir && decide (moveHead i dir ≤ T) then
              some (BExpr.and (BExpr.wire (stateVar M T t q))
                (BExpr.and (BExpr.wire (symVar M T t i a))
                  (BExpr.and (BExpr.wire (stateVar M T (t + 1) q'))
                    (BExpr.and (BExpr.wire (symVar M T (t + 1) i a'))
                      (BExpr.wire (headVar M T (t + 1) (moveHead i dir)))))))
            else none))))).length ≤ M.A * (M.Q * (M.A * 3)) := by
      intro q _
      refine Nat.le_trans (hflat_le (List.range M.A) _ (M.Q * (M.A * 3)) (fun a _ => ?_)) (by simp)
      refine Nat.le_trans (hflat_le (List.range M.Q) _ (M.A * 3) (fun q' _ => ?_)) (by simp)
      refine Nat.le_trans (hflat_le (List.range M.A) _ 3 (fun a' _ => ?_)) (by simp)
      exact Nat.le_trans (hfm_le (List.range 3) _) (by simp)
    have h2 := Nat.le_trans (hflat_le (List.range M.Q) _ _ h1) (by rw [List.length_range]; exact Nat.le_refl _)
    have hEq : M.Q * (M.A * (M.Q * (M.A * 3))) = 3 * M.Q * M.Q * M.A * M.A := by ac_rfl
    rw [hEq] at h2; exact h2
  have htrans_sz : ∀ e ∈ validTransExprs M T t i, e.size ≤ 4 := by
    intro e he
    unfold validTransExprs at he
    rcases List.mem_flatMap.mp he with ⟨q, _, he1⟩
    rcases List.mem_flatMap.mp he1 with ⟨a, _, he2⟩
    rcases List.mem_flatMap.mp he2 with ⟨q', _, he3⟩
    rcases List.mem_flatMap.mp he3 with ⟨a', _, he4⟩
    rcases List.mem_filterMap.mp he4 with ⟨dir, _, hopt⟩
    cases hcond : (M.trans q a q' a' dir && decide (moveHead i dir ≤ T))
    · rw [hcond] at hopt; simp at hopt
    · rw [hcond] at hopt; simp only [↓reduceIte, Option.some.injEq] at hopt
      subst hopt; simp [BExpr.size]
  have hactive : (activeExpr M T t i).size ≤ 15 * M.Q * M.Q * M.A * M.A + 3 := by
    simp only [activeExpr, bImp, BExpr.size]
    have h1 := bigOr_size_le (validTransExprs M T t i) 4 htrans_sz
    have h2 := Nat.mul_le_mul_right 5 htrans_len
    have h3 : 3 * M.Q * M.Q * M.A * M.A * 5 = 15 * M.Q * M.Q * M.A * M.A := by ac_rfl
    omega
  simp only [cellStepExpr, BExpr.size, localStepGateBound]
  omega

/-- Collect a list of constraint wires by folding an item-to-wire builder over a list. -/
def addMany {α : Type} (f : CB → α → CB × Nat) (b : CB) : List α → CB × List Nat
  | [] => (b, [])
  | x :: rest =>
    let r1 := f b x
    let r2 := addMany f r1.1 rest
    (r2.1, r1.2 :: r2.2)

theorem addMany_props {α : Type} (f : CB → α → CB × Nat) (B : Nat)
    (P : α → (Nat → Bool) → Prop)
    (hf : ∀ (b : CB) (x : α), b.WF →
      let r := f b x
      CB.Extends b r.1 ∧ r.1.WF ∧ r.2 < r.1.nextWire ∧ r.1.gates.length ≤ b.gates.length + B ∧
      (∀ inp, r.1.eval inp r.2 = true ↔ P x inp)) :
    ∀ (xs : List α) (b : CB), b.WF →
      let res := addMany f b xs
      CB.Extends b res.1 ∧
      res.1.WF ∧
      (∀ w ∈ res.2, w < res.1.nextWire) ∧
      res.2.length = xs.length ∧
      res.1.gates.length ≤ b.gates.length + xs.length * B ∧
      (∀ inp, (∀ w ∈ res.2, res.1.eval inp w = true) ↔ ∀ x ∈ xs, P x inp) := by
  intro xs
  induction xs with
  | nil =>
    intro b hbwf
    exact ⟨cb_extends_refl b, hbwf, (fun _ hm => by cases hm), rfl, by simp [addMany], fun _ => by simp [addMany]⟩
  | cons x rest ih =>
    intro b hbwf
    rcases hf b x hbwf with ⟨he1, hwf1, hlt1, hlen1, hev1⟩
    let r1 := f b x
    rcases ih r1.1 hwf1 with ⟨he2, hwf2, hw2, hcnt2, hlen2, hev2⟩
    let r2 := addMany f r1.1 rest
    refine ⟨cb_extends_trans he1 he2, hwf2, ?_, by simp only [addMany, List.length_cons]; exact congrArg Nat.succ hcnt2, ?_, fun inp => ?_⟩
    · intro w hw
      simp only [addMany] at hw
      rcases List.mem_cons.mp hw with rfl | hwr
      · exact Nat.lt_of_lt_of_le hlt1 (cb_extends_nextWire_le he2)
      · exact hw2 w hwr
    · simp only [addMany, List.length_cons, Nat.succ_mul]; dsimp only [r1, r2] at hlen2; omega
    · simp only [addMany, List.mem_cons]
      constructor
      · intro h y hy
        rcases hy with rfl | hyr
        · have hw := h r1.2 (Or.inl rfl)
          rw [cb_eval_of_extends he2 inp r1.2 hlt1] at hw
          exact (hev1 inp).mp hw
        · exact (hev2 inp).mp (fun w hw => h w (Or.inr hw)) y hyr
      · intro h w hw
        rcases hw with rfl | hwr
        · rw [cb_eval_of_extends he2 inp r1.2 hlt1]
          exact (hev1 inp).mpr (h x (Or.inl rfl))
        · exact (hev2 inp).mpr (fun y hy => h y (Or.inr hy)) w hwr

/-- All `(t, i)` grid pairs for `t < rows` and `i < cols`. -/
def gridPairs (rows cols : Nat) : List (Nat × Nat) :=
  (List.range rows).flatMap (fun t => (List.range cols).map (fun i => (t, i)))

theorem mem_gridPairs (rows cols t i : Nat) :
    (t, i) ∈ gridPairs rows cols ↔ t < rows ∧ i < cols := by
  simp only [gridPairs, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t', ht', i', hi', hpair⟩
    injection hpair with h1 h2; subst h1; subst h2; exact ⟨ht', hi'⟩
  · rintro ⟨ht, hi⟩
    exact ⟨t, ht, i, hi, rfl⟩

theorem gridPairs_length (rows cols : Nat) :
    (gridPairs rows cols).length = rows * cols := by
  unfold gridPairs
  have hgen : ∀ (L : List Nat), (L.flatMap (fun t => (List.range cols).map (fun i => (t, i)))).length = L.length * cols := by
    intro L; induction L with
    | nil => simp
    | cons _ xs ih => simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, List.length_cons, ih, Nat.succ_mul]; omega
  rw [hgen, List.length_range]

/-- **Complete Cook–Levin Tableau Circuit Builder (`cookLevinCB M x T`):**
    Compiles all 5 tableau constraint groups into a single well-formed DAG circuit of size `O((T + 1)^2)`! -/
def cookLevinCB (M : NTM) (x : List Nat) (T : Nat) : CB × Nat :=
  let b0 : CB := { numIn := tableauNumIn M T, gates := [] }
  -- 1. Symbol one-hot for all `(t, i) ∈ [0..T] × [0..T]`
  let rSym := addMany (fun b p => addExactlyOne b ((List.range M.A).map (fun a => symVar M T p.1 p.2 a)))
                b0 (gridPairs (T + 1) (T + 1))
  -- 2. Head one-hot for all `t ∈ [0..T]`
  let rHead := addMany (fun b t => addExactlyOne b ((List.range (T + 1)).map (fun i => headVar M T t i)))
                 rSym.1 (List.range (T + 1))
  -- 3. State one-hot for all `t ∈ [0..T]`
  let rState := addMany (fun b t => addExactlyOne b ((List.range M.Q).map (fun q => stateVar M T t q)))
                  rHead.1 (List.range (T + 1))
  -- 4. Initial config (`state 0 = 0`, `head 0 = 0`, `tape 0 i = initSym x i`) & Accept (`state T = 1`)
  let initWires := stateVar M T 0 0 :: headVar M T 0 0 :: stateVar M T T 1 ::
                   ((List.range (T + 1)).map (fun i => symVar M T 0 i (initSym x i)))
  -- 5. Local transition & frame constraints for all `(t, i) ∈ [0..T-1] × [0..T]`
  let rStep := addMany (fun b p => compileBExpr b (cellStepExpr M T p.1 p.2))
                 rState.1 (gridPairs T (T + 1))
  -- Conjoin all constraint wires!
  addAndList rStep.1 (rSym.2 ++ rHead.2 ++ rState.2 ++ initWires ++ rStep.2)

/-- **Cook–Levin `3-SAT` Formula (`cookLevin3Sat M x T`):**
    Composition of the quadratic tableau circuit `cookLevinCB` with linear Tseitin `tseitin3Sat`! -/
def cookLevin3Sat (M : NTM) (x : List Nat) (T : Nat) : CNF :=
  let res := cookLevinCB M x T
  tseitin3Sat res.1.numIn res.1.gates res.2

theorem cookLevin3Sat_is3CNF (M : NTM) (x : List Nat) (T : Nat) :
    Is3CNF (cookLevin3Sat M x T) :=
  tseitin3Sat_is3CNF _ _ _

/-- Helper: `addMany` restricted to a subset predicate `Dom x` and fixed input width `N`. -/
theorem addMany_props_dom {α : Type} (N : Nat) (Dom : α → Prop) (f : CB → α → CB × Nat) (B : Nat)
    (P : α → (Nat → Bool) → Prop)
    (hf : ∀ (b : CB) (x : α), Dom x → b.numIn = N → b.WF →
      let r := f b x
      CB.Extends b r.1 ∧ r.1.WF ∧ r.2 < r.1.nextWire ∧ r.1.gates.length ≤ b.gates.length + B ∧
      (∀ inp, r.1.eval inp r.2 = true ↔ P x inp)) :
    ∀ (xs : List α) (b : CB), (∀ x ∈ xs, Dom x) → b.numIn = N → b.WF →
      let res := addMany f b xs
      CB.Extends b res.1 ∧
      res.1.WF ∧
      (∀ w ∈ res.2, w < res.1.nextWire) ∧
      res.2.length = xs.length ∧
      res.1.gates.length ≤ b.gates.length + xs.length * B ∧
      (∀ inp, (∀ w ∈ res.2, res.1.eval inp w = true) ↔ ∀ x ∈ xs, P x inp) := by
  intro xs
  induction xs with
  | nil =>
    intro b _ _ hbwf
    exact ⟨cb_extends_refl b, hbwf, (fun _ hm => by cases hm), rfl, by simp [addMany], fun _ => by simp [addMany]⟩
  | cons x rest ih =>
    intro b hdom hbn hbwf
    rcases hf b x (hdom x List.mem_cons_self) hbn hbwf with ⟨he1, hwf1, hlt1, hlen1, hev1⟩
    let r1 := f b x
    have hr1n : r1.1.numIn = N := by rw [he1.1, hbn]
    rcases ih r1.1 (fun y hy => hdom y (List.mem_cons_of_mem x hy)) hr1n hwf1 with ⟨he2, hwf2, hw2, hcnt2, hlen2, hev2⟩
    let r2 := addMany f r1.1 rest
    refine ⟨cb_extends_trans he1 he2, hwf2, ?_, by simp only [addMany, List.length_cons]; exact congrArg Nat.succ hcnt2, ?_, fun inp => ?_⟩
    · intro w hw
      simp only [addMany] at hw
      rcases List.mem_cons.mp hw with rfl | hwr
      · exact Nat.lt_of_lt_of_le hlt1 (cb_extends_nextWire_le he2)
      · exact hw2 w hwr
    · simp only [addMany, List.length_cons, Nat.succ_mul]; dsimp only [r1, r2] at hlen2; omega
    · simp only [addMany, List.mem_cons]
      constructor
      · intro h y hy
        rcases hy with rfl | hyr
        · have hw := h r1.2 (Or.inl rfl)
          rw [cb_eval_of_extends he2 inp r1.2 hlt1] at hw
          exact (hev1 inp).mp hw
        · exact (hev2 inp).mp (fun w hw => h w (Or.inr hw)) y hyr
      · intro h w hw
        rcases hw with rfl | hwr
        · rw [cb_eval_of_extends he2 inp r1.2 hlt1]
          exact (hev1 inp).mpr (h x (Or.inl rfl))
        · exact (hev2 inp).mpr (fun y hy => h y (Or.inr hy)) w hwr

/-- Exact semantic & size specification of `cookLevinCB M x T`. -/
theorem cookLevinCB_props (M : NTM) (x : List Nat) (T : Nat)
    (hx : ∀ a ∈ x, a < M.A) :
    let res := cookLevinCB M x T
    res.1.numIn = tableauNumIn M T ∧
    res.1.WF ∧
    res.2 < res.1.nextWire ∧
    res.1.gates.length ≤ (T + 1) * (T + 1) * (3 * M.A + 3 * M.Q + localStepGateBound M + 20) + 10 ∧
    (∀ inp : Nat → Bool,
      res.1.eval inp res.2 = true ↔
      (∀ t ≤ T, ∀ i ≤ T, ∃ a < M.A, inp (symVar M T t i a) = true ∧ ∀ a' < M.A, inp (symVar M T t i a') = true → a' = a) ∧
      (∀ t ≤ T, ∃ i ≤ T, inp (headVar M T t i) = true ∧ ∀ i' ≤ T, inp (headVar M T t i') = true → i' = i) ∧
      (∀ t ≤ T, ∃ q < M.Q, inp (stateVar M T t q) = true ∧ ∀ q' < M.Q, inp (stateVar M T t q') = true → q' = q) ∧
      inp (stateVar M T 0 0) = true ∧
      inp (headVar M T 0 0) = true ∧
      inp (stateVar M T T 1) = true ∧
      (∀ i ≤ T, inp (symVar M T 0 i (initSym x i)) = true) ∧
      (∀ t < T, ∀ i ≤ T, (cellStepExpr M T t i).eval inp = true)) := by
  let b0 : CB := { numIn := tableauNumIn M T, gates := [] }
  have hb0_wf : b0.WF := trivial
  have hnum_lt_next : ∀ b : CB, b.numIn = tableauNumIn M T → tableauNumIn M T ≤ b.nextWire := by
    intro b hn; simp only [CB.nextWire, hn]; omega
  have heval_in : ∀ (b : CB) (inp : Nat → Bool) (w : Nat), b.numIn = tableauNumIn M T → w < tableauNumIn M T →
      b.eval inp w = inp w := by
    intro b inp w hn hw
    unfold CB.eval wireAssign
    rw [hn]; exact wireAssignFrom_lt (tableauNumIn M T) b.gates inp w hw
  have hcount_in : ∀ (b : CB) (inp : Nat → Bool) (ws : List Nat),
      b.numIn = tableauNumIn M T → (∀ w ∈ ws, w < tableauNumIn M T) →
      countTrue (b.eval inp) ws = countTrue inp ws := by
    intro b inp ws hn hws
    induction ws with
    | nil => rfl
    | cons w rest ih =>
      simp only [countTrue, heval_in b inp w hn (hws w List.mem_cons_self),
        ih (fun u hu => hws u (List.mem_cons_of_mem w hu))]
  -- 1. Symbol one-hot
  let rSym := addMany (fun b p => addExactlyOne b ((List.range M.A).map (fun a => symVar M T p.1 p.2 a)))
                b0 (gridPairs (T + 1) (T + 1))
  have hSym := addMany_props_dom (tableauNumIn M T)
    (fun p : Nat × Nat => p.1 ≤ T ∧ p.2 ≤ T)
    (fun b p => addExactlyOne b ((List.range M.A).map (fun a => symVar M T p.1 p.2 a)))
    (3 * M.A + 4)
    (fun p inp => ∃ a < M.A, inp (symVar M T p.1 p.2 a) = true ∧ ∀ a' < M.A, inp (symVar M T p.1 p.2 a') = true → a' = a)
    (fun b p hdom hn hbwf => by
      have hws_lt : ∀ w ∈ (List.range M.A).map (fun a => symVar M T p.1 p.2 a), w < tableauNumIn M T := by
        intro w hw; rcases List.mem_map.mp hw with ⟨a, ha, rfl⟩
        exact symVar_lt M T p.1 p.2 a hdom.1 hdom.2 (List.mem_range.mp ha)
      have hws_next : ∀ w ∈ (List.range M.A).map (fun a => symVar M T p.1 p.2 a), w < b.nextWire :=
        fun w hw => Nat.lt_of_lt_of_le (hws_lt w hw) (hnum_lt_next b hn)
      rcases addExactlyOne_props b _ hbwf hws_next with ⟨he, hwf, hlt, hlen, hev⟩
      refine ⟨he, hwf, hlt, ?_, fun inp => ?_⟩
      · rw [List.length_map, List.length_range] at hlen; rw [hlen]; exact Nat.le_refl _
      · rw [hev inp, hcount_in b inp _ hn hws_lt, countTrue_range_eq_one_iff])
    (gridPairs (T + 1) (T + 1)) b0
    (fun p hp => by have := (mem_gridPairs (T + 1) (T + 1) p.1 p.2).mp hp; exact ⟨by omega, by omega⟩)
    rfl hb0_wf
  rcases hSym with ⟨heSym, hwfSym, hwSym, hcntSym, hlenSym, hevSym⟩
  have hnSym : rSym.1.numIn = tableauNumIn M T := heSym.1
  -- 2. Head one-hot
  let rHead := addMany (fun b t => addExactlyOne b ((List.range (T + 1)).map (fun i => headVar M T t i)))
                 rSym.1 (List.range (T + 1))
  have hHead := addMany_props_dom (tableauNumIn M T)
    (fun t : Nat => t ≤ T)
    (fun b t => addExactlyOne b ((List.range (T + 1)).map (fun i => headVar M T t i)))
    (3 * (T + 1) + 4)
    (fun t inp => ∃ i < T + 1, inp (headVar M T t i) = true ∧ ∀ i' < T + 1, inp (headVar M T t i') = true → i' = i)
    (fun b t ht hn hbwf => by
      have hws_lt : ∀ w ∈ (List.range (T + 1)).map (fun i => headVar M T t i), w < tableauNumIn M T := by
        intro w hw; rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
        exact headVar_lt M T t i ht (by have := List.mem_range.mp hi; omega)
      have hws_next : ∀ w ∈ (List.range (T + 1)).map (fun i => headVar M T t i), w < b.nextWire :=
        fun w hw => Nat.lt_of_lt_of_le (hws_lt w hw) (hnum_lt_next b hn)
      rcases addExactlyOne_props b _ hbwf hws_next with ⟨he, hwf, hlt, hlen, hev⟩
      refine ⟨he, hwf, hlt, ?_, fun inp => ?_⟩
      · rw [List.length_map, List.length_range] at hlen; rw [hlen]; exact Nat.le_refl _
      · rw [hev inp, hcount_in b inp _ hn hws_lt, countTrue_range_eq_one_iff])
    (List.range (T + 1)) rSym.1
    (fun t ht => by have := List.mem_range.mp ht; omega)
    hnSym hwfSym
  rcases hHead with ⟨heHead, hwfHead, hwHead, hcntHead, hlenHead, hevHead⟩
  have hnHead : rHead.1.numIn = tableauNumIn M T := by rw [heHead.1, hnSym]
  -- 3. State one-hot
  let rState := addMany (fun b t => addExactlyOne b ((List.range M.Q).map (fun q => stateVar M T t q)))
                  rHead.1 (List.range (T + 1))
  have hState := addMany_props_dom (tableauNumIn M T)
    (fun t : Nat => t ≤ T)
    (fun b t => addExactlyOne b ((List.range M.Q).map (fun q => stateVar M T t q)))
    (3 * M.Q + 4)
    (fun t inp => ∃ q < M.Q, inp (stateVar M T t q) = true ∧ ∀ q' < M.Q, inp (stateVar M T t q') = true → q' = q)
    (fun b t ht hn hbwf => by
      have hws_lt : ∀ w ∈ (List.range M.Q).map (fun q => stateVar M T t q), w < tableauNumIn M T := by
        intro w hw; rcases List.mem_map.mp hw with ⟨q, hq, rfl⟩
        exact stateVar_lt M T t q ht (List.mem_range.mp hq)
      have hws_next : ∀ w ∈ (List.range M.Q).map (fun q => stateVar M T t q), w < b.nextWire :=
        fun w hw => Nat.lt_of_lt_of_le (hws_lt w hw) (hnum_lt_next b hn)
      rcases addExactlyOne_props b _ hbwf hws_next with ⟨he, hwf, hlt, hlen, hev⟩
      refine ⟨he, hwf, hlt, ?_, fun inp => ?_⟩
      · rw [List.length_map, List.length_range] at hlen; rw [hlen]; exact Nat.le_refl _
      · rw [hev inp, hcount_in b inp _ hn hws_lt, countTrue_range_eq_one_iff])
    (List.range (T + 1)) rHead.1
    (fun t ht => by have := List.mem_range.mp ht; omega)
    hnHead hwfHead
  rcases hState with ⟨heState, hwfState, hwState, hcntState, hlenState, hevState⟩
  have hnState : rState.1.numIn = tableauNumIn M T := by rw [heState.1, hnHead]
  -- 5. Local transition & frame step constraints
  let rStep := addMany (fun b p => compileBExpr b (cellStepExpr M T p.1 p.2))
                 rState.1 (gridPairs T (T + 1))
  have hStep := addMany_props_dom (tableauNumIn M T)
    (fun p : Nat × Nat => p.1 < T ∧ p.2 ≤ T)
    (fun b p => compileBExpr b (cellStepExpr M T p.1 p.2))
    (localStepGateBound M)
    (fun p inp => (cellStepExpr M T p.1 p.2).eval inp = true)
    (fun b p hdom hn hbwf => by
      have hwfE : (cellStepExpr M T p.1 p.2).WF (tableauNumIn M T) := cellStepExpr_wf M T p.1 p.2 hdom.1 hdom.2
      have hwfE' : (cellStepExpr M T p.1 p.2).WF b.nextWire := bExpr_wf_mono (hnum_lt_next b hn) _ hwfE
      rcases compileBExpr_props (cellStepExpr M T p.1 p.2) b hbwf hwfE' with ⟨he, hwf, hlt, hlen, hev⟩
      have hsz := cellStepExpr_size_le M T p.1 p.2
      refine ⟨he, hwf, hlt, ?_, fun inp => ?_⟩
      · rw [hlen]; exact Nat.add_le_add_left hsz _
      · rw [hev inp, bExpr_eval_congr _ hwfE (b.eval inp) inp (fun w hw => heval_in b inp w hn hw)])
    (gridPairs T (T + 1)) rState.1
    (fun p hp => by have := (mem_gridPairs T (T + 1) p.1 p.2).mp hp; exact ⟨this.1, by omega⟩)
    hnState hwfState
  rcases hStep with ⟨heStep, hwfStep, hwStep, hcntStep, hlenStep, hevStep⟩
  have hnStep : rStep.1.numIn = tableauNumIn M T := by rw [heStep.1, hnState]
  -- 4. Init wires well-formedness
  let initWires := stateVar M T 0 0 :: headVar M T 0 0 :: stateVar M T T 1 ::
                   ((List.range (T + 1)).map (fun i => symVar M T 0 i (initSym x i)))
  have hinit_lt : ∀ w ∈ initWires, w < tableauNumIn M T := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw1
    · exact stateVar_lt M T 0 0 (by omega) (by have := M.hQ; omega)
    · rcases List.mem_cons.mp hw1 with rfl | hw2
      · exact headVar_lt M T 0 0 (by omega) (by omega)
      · rcases List.mem_cons.mp hw2 with rfl | hw3
        · exact stateVar_lt M T T 1 (by omega) (by have := M.hQ; omega)
        · rcases List.mem_map.mp hw3 with ⟨i, hi, rfl⟩
          have hilt := List.mem_range.mp hi
          have hsym_lt : initSym x i < M.A := by
            unfold initSym
            by_cases hix : i < x.length
            · have hmem : ∀ (L : List Nat) (j : Nat), j < L.length → L.getD j 0 ∈ L := by
                intro L j; induction L generalizing j with
                | nil => intro hj; simp at hj
                | cons a rest ihL =>
                  intro hj; cases j with
                  | zero => exact List.mem_cons_self
                  | succ j' => exact List.mem_cons_of_mem a (ihL j' (by simp at hj; omega))
              exact hx _ (hmem x i hix)
            · have hout : ∀ (L : List Nat) (j : Nat), ¬(j < L.length) → L.getD j 0 = 0 := by
                intro L j; induction L generalizing j with
                | nil => intro _; rfl
                | cons _ rest ihL =>
                  intro hj; cases j with
                  | zero => simp at hj
                  | succ j' => exact ihL j' (by simp at hj; omega)
              rw [hout x i hix]; have := M.hA; omega
          exact symVar_lt M T 0 i (initSym x i) (by omega) (by omega) hsym_lt
  -- Combine all wires via `addAndList`!
  let allWires := rSym.2 ++ rHead.2 ++ rState.2 ++ initWires ++ rStep.2
  have heSym_Step : CB.Extends rSym.1 rStep.1 := cb_extends_trans heHead (cb_extends_trans heState heStep)
  have heHead_Step : CB.Extends rHead.1 rStep.1 := cb_extends_trans heState heStep
  have hall_lt : ∀ w ∈ allWires, w < rStep.1.nextWire := by
    intro w hw
    simp only [allWires, List.mem_append] at hw
    rcases hw with (((h1 | h2) | h3) | h4) | h5
    · exact Nat.lt_of_lt_of_le (hwSym w h1) (cb_extends_nextWire_le heSym_Step)
    · exact Nat.lt_of_lt_of_le (hwHead w h2) (cb_extends_nextWire_le heHead_Step)
    · exact Nat.lt_of_lt_of_le (hwState w h3) (cb_extends_nextWire_le heStep)
    · exact Nat.lt_of_lt_of_le (hinit_lt w h4) (hnum_lt_next rStep.1 hnStep)
    · exact hwStep w h5
  rcases addAndList_props allWires rStep.1 hwfStep hall_lt with ⟨heAnd, hwfAnd, hltAnd, hlenAnd, hevAnd⟩
  have hnAnd : (addAndList rStep.1 allWires).1.numIn = tableauNumIn M T := by rw [heAnd.1, hnStep]
  -- Gate count arithmetic: strictly quadratic in `(T + 1)`!
  have hgate_bound : (addAndList rStep.1 allWires).1.gates.length ≤
      (T + 1) * (T + 1) * (3 * M.A + 3 * M.Q + localStepGateBound M + 20) + 10 := by
    rw [gridPairs_length] at hlenSym hcntSym hlenStep hcntStep
    rw [List.length_range] at hlenHead hcntHead hlenState hcntState
    have hTle : T + 1 ≤ (T + 1) * (T + 1) := Nat.le_mul_of_pos_right (T + 1) (by omega)
    have hTTle : T * (T + 1) ≤ (T + 1) * (T + 1) := Nat.mul_le_mul_right (T + 1) (by omega)
    have hb0g : b0.gates.length = 0 := rfl
    have hSymG : rSym.1.gates.length ≤ (T + 1) * (T + 1) * (3 * M.A + 4) := by
      have : rSym.1.gates.length ≤ b0.gates.length + (T + 1) * (T + 1) * (3 * M.A + 4) := hlenSym
      omega
    have hHeadG : rHead.1.gates.length ≤ rSym.1.gates.length + (T + 1) * (3 * (T + 1) + 4) := hlenHead
    have hStateG : rState.1.gates.length ≤ rHead.1.gates.length + (T + 1) * (3 * M.Q + 4) := hlenState
    have hStepG : rStep.1.gates.length ≤ rState.1.gates.length + T * (T + 1) * localStepGateBound M := hlenStep
    have hAndG : (addAndList rStep.1 allWires).1.gates.length ≤ rStep.1.gates.length + allWires.length + 1 := hlenAnd
    have hSymC : rSym.2.length = (T + 1) * (T + 1) := hcntSym
    have hHeadC : rHead.2.length = T + 1 := hcntHead
    have hStateC : rState.2.length = T + 1 := hcntState
    have hStepC : rStep.2.length = T * (T + 1) := hcntStep
    have hall_len : allWires.length ≤ 2 * ((T + 1) * (T + 1)) + 3 * (T + 1) + 3 := by
      simp only [allWires, initWires, List.length_append, List.length_cons, List.length_map, List.length_range,
        hSymC, hHeadC, hStateC, hStepC]
      omega
    have hhead_mul : (T + 1) * (3 * (T + 1) + 4) = 3 * ((T + 1) * (T + 1)) + 4 * (T + 1) := by
      rw [Nat.mul_add]; ac_rfl
    have hstate_mul : (T + 1) * (3 * M.Q + 4) ≤ (T + 1) * (T + 1) * (3 * M.Q + 4) :=
      Nat.mul_le_mul_right (3 * M.Q + 4) hTle
    have hstep_mul : T * (T + 1) * localStepGateBound M ≤ (T + 1) * (T + 1) * localStepGateBound M :=
      Nat.mul_le_mul_right (localStepGateBound M) hTTle
    have h4T : 4 * (T + 1) ≤ 4 * ((T + 1) * (T + 1)) := Nat.mul_le_mul_left 4 hTle
    have h3T : 3 * (T + 1) ≤ 3 * ((T + 1) * (T + 1)) := Nat.mul_le_mul_left 3 hTle
    have hdist : (T + 1) * (T + 1) * (3 * M.A + 3 * M.Q + localStepGateBound M + 20) =
        (T + 1) * (T + 1) * (3 * M.A + 4) +
        (T + 1) * (T + 1) * (3 * M.Q + 4) +
        (T + 1) * (T + 1) * localStepGateBound M +
        12 * ((T + 1) * (T + 1)) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have : (T + 1) * (T + 1) * (3 * M.A + 4) = (T + 1) * (T + 1) * (3 * M.A) + (T + 1) * (T + 1) * 4 := Nat.mul_add _ _ _
      have : (T + 1) * (T + 1) * (3 * M.Q + 4) = (T + 1) * (T + 1) * (3 * M.Q) + (T + 1) * (T + 1) * 4 := Nat.mul_add _ _ _
      have : (T + 1) * (T + 1) * 20 = (T + 1) * (T + 1) * 4 + (T + 1) * (T + 1) * 4 + 12 * ((T + 1) * (T + 1)) := by
        rw [Nat.mul_comm 12]; rw [← Nat.mul_add, ← Nat.mul_add]
      omega
    omega
  refine ⟨hnAnd, hwfAnd, hltAnd, hgate_bound, fun inp => ?_⟩
  change (addAndList rStep.1 allWires).1.eval inp (addAndList rStep.1 allWires).2 = true ↔ _
  rw [hevAnd inp]
  -- Split `∀ w ∈ allWires, rStep.1.eval inp w = true` into the 5 groups!
  have hsplit : (∀ w ∈ allWires, rStep.1.eval inp w = true) ↔
      (∀ w ∈ rSym.2, rSym.1.eval inp w = true) ∧
      (∀ w ∈ rHead.2, rHead.1.eval inp w = true) ∧
      (∀ w ∈ rState.2, rState.1.eval inp w = true) ∧
      (∀ w ∈ initWires, inp w = true) ∧
      (∀ w ∈ rStep.2, rStep.1.eval inp w = true) := by
    constructor
    · intro h
      refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
      · rw [← cb_eval_of_extends heSym_Step inp w (hwSym w hw)]
        exact h w (by simp [allWires, hw])
      · rw [← cb_eval_of_extends heHead_Step inp w (hwHead w hw)]
        exact h w (by simp [allWires, hw])
      · rw [← cb_eval_of_extends heStep inp w (hwState w hw)]
        exact h w (by simp [allWires, hw])
      · rw [← heval_in rStep.1 inp w hnStep (hinit_lt w hw)]
        exact h w (by simp [allWires, hw])
      · exact h w (by simp [allWires, hw])
    · rintro ⟨h1, h2, h3, h4, h5⟩ w hw
      simp only [allWires, List.mem_append] at hw
      rcases hw with (((hm1 | hm2) | hm3) | hm4) | hm5
      · rw [cb_eval_of_extends heSym_Step inp w (hwSym w hm1)]; exact h1 w hm1
      · rw [cb_eval_of_extends heHead_Step inp w (hwHead w hm2)]; exact h2 w hm2
      · rw [cb_eval_of_extends heStep inp w (hwState w hm3)]; exact h3 w hm3
      · rw [heval_in rStep.1 inp w hnStep (hinit_lt w hm4)]; exact h4 w hm4
      · exact h5 w hm5
  rw [hsplit, hevSym inp, hevHead inp, hevState inp, hevStep inp]
  constructor
  · rintro ⟨hsym, hhead, hstate, hinit, hstep⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht i hi
      exact hsym (t, i) ((mem_gridPairs (T + 1) (T + 1) t i).mpr ⟨by omega, by omega⟩)
    · intro t ht
      rcases hhead t (List.mem_range.mpr (by omega)) with ⟨i, hi, hit, huniq⟩
      exact ⟨i, by omega, hit, fun i' hi' hi't => huniq i' (by omega) hi't⟩
    · intro t ht
      exact hstate t (List.mem_range.mpr (by omega))
    · exact hinit (stateVar M T 0 0) List.mem_cons_self
    · exact hinit (headVar M T 0 0) (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hinit (stateVar M T T 1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · intro i hi
      exact hinit (symVar M T 0 i (initSym x i))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))))
    · intro t ht i hi
      exact hstep (t, i) ((mem_gridPairs T (T + 1) t i).mpr ⟨ht, by omega⟩)
  · rintro ⟨hsym, hhead, hstate, hi0, hh0, hacc, hitape, hstep⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have := (mem_gridPairs (T + 1) (T + 1) p.1 p.2).mp hp
      exact hsym p.1 (by omega) p.2 (by omega)
    · intro t ht
      rcases hhead t (by have := List.mem_range.mp ht; omega) with ⟨i, hi, hit, huniq⟩
      exact ⟨i, by omega, hit, fun i' hi' hi't => huniq i' (by omega) hi't⟩
    · intro t ht
      exact hstate t (by have := List.mem_range.mp ht; omega)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw1
      · exact hi0
      · rcases List.mem_cons.mp hw1 with rfl | hw2
        · exact hh0
        · rcases List.mem_cons.mp hw2 with rfl | hw3
          · exact hacc
          · rcases List.mem_map.mp hw3 with ⟨i, hi, rfl⟩
            exact hitape i (by have := List.mem_range.mp hi; omega)
    · intro p hp
      have := (mem_gridPairs T (T + 1) p.1 p.2).mp hp
      exact hstep p.1 this.1 p.2 (by omega)

/-- **Quadratic Clause Bound for `cookLevin3Sat` (`O((T + 1)^2)` 3-SAT clauses!):** -/
theorem cookLevin3Sat_quadratic_size (M : NTM) (x : List Nat) (T : Nat)
    (hx : ∀ a ∈ x, a < M.A) :
    (cookLevin3Sat M x T).length ≤
      4 * ((T + 1) * (T + 1) * (3 * M.A + 3 * M.Q + localStepGateBound M + 20) + 10) + 1 := by
  have h1 := tseitin3Sat_clause_bound (cookLevinCB M x T).1.numIn (cookLevinCB M x T).1.gates (cookLevinCB M x T).2
  have h2 : (cookLevinCB M x T).1.gates.length ≤
      (T + 1) * (T + 1) * (3 * M.A + 3 * M.Q + localStepGateBound M + 20) + 10 := (cookLevinCB_props M x T hx).2.2.2.1
  dsimp only [cookLevin3Sat]
  omega

/-- Helper: extract the unique `k < bound` satisfying a boolean predicate `p`. -/
def findUnique (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => if p m then m else findUnique p m

theorem findUnique_spec (p : Nat → Bool) :
    ∀ (m k : Nat), k < m → p k = true → (∀ j < m, p j = true → j = k) →
      findUnique p m = k := by
  intro m
  induction m with
  | zero => intro k hk; omega
  | succ m' ih =>
    intro k hk hpk huniq
    simp only [findUnique]
    cases hm : p m'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hkm : k ≠ m' := fun heq => by subst heq; rw [hm] at hpk; cases hpk
      exact ih k (by omega) hpk (fun j hj hpj => huniq j (by omega) hpj)
    · simp only [↓reduceIte]
      exact huniq m' (by omega) hm

/-- **Theorem 2 (Cook–Levin Theorem — 1-Tape NTM to `3-SAT` Exact Equisatisfiability):**
    For EVERY 1-tape NTM `M`, input `x` (`∀ a ∈ x, a < M.A`), and time bound `T`:
    `cookLevin3Sat M x T` is a `3-CNF` of size `O((T + 1)^2)` such that
    **`NTMAcceptsIn M x T ↔ ∃ α : Nat → Bool, evalCNF α (cookLevin3Sat M x T) = true`**! -/
theorem cook_levin_ntm_to_3sat (M : NTM) (x : List Nat) (T : Nat)
    (hx : ∀ a ∈ x, a < M.A) :
    NTMAcceptsIn M x T ↔
    ∃ α : Nat → Bool, evalCNF α (cookLevin3Sat M x T) = true := by
  rcases cookLevinCB_props M x T hx with ⟨hnum, hwf, hout, _, hspec⟩
  unfold cookLevin3Sat
  rw [← tseitin3Sat_equisatisfiable _ _ _ hwf hout]
  constructor
  · -- Forward: Accepting NTM run `run` -> satisfying tableau assignment `runToInp M T run`!
    rintro ⟨run, hq0, hh0, ht0, hsteps, hacc⟩
    have hbounds : ∀ t ≤ T, (run t).state < M.Q ∧ (run t).head ≤ T ∧ ∀ i ≤ T, (run t).tape i < M.A := by
      intro t ht
      by_cases hT0 : T = 0
      · have ht0eq : t = 0 := by omega
        subst ht0eq
        refine ⟨by rw [hq0]; have := M.hQ; omega, by rw [hh0]; omega, fun i hi => ?_⟩
        rw [ht0 i hi]; unfold initSym
        by_cases hix : i < x.length
        · have hmem : ∀ (L : List Nat) (j : Nat), j < L.length → L.getD j 0 ∈ L := by
            intro L j; induction L generalizing j with
            | nil => intro hj; simp at hj
            | cons a rest ihL =>
              intro hj; cases j with
              | zero => exact List.mem_cons_self
              | succ j' => exact List.mem_cons_of_mem a (ihL j' (by simp at hj; omega))
          exact hx _ (hmem x i hix)
        · have hout' : ∀ (L : List Nat) (j : Nat), ¬(j < L.length) → L.getD j 0 = 0 := by
            intro L j; induction L generalizing j with
            | nil => intro _; rfl
            | cons _ rest ihL =>
              intro hj; cases j with
              | zero => simp at hj
              | succ j' => exact ihL j' (by simp at hj; omega)
          rw [hout' x i hix]; have := M.hA; omega
      · by_cases htT : t < T
        · have hs := hsteps t htT
          exact ⟨hs.1, hs.2.2.1, fun i hi => (hs.2.2.2.2.1 i hi).1⟩
        · have hteq : t = T := by omega
          subst t
          have hs := hsteps (T - 1) (by omega)
          have hT1 : T - 1 + 1 = T := by omega
          rw [hT1] at hs
          exact ⟨hs.2.1, hs.2.2.2.1, fun i hi => (hs.2.2.2.2.1 i hi).2⟩
    refine ⟨runToInp M T run, ?_⟩
    change (cookLevinCB M x T).1.eval (runToInp M T run) (cookLevinCB M x T).2 = true
    rw [hspec (runToInp M T run)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht i hi
      refine ⟨(run t).tape i, (hbounds t ht).2.2 i hi, ?_, ?_⟩
      · rw [runToInp_symVar M T run t i _ ht hi ((hbounds t ht).2.2 i hi)]; simp
      · intro a' ha' htrue
        rw [runToInp_symVar M T run t i a' ht hi ha'] at htrue
        exact (of_decide_eq_true htrue).symm
    · intro t ht
      refine ⟨(run t).head, (hbounds t ht).2.1, ?_, ?_⟩
      · rw [runToInp_headVar M T run t _ ht (hbounds t ht).2.1]; simp
      · intro i' hi' htrue
        rw [runToInp_headVar M T run t i' ht hi'] at htrue
        exact (of_decide_eq_true htrue).symm
    · intro t ht
      refine ⟨(run t).state, (hbounds t ht).1, ?_, ?_⟩
      · rw [runToInp_stateVar M T run t _ (hbounds t ht).1]; simp
      · intro q' hq' htrue
        rw [runToInp_stateVar M T run t q' hq'] at htrue
        exact (of_decide_eq_true htrue).symm
    · rw [runToInp_stateVar M T run 0 0 (by have := M.hQ; omega), hq0]; rfl
    · rw [runToInp_headVar M T run 0 0 (by omega) (by omega), hh0]; rfl
    · rw [runToInp_stateVar M T run T 1 (by have := M.hQ; omega), hacc]; rfl
    · intro i hi
      have hiA : initSym x i < M.A := by rw [← ht0 i hi]; exact (hbounds 0 (by omega)).2.2 i hi
      rw [runToInp_symVar M T run 0 i (initSym x i) (by omega) hi hiA, ht0 i hi]; simp
    · intro t ht i hi
      have hs := hsteps t ht
      simp only [cellStepExpr, BExpr.eval, Bool.and_eq_true]
      constructor
      · -- Frame constraint
        unfold frameExpr
        rw [eval_bImp]
        intro hnothead
        simp only [BExpr.eval, Bool.not_eq_true', runToInp_headVar M T run t i (by omega) hi,
          decide_eq_false_iff_not] at hnothead
        rw [eval_bigAnd]
        intro e he
        rcases List.mem_map.mp he with ⟨a, ha, rfl⟩
        have ha' := List.mem_range.mp ha
        rw [eval_bIff]
        simp only [BExpr.eval, runToInp_symVar M T run t i a (by omega) hi ha',
          runToInp_symVar M T run (t + 1) i a (by omega) hi ha']
        rw [hs.2.2.2.2.2.2 i hi (Ne.symm hnothead)]
      · -- Active-head transition constraint
        unfold activeExpr
        rw [eval_bImp]
        intro hhead
        simp only [BExpr.eval, runToInp_headVar M T run t i (by omega) hi, decide_eq_true_eq] at hhead
        rw [eval_bigOr]
        rcases hs.2.2.2.2.2.1 with ⟨dir, hdir3, htr, hmv⟩
        rw [hhead] at htr hmv
        let q := (run t).state
        let a := (run t).tape i
        let q' := (run (t + 1)).state
        let a' := (run (t + 1)).tape i
        have hq : q < M.Q := hs.1
        have ha : a < M.A := (hs.2.2.2.2.1 i hi).1
        have hq' : q' < M.Q := hs.2.1
        have ha' : a' < M.A := (hs.2.2.2.2.1 i hi).2
        have hmv_le : moveHead i dir ≤ T := by rw [← hmv]; exact hs.2.2.2.1
        let target := BExpr.and (BExpr.wire (stateVar M T t q))
          (BExpr.and (BExpr.wire (symVar M T t i a))
            (BExpr.and (BExpr.wire (stateVar M T (t + 1) q'))
              (BExpr.and (BExpr.wire (symVar M T (t + 1) i a'))
                (BExpr.wire (headVar M T (t + 1) (moveHead i dir))))))
        refine ⟨target, ?_, ?_⟩
        · unfold validTransExprs
          refine List.mem_flatMap.mpr ⟨q, List.mem_range.mpr hq,
            List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha,
              List.mem_flatMap.mpr ⟨q', List.mem_range.mpr hq',
                List.mem_flatMap.mpr ⟨a', List.mem_range.mpr ha',
                  List.mem_filterMap.mpr ⟨dir, List.mem_range.mpr hdir3, ?_⟩⟩⟩⟩⟩
          simp [q, a, q', a', htr, hmv_le, target]
        · simp only [target, BExpr.eval, Bool.and_eq_true,
            runToInp_stateVar M T run t q hq,
            runToInp_symVar M T run t i a (by omega) hi ha,
            runToInp_stateVar M T run (t + 1) q' hq',
            runToInp_symVar M T run (t + 1) i a' (by omega) hi ha',
            runToInp_headVar M T run (t + 1) (moveHead i dir) (by omega) hmv_le]
          exact ⟨by simp [q], by simp [a], by simp [q'], by simp [a'], by simp [hmv]⟩
  · -- Backward: Satisfying circuit input `inp` -> explicit accepting NTM run `run`!
    rintro ⟨inp, hsat⟩
    change (cookLevinCB M x T).1.eval inp (cookLevinCB M x T).2 = true at hsat
    rcases (hspec inp).mp hsat with ⟨hsym, hhead, hstate, hi0, hh0, hacc, hitape, hstep⟩
    -- Decode `(state, head, tape)` constructively using `findUnique`!
    let run : Nat → Config := fun t =>
      { state := findUnique (fun q => inp (stateVar M T t q)) M.Q
        head  := findUnique (fun i => inp (headVar M T t i)) (T + 1)
        tape  := fun i => findUnique (fun a => inp (symVar M T t i a)) M.A }
    have hrun_state : ∀ t ≤ T, (run t).state < M.Q ∧ inp (stateVar M T t (run t).state) = true ∧
        ∀ q < M.Q, inp (stateVar M T t q) = true → q = (run t).state := by
      intro t ht
      rcases hstate t ht with ⟨q, hq, hqt, huniq⟩
      have heq : (run t).state = q := findUnique_spec _ M.Q q hq hqt huniq
      rw [heq]; exact ⟨hq, hqt, huniq⟩
    have hrun_head : ∀ t ≤ T, (run t).head ≤ T ∧ inp (headVar M T t (run t).head) = true ∧
        ∀ i ≤ T, inp (headVar M T t i) = true → i = (run t).head := by
      intro t ht
      rcases hhead t ht with ⟨i, hi, hit, huniq⟩
      have heq : (run t).head = i := findUnique_spec _ (T + 1) i (by omega) hit (fun j hj => huniq j (by omega))
      rw [heq]; exact ⟨hi, hit, huniq⟩
    have hrun_tape : ∀ t ≤ T, ∀ i ≤ T, (run t).tape i < M.A ∧ inp (symVar M T t i ((run t).tape i)) = true ∧
        ∀ a < M.A, inp (symVar M T t i a) = true → a = (run t).tape i := by
      intro t ht i hi
      rcases hsym t ht i hi with ⟨a, ha, hat, huniq⟩
      have heq : (run t).tape i = a := findUnique_spec _ M.A a ha hat huniq
      rw [heq]; exact ⟨ha, hat, huniq⟩
    refine ⟨run, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((hrun_state 0 (by omega)).2.2 0 (by have := M.hQ; omega) hi0).symm
    · exact ((hrun_head 0 (by omega)).2.2 0 (by omega) hh0).symm
    · intro i hi
      have hiA : initSym x i < M.A := by
        unfold initSym
        by_cases hix : i < x.length
        · have hmem : ∀ (L : List Nat) (j : Nat), j < L.length → L.getD j 0 ∈ L := by
            intro L j; induction L generalizing j with
            | nil => intro hj; simp at hj
            | cons a rest ihL =>
              intro hj; cases j with
              | zero => exact List.mem_cons_self
              | succ j' => exact List.mem_cons_of_mem a (ihL j' (by simp at hj; omega))
          exact hx _ (hmem x i hix)
        · have hout' : ∀ (L : List Nat) (j : Nat), ¬(j < L.length) → L.getD j 0 = 0 := by
            intro L j; induction L generalizing j with
            | nil => intro _; rfl
            | cons _ rest ihL =>
              intro hj; cases j with
              | zero => simp at hj
              | succ j' => exact ihL j' (by simp at hj; omega)
          rw [hout' x i hix]; have := M.hA; omega
      exact ((hrun_tape 0 (by omega) i hi).2.2 (initSym x i) hiA (hitape i hi)).symm
    · intro t ht
      have hq1 := hrun_state t (by omega)
      have hq2 := hrun_state (t + 1) (by omega)
      have hh1 := hrun_head t (by omega)
      have hh2 := hrun_head (t + 1) (by omega)
      refine ⟨hq1.1, hq2.1, hh1.1, hh2.1,
        fun i hi => ⟨(hrun_tape t (by omega) i hi).1, (hrun_tape (t + 1) (by omega) i hi).1⟩, ?_, ?_⟩
      · -- Active transition at `i := (run t).head`
        have hstep_act := (Bool.and_eq_true _ _ |>.mp (hstep t ht (run t).head hh1.1)).2
        have hor := (eval_bImp inp _ _).mp hstep_act hh1.2.1
        rcases (eval_bigOr inp _).mp hor with ⟨e, he, het⟩
        unfold validTransExprs at he
        rcases List.mem_flatMap.mp he with ⟨q, hq, he1⟩
        rcases List.mem_flatMap.mp he1 with ⟨a, ha, he2⟩
        rcases List.mem_flatMap.mp he2 with ⟨q', hq', he3⟩
        rcases List.mem_flatMap.mp he3 with ⟨a', ha', he4⟩
        rcases List.mem_filterMap.mp he4 with ⟨dir, hdir, hopt⟩
        cases hcond : (M.trans q a q' a' dir && decide (moveHead (run t).head dir ≤ T))
        · rw [hcond] at hopt; simp at hopt
        · rw [hcond] at hopt; simp only [↓reduceIte, Option.some.injEq] at hopt
          subst hopt
          simp only [BExpr.eval, Bool.and_eq_true] at het
          rcases het with ⟨htq, hta, htq', hta', htmv⟩
          have hcond_t := Bool.and_eq_true _ _ |>.mp hcond
          have htr := hcond_t.1
          have hmv_le : moveHead (run t).head dir ≤ T := of_decide_eq_true hcond_t.2
          have eq_q : q = (run t).state := hq1.2.2 q (List.mem_range.mp hq) htq
          have eq_a : a = (run t).tape (run t).head := (hrun_tape t (by omega) (run t).head hh1.1).2.2 a (List.mem_range.mp ha) hta
          have eq_q' : q' = (run (t + 1)).state := hq2.2.2 q' (List.mem_range.mp hq') htq'
          have eq_a' : a' = (run (t + 1)).tape (run t).head := (hrun_tape (t + 1) (by omega) (run t).head hh1.1).2.2 a' (List.mem_range.mp ha') hta'
          have eq_mv : moveHead (run t).head dir = (run (t + 1)).head := hh2.2.2 (moveHead (run t).head dir) hmv_le htmv
          rw [eq_q, eq_a, eq_q', eq_a'] at htr
          exact ⟨dir, List.mem_range.mp hdir, htr, eq_mv.symm⟩
      · -- Frame axiom at `i ≠ (run t).head`
        intro i hi hne
        have hstep_fr := (Bool.and_eq_true _ _ |>.mp (hstep t ht i hi)).1
        have hnot_head : inp (headVar M T t i) = false := by
          cases hb : inp (headVar M T t i)
          · rfl
          · exfalso; exact hne (hh1.2.2 i hi hb)
        have hand := (eval_bImp inp _ _).mp hstep_fr (by simp [BExpr.eval, hnot_head])
        have ht1 := hrun_tape t (by omega) i hi
        have ht2 := hrun_tape (t + 1) (by omega) i hi
        have hiff := (eval_bigAnd inp _).mp hand
          (bIff (BExpr.wire (symVar M T t i ((run t).tape i))) (BExpr.wire (symVar M T (t + 1) i ((run t).tape i))))
          (List.mem_map.mpr ⟨(run t).tape i, List.mem_range.mpr ht1.1, rfl⟩)
        have heq_b : inp (symVar M T t i ((run t).tape i)) = inp (symVar M T (t + 1) i ((run t).tape i)) :=
          (eval_bIff inp _ _).mp hiff
        rw [ht1.2.1] at heq_b
        exact (ht2.2.2 ((run t).tape i) ht1.1 heq_b.symm).symm
    · exact ((hrun_state T (by omega)).2.2 1 (by have := M.hQ; omega) hacc).symm

/-! ==========================================================================
    SECTION 4: KERNEL-VERIFIED CONCRETE NTM WITNESSES (SAT & UNSAT)
    ========================================================================== -/

/-- Concrete 2-state, 2-symbol NTM deciding whether input `x` contains a `1`:
    - In state `0` reading `0`: stay in `0`, keep `0`, move Right (`dir = 2`)
    - In state `0` reading `1`: jump to accept state `1`, keep `1`, Stay (`dir = 1`)
    - In state `1`: self-loop keeping symbol and Stay (`dir = 1`) -/
def scanOneNTM : NTM where
  Q := 2
  A := 2
  hQ := by omega
  hA := by omega
  trans := fun q a q' a' dir =>
    (q == 0 && a == 0 && q' == 0 && a' == 0 && dir == 2) ||
    (q == 0 && a == 1 && q' == 1 && a' == 1 && dir == 1) ||
    (q == 1 && q' == 1 && a' == a && dir == 1)

theorem sampleNTM_accepts_3sat_sat :
    Is3CNF (cookLevin3Sat scanOneNTM [0, 1] 2) ∧
    ∃ α : Nat → Bool, evalCNF α (cookLevin3Sat scanOneNTM [0, 1] 2) = true := by
  refine ⟨cookLevin3Sat_is3CNF _ _ _, (cook_levin_ntm_to_3sat scanOneNTM [0, 1] 2 ?_).mp ?_⟩
  · intro a ha; simp at ha; rcases ha with rfl | rfl <;> decide
  · let c0 : Config := { state := 0, head := 0, tape := initSym [0, 1] }
    let c1 : Config := { state := 0, head := 1, tape := initSym [0, 1] }
    let c2 : Config := { state := 1, head := 1, tape := initSym [0, 1] }
    refine ⟨fun t => if t = 0 then c0 else if t = 1 then c1 else c2, rfl, rfl, fun _ _ => rfl, ?_, rfl⟩
    intro t ht
    have hcases : t = 0 ∨ t = 1 := by omega
    rcases hcases with rfl | rfl
    · refine ⟨by decide, by decide, by decide, by decide, ?_, ⟨2, by decide, by decide, rfl⟩, fun _ _ _ => rfl⟩
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · refine ⟨by decide, by decide, by decide, by decide, ?_, ⟨1, by decide, by decide, rfl⟩, fun _ _ _ => rfl⟩
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide

theorem sampleNTM_rejects_3sat_unsat :
    ¬ ∃ α : Nat → Bool, evalCNF α (cookLevin3Sat scanOneNTM [0, 0] 2) = true := by
  intro hsat
  rcases (cook_levin_ntm_to_3sat scanOneNTM [0, 0] 2 (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> decide)).mpr hsat
    with ⟨run, hq0, hh0, ht0, hsteps, hacc⟩
  -- Prove by induction on `t ≤ 2` that `(run t).state = 0` and `(run t).tape i = 0` for all `i ≤ 2`!
  have hinv : ∀ t ≤ 2, (run t).state = 0 ∧ ∀ i ≤ 2, (run t).tape i = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨hq0, fun i hi => ?_⟩
      rw [ht0 i hi]
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    | succ t' ih =>
      intro ht
      rcases ih (by omega) with ⟨hq', htape'⟩
      have hs := hsteps t' (by omega)
      rcases hs.2.2.2.2.2.1 with ⟨dir, hdir, htr, _⟩
      have hread : (run t').tape (run t').head = 0 := htape' (run t').head hs.2.2.1
      rw [hq', hread] at htr
      have hq2_zero : (run (t' + 1)).state = 0 ∧ (run (t' + 1)).tape (run t').head = 0 := by
        simp only [scanOneNTM] at htr
        have hq2 : (run (t' + 1)).state < 2 := hs.2.1
        have ha2 : (run (t' + 1)).tape (run t').head < 2 := (hs.2.2.2.2.1 (run t').head hs.2.2.1).2
        have hq_cases : (run (t' + 1)).state = 0 ∨ (run (t' + 1)).state = 1 := by omega
        have ha_cases : (run (t' + 1)).tape (run t').head = 0 ∨ (run (t' + 1)).tape (run t').head = 1 := by omega
        have hd_cases : dir = 0 ∨ dir = 1 ∨ dir = 2 := by omega
        rcases hq_cases with hq0' | hq1' <;>
        rcases ha_cases with ha0' | ha1' <;>
        rcases hd_cases with rfl | rfl | rfl <;>
        simp_all
      refine ⟨hq2_zero.1, fun i hi => ?_⟩
      by_cases hih : i = (run t').head
      · rw [hih]; exact hq2_zero.2
      · rw [hs.2.2.2.2.2.2 i hi hih]; exact htape' i hi
  have hzero := (hinv 2 (by omega)).1
  rw [hacc] at hzero
  cases hzero

end CookLevinCircuitTo3Sat
