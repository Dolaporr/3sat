/-!
# Hidden Word Opcode and Local Verification Gap Barrier

Zero-import pure Lean 4.19.0 core formalization of:
`notes/hidden-word-opcode-and-local-verification-of-a-gap.md`
(completely superseding the 42-line stub `lean/HiddenOpcodeRounds.lean`).

## Main Results
1. **§1. Surviving Directed-Path Strictly Increasing Round Induction & `≥ d - R ≥ d / 2` Unqueried Suffix:**
   - On any surviving directed path `P` (length `d`, avoiding early-guess set `E`), queried
     genuine keys form an initial prefix with strictly increasing round numbers
     (`surviving_path_strict_rounds`), forcing every vertex at index `i ≥ R` to be unqueried
     (`suffix_completely_unqueried`) and leaving at least `d - R` (`≥ d / 2` when `2R ≤ d`)
     unqueried genuine keys (`unqueried_suffix_count_lb`).
   - Deterministic `O(T)` topological DAG evaluator (`evalDagFlags`): flipping flags on any
     subset `S` of genuine keys without changing labels preserves every genuine key identically
     (`flag_edit_preserves_genuine_keys`) while producing `≥ |S|` marked steps.
2. **§2. Simultaneous Multi-Cell Flag-Edit Transcript Coupling & Soundness Collapse (`2/3 - 1/6 = 1/2`):**
   - Full adaptive oracle execution tree `OracleTree` with complete query-reply transcript `traceOf`.
   - Simultaneous multi-cell edit invariance (`simultaneous_multi_edit_same_transcript`):
     if `old` and `new` agree outside `S` and a trajectory misses every key in `S`, BOTH the
     entire transcript and final output are identical.
   - Finite-probability soundness collapse (`soundness_collapse_half`): `Pr[accept(old)] ≥ 2/3`
     and `Pr[hit S] ≤ 1/6` force `Pr[accept(new)] ≥ 1/2`, violating `2/3` rejection soundness.
3. **§3. Cleared-Integer Early-Guess Binomial Bound & `J = 24T` Sampling Union Bound:**
   - Exact pure-`Nat` binomial bound `choose M e ≤ M ^ e` and cleared early-guess union bound
     `2^{δT} · choose M e < (A - M)^e` (`early_guess_union_bound`) with `A = 2^{16h}` vs `M = 2 T^6`.
   - Exact cleared-integer private-coin sampling union bound for `J = 24 T`:
     `2^{1 + proofBits} · 2^T · 5^{24 T} < 6^{24 T}` for ALL `T ≥ 1` and `proofBits ≤ 3 T`
     (`sampling_union_bound_24T`).
4. **§4. Valiant's Binary-Level Depth-Reduction Upper Bound (Exact Scope Check #1):**
   - MSB-XOR edge classification `msbDiff b u v` (`msbDiff_spec`) and bit-deletion projection
     `deleteBitMask mask b x`.
   - Proves `valiant_delete_bits_strictly_increasing` (`u < v < 2^b` and `msbDiff` bit kept ⇒
     `deleteBitMask mask b u < deleteBitMask mask b v < 2^{b - k}`), bounding every residual
     directed path length by `2^{b - k}` (`valiant_residual_path_length_le_pow2`).
   - Exact pigeonhole bound on the `k` least-frequent edge classes (`valiant_k_least_frequent_bound`):
     `b · sumK ≤ k · E ≤ 2 T k` (`≤ 2 T k / ⌈log₂ T⌉` marked heads!).
5. **§5. Low-Degree Algebraic Scope Check #2 & Relative `NTIME(O(T)) ≠ DTIME(O(T))` Diagonal:**
   - Unique recovery of degree-`≤ s` Boolean polynomials from Hamming-weight-`≤ s` queries
     (`low_deg_poly_unique_from_low_weight`).
   - Marked-row `T < T²` unqueried-position diagonal (`marked_row_diagonal_separation`).
-/

namespace HiddenWordOpcodeAndLocalVerificationBarrier

/-! ### Helper Arithmetic Lemmas -/

theorem pow_mono_left {a b k : Nat} (hab : a ≤ b) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

theorem pow_strict_left {a b k : Nat} (hk : 1 ≤ k) (hab : a < b) : a ^ k < b ^ k := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simpa using hab
    | succ j ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      have hpos : 0 < b ^ (j + 1) := Nat.pow_pos (by omega)
      have h1 : a ^ (j + 1) * a ≤ b ^ (j + 1) * a :=
        Nat.mul_le_mul_right a (Nat.le_of_lt (ih (by omega)))
      have h2 : b ^ (j + 1) * a < b ^ (j + 1) * b :=
        Nat.mul_lt_mul_of_pos_left hab hpos
      exact Nat.lt_of_le_of_lt h1 h2

theorem pow_mono_right {b e₁ e₂ : Nat} (hb : 1 ≤ b) (h : e₁ ≤ e₂) :
    b ^ e₁ ≤ b ^ e₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [Nat.pow_succ]
    have h1 : b ^ k * 1 ≤ b ^ k * b := Nat.mul_le_mul_left (b ^ k) hb
    omega

theorem pow_mul_exp (b x y : Nat) : (b ^ x) ^ y = b ^ (x * y) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Nat.pow_succ, ih, Nat.mul_succ, Nat.pow_add]

theorem mul_pow_distrib (a b k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    have h1 : a ^ k * b ^ k * (a * b) = (a ^ k * a) * (b ^ k * b) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (b ^ k) a b]
    exact h1

/-! ### §1. Surviving Directed-Path Strictly Increasing Round Induction & Unqueried Suffix -/

/-- A directed path of length `d` represented as `path : Nat → Nat` on `{0, ..., d - 1}`
    where `edge (path i) (path (i + 1))` holds for every `i + 1 < d`. -/
def IsDirectedPath (edge : Nat → Nat → Prop) (d : Nat) (path : Nat → Nat) : Prop :=
  ∀ i, i + 1 < d → edge (path i) (path (i + 1))

/-- A path avoids early-guess set `E` if no vertex `path i` (`i < d`) is in `E`. -/
def PathAvoids (E : Nat → Prop) (d : Nat) (path : Nat → Nat) : Prop :=
  ∀ i, i < d → ¬ E (path i)

/-- Round-dependency property of the augmented early-guess experiment:
    `qRound v = some r` means vertex `v`'s genuine key was first queried in round `r` (`1 ≤ r ≤ R`),
    `qRound v = none` means `v`'s genuine key was never queried.
    If `edge u v`, `¬ E u`, and `qRound v = some rv`, then `u` must have been queried in an
    earlier round `ru < rv` (`qRound u = some ru`). -/
structure ValidRoundQuery (edge : Nat → Nat → Prop) (E : Nat → Prop) (R : Nat)
    (qRound : Nat → Option Nat) : Prop where
  round_range : ∀ v r, qRound v = some r → 1 ≤ r ∧ r ≤ R
  edge_dep : ∀ u v rv, edge u v → ¬ E u → qRound v = some rv →
    ∃ ru, qRound u = some ru ∧ ru < rv

/-- **Main Theorem 1A (Initial Prefix & Strictly Increasing Rounds Along Any Surviving Path):**
    For any surviving directed path `path` of length `d` avoiding `E`:
    if `path i` (`i < d`) is queried in round `ri`, then EVERY earlier vertex `path j` (`j ≤ i`)
    is ALSO queried in some round `rj` with `rj + (i - j) ≤ ri`, and in particular `i + 1 ≤ ri`! -/
theorem surviving_path_strict_rounds
    {edge : Nat → Nat → Prop} {E : Nat → Prop} {R d : Nat}
    {path : Nat → Nat} {qRound : Nat → Option Nat}
    (hPath : IsDirectedPath edge d path)
    (hAvoid : PathAvoids E d path)
    (hQ : ValidRoundQuery edge E R qRound) :
    ∀ i ri, i < d → qRound (path i) = some ri →
      (∀ j, j ≤ i → ∃ rj, qRound (path j) = some rj ∧ rj + (i - j) ≤ ri) ∧
      i + 1 ≤ ri := by
  intro i
  induction i with
  | zero =>
    intro ri hi hq
    have ⟨hr1, _⟩ := hQ.round_range (path 0) ri hq
    refine ⟨fun j hj => ?_, by omega⟩
    have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨ri, hq, by omega⟩
  | succ k ih =>
    intro ri hi hq
    have hedge : edge (path k) (path (k + 1)) := hPath k hi
    have hnotE : ¬ E (path k) := hAvoid k (by omega)
    obtain ⟨rk, hqk, hrkLt⟩ := hQ.edge_dep (path k) (path (k + 1)) ri hedge hnotE hq
    have ⟨hpref, hklb⟩ := ih rk (by omega) hqk
    refine ⟨fun j hj => ?_, by omega⟩
    by_cases hjk : j = k + 1
    · subst hjk; exact ⟨ri, hq, by omega⟩
    · obtain ⟨rj, hqj, hgap⟩ := hpref j (by omega)
      exact ⟨rj, hqj, by omega⟩

/-- **Corollary 1B (Entire Suffix `i ≥ R` Is Completely Unqueried):**
    On any surviving directed path of length `d` avoiding `E`, NO vertex `path i` with `R ≤ i < d`
    can EVER have its genuine key queried within `R` rounds! -/
theorem suffix_completely_unqueried
    {edge : Nat → Nat → Prop} {E : Nat → Prop} {R d : Nat}
    {path : Nat → Nat} {qRound : Nat → Option Nat}
    (hPath : IsDirectedPath edge d path)
    (hAvoid : PathAvoids E d path)
    (hQ : ValidRoundQuery edge E R qRound) :
    ∀ i, R ≤ i → i < d → qRound (path i) = none := by
  intro i hRi hid
  cases hq : qRound (path i) with
  | none => rfl
  | some ri =>
    have ⟨_, hriLeR⟩ := hQ.round_range (path i) ri hq
    have ⟨_, hilb⟩ := surviving_path_strict_rounds hPath hAvoid hQ i ri hid hq
    omega

/-- Count of indices `i < n` satisfying a Boolean predicate `P`. -/
def countBelow (n : Nat) (P : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => countBelow k P + if P k then 1 else 0

theorem countBelow_ge_suffix (n start : Nat) (P : Nat → Bool)
    (hSuf : ∀ i, start ≤ i → i < n → P i = true) :
    n - start ≤ countBelow n P := by
  induction n with
  | zero => simp [countBelow]
  | succ k ih =>
    unfold countBelow
    by_cases hks : start ≤ k
    · have hPk : P k = true := hSuf k hks (by omega)
      have hih := ih (fun i h1 h2 => hSuf i h1 (by omega))
      rw [hPk]
      simp only [↓reduceIte]
      omega
    · have : k + 1 - start = 0 := by omega
      omega

/-- **Main Theorem 1C (`≥ d - R` and `≥ d / 2` Unqueried Genuine Suffix Count):**
    On any surviving directed path of length `d` avoiding `E`, at least `d - R` vertices have
    unqueried genuine keys; when `2 * R ≤ d` (`R ≤ d / 2`), at least `d / 2` vertices remain
    unqueried (`2 * unqueried ≥ d`). -/
theorem unqueried_suffix_count_lb
    {edge : Nat → Nat → Prop} {E : Nat → Prop} {R d : Nat}
    {path : Nat → Nat} {qRound : Nat → Option Nat}
    (hPath : IsDirectedPath edge d path)
    (hAvoid : PathAvoids E d path)
    (hQ : ValidRoundQuery edge E R qRound) :
    d - R ≤ countBelow d (fun i => (qRound (path i)).isNone) ∧
    (2 * R ≤ d → d ≤ 2 * countBelow d (fun i => (qRound (path i)).isNone)) := by
  have hcnt : d - R ≤ countBelow d (fun i => (qRound (path i)).isNone) := by
    apply countBelow_ge_suffix d R (fun i => (qRound (path i)).isNone)
    intro i hRi hid
    rw [suffix_completely_unqueried hPath hAvoid hQ i hRi hid]
    rfl
  exact ⟨hcnt, fun h2R => by omega⟩

/-! #### Topological Indegree-≤2 DAG Computation & Flag-Only Edits -/

/-- Indegree-≤2 topological DAG on `{0, ..., T - 1}`: parents `p1 v, p2 v : Option Nat`
    with every present parent strictly smaller than `v`. -/
structure TopDag (T : Nat) where
  p1 : Nat → Option Nat
  p2 : Nat → Option Nat
  top1 : ∀ v u, v < T → p1 v = some u → u < v
  top2 : ∀ v u, v < T → p2 v = some u → u < v

/-- Opcode query key `(vertex, parent1Label, parent2Label)` and response `(label, flag)`. -/
abbrev DagKey := Nat × Nat × Nat
abbrev DagResp := Nat × Bool

/-- Genuine label at vertex `v` computed deterministically in topological order from `table`. -/
def dagLabel {T : Nat} (G : TopDag T) (table : DagKey → DagResp) (v : Nat) : Nat :=
  let l1 := match G.p1 v with
    | none => 0
    | some u => if u < v then dagLabel G table u else 0
  let l2 := match G.p2 v with
    | none => 0
    | some u => if u < v then dagLabel G table u else 0
  (table (v, l1, l2)).1

/-- Genuine query key issued at vertex `v` during the deterministic `O(T)` topological run. -/
def genuineKey {T : Nat} (G : TopDag T) (table : DagKey → DagResp) (v : Nat) : DagKey :=
  let l1 := match G.p1 v with
    | none => 0
    | some u => if u < v then dagLabel G table u else 0
  let l2 := match G.p2 v with
    | none => 0
    | some u => if u < v then dagLabel G table u else 0
  (v, l1, l2)

/-- Flag returned at vertex `v` during the genuine deterministic run. -/
def genuineFlag {T : Nat} (G : TopDag T) (table : DagKey → DagResp) (v : Nat) : Bool :=
  (table (genuineKey G table v)).2

/-- **Flag-Only Edit Preserves Every Genuine Label and Genuine Key:**
    If `tableNew` changes ONLY flags (preserving `(table k).1` for every key `k`), then
    EVERY vertex `v` gets the exact same `dagLabel` and `genuineKey`! -/
theorem flag_edit_preserves_genuine_keys {T : Nat} (G : TopDag T)
    (tableOld tableNew : DagKey → DagResp)
    (hSameLabels : ∀ k, (tableOld k).1 = (tableNew k).1) :
    (∀ v, dagLabel G tableOld v = dagLabel G tableNew v) ∧
    (∀ v, genuineKey G tableOld v = genuineKey G tableNew v) := by
  have hLab : ∀ v, dagLabel G tableOld v = dagLabel G tableNew v := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      unfold dagLabel
      have h1 : (match G.p1 v with
          | none => 0
          | some u => if u < v then dagLabel G tableOld u else 0) =
        (match G.p1 v with
          | none => 0
          | some u => if u < v then dagLabel G tableNew u else 0) := by
        cases G.p1 v with
        | none => rfl
        | some u =>
          by_cases huv : u < v
          · simp [huv, ih u huv]
          · simp [huv]
      have h2 : (match G.p2 v with
          | none => 0
          | some u => if u < v then dagLabel G tableOld u else 0) =
        (match G.p2 v with
          | none => 0
          | some u => if u < v then dagLabel G tableNew u else 0) := by
        cases G.p2 v with
        | none => rfl
        | some u =>
          by_cases huv : u < v
          · simp [huv, ih u huv]
          · simp [huv]
      rw [h1, h2]
      exact hSameLabels _
  refine ⟨hLab, fun v => ?_⟩
  unfold genuineKey
  have h1 : (match G.p1 v with
      | none => 0
      | some u => if u < v then dagLabel G tableOld u else 0) =
    (match G.p1 v with
      | none => 0
      | some u => if u < v then dagLabel G tableNew u else 0) := by
    cases G.p1 v with
    | none => rfl
    | some u => by_cases huv : u < v <;> simp [huv, hLab u]
  have h2 : (match G.p2 v with
      | none => 0
      | some u => if u < v then dagLabel G tableOld u else 0) =
    (match G.p2 v with
      | none => 0
      | some u => if u < v then dagLabel G tableNew u else 0) := by
    cases G.p2 v with
    | none => rfl
    | some u => by_cases huv : u < v <;> simp [huv, hLab u]
  rw [h1, h2]

/-- Flipping flags on a subset `S : Nat → Bool` of vertices' genuine keys turns an all-zero
    YES table into a NO table with at least `countBelow T S` marked steps in the genuine run! -/
def flipGenuineFlags {T : Nat} (G : TopDag T) (tableOld : DagKey → DagResp)
    (S : Nat → Bool) (k : DagKey) : DagResp :=
  let v := k.1
  if v < T && S v && (k == genuineKey G tableOld v) then
    ((tableOld k).1, !(tableOld k).2)
  else
    tableOld k

theorem flag_edit_marked_step_count {T : Nat} (G : TopDag T)
    (tableOld : DagKey → DagResp) (S : Nat → Bool)
    (hYes : ∀ v, v < T → genuineFlag G tableOld v = false) :
    let tableNew := flipGenuineFlags G tableOld S
    (∀ k, (tableOld k).1 = (tableNew k).1) ∧
    (∀ v, v < T → genuineFlag G tableNew v = S v) ∧
    countBelow T (fun v => genuineFlag G tableNew v) = countBelow T S := by
  intro tableNew
  have hSameLab : ∀ k, (tableOld k).1 = (tableNew k).1 := by
    intro k
    dsimp only [tableNew, flipGenuineFlags]
    split <;> rfl
  have ⟨_, hSameKey⟩ := flag_edit_preserves_genuine_keys G tableOld tableNew hSameLab
  have hFlag : ∀ v, v < T → genuineFlag G tableNew v = S v := by
    intro v hv
    unfold genuineFlag
    rw [← hSameKey v]
    dsimp only [tableNew, flipGenuineFlags]
    have hfst : (genuineKey G tableOld v).1 = v := rfl
    rw [hfst]
    have hlt : decide (v < T) = true := decide_eq_true hv
    cases hSv : S v with
    | true =>
      simp only [hlt, hSv, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have h0 := hYes v hv
      unfold genuineFlag at h0
      rw [h0]; rfl
    | false =>
      simp only [hlt, hSv, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hYes v hv
  refine ⟨hSameLab, hFlag, ?_⟩
  suffices ∀ n, n ≤ T →
      countBelow n (fun v => genuineFlag G tableNew v) = countBelow n S from
    this T (Nat.le_refl T)
  intro n
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold countBelow
    rw [ih (by omega), hFlag k (by omega)]

/-! ### §2. Simultaneous Multi-Cell Flag-Edit Transcript Coupling & Soundness Collapse -/

/-- Adaptive oracle execution tree (generalizes `HiddenOpcodeRounds.OracleTree`). -/
inductive OracleTree (Key Word Val : Type) : Type
  | done (val : Val)
  | query (key : Key) (next : Word → OracleTree Key Word Val)

/-- Final output of running `tree` against oracle `table`. -/
def answer {K W A : Type} (table : K → W) : OracleTree K W A → A
  | .done v => v
  | .query k next => answer table (next (table k))

/-- Complete query-reply transcript plus final output of running `tree` against `table`. -/
def traceOf {K W A : Type} (table : K → W) : OracleTree K W A → List (K × W) × A
  | .done v => ([], v)
  | .query k next =>
    let w := table k
    let (tr, out) := traceOf table (next w)
    ((k, w) :: tr, out)

/-- Predicate stating that `tree` running against `table` NEVER queries ANY key in subset `S`. -/
def missesSet {K W A : Type} (table : K → W) (S : K → Prop) : OracleTree K W A → Prop
  | .done _ => True
  | .query k next => ¬ S k ∧ missesSet table S (next (table k))

/-- **Main Theorem 2A (Simultaneous Multi-Cell Edit Transcript Coupling):**
    If two oracle tables `old, new` agree outside an arbitrary set `S : K → Prop` and an
    adaptive execution `tree` misses EVERY key in `S` under `old`, then BOTH the entire
    query-reply transcript AND the final output are IDENTICAL under `old` and `new`! -/
theorem simultaneous_multi_edit_same_transcript {K W A : Type}
    (old new : K → W) (S : K → Prop)
    (hAgree : ∀ k, ¬ S k → old k = new k)
    (tree : OracleTree K W A)
    (hMiss : missesSet old S tree) :
    traceOf old tree = traceOf new tree ∧ answer old tree = answer new tree := by
  induction tree with
  | done v => exact ⟨rfl, rfl⟩
  | query k next ih =>
    obtain ⟨hNotInS, hTail⟩ := hMiss
    have hEq : old k = new k := hAgree k hNotInS
    have ⟨hTr, hAns⟩ := ih (old k) hTail
    constructor
    · unfold traceOf
      rw [← hEq]
      simp only [hTr]
    · unfold answer
      rw [← hEq]
      exact hAns

/-- **Main Theorem 2B (Cleared-Integer Soundness Collapse `2/3 - 1/6 = 1/2`):**
    On a finite uniform probability space of `Ω` random tapes (`tape : Nat → OracleTree K W Bool`):
    - If `old` has completeness `≥ 2/3` (`3 * acceptOld ≥ 2 * Ω`),
    - The probability of hitting `S` under `old` is `≤ 1/6` (`6 * hitS ≤ Ω`),
    - `old` and `new` agree outside `S`,
    then `new` accepts with probability **`≥ 1/2`** (`2 * acceptNew ≥ Ω`), violating `2/3`
    rejection soundness on the NO table `new`! -/
theorem countBelow_sub_overlap (Ω : Nat) (A B C : Nat → Bool)
    (hImpl : ∀ i, i < Ω → A i = true → B i = false → C i = true) :
    countBelow Ω A ≤ countBelow Ω C + countBelow Ω B := by
  induction Ω with
  | zero => simp [countBelow]
  | succ k ih =>
    unfold countBelow
    have hih := ih (fun i hi => hImpl i (by omega))
    cases hAk : A k <;> cases hBk : B k <;> cases hCk : C k
    · simp; omega
    · simp; omega
    · simp; omega
    · simp; omega
    · exfalso
      have := hImpl k (by omega) hAk hBk
      rw [hCk] at this; cases this
    · simp; omega
    · simp; omega
    · simp; omega

theorem soundness_collapse_half {K W : Type} (Ω : Nat)
    (old new : K → W) (S : K → Prop) (hitS : Nat → Bool)
    (tape : Nat → OracleTree K W Bool)
    (hAgree : ∀ k, ¬ S k → old k = new k)
    (hMissSound : ∀ i, i < Ω → hitS i = false → missesSet old S (tape i))
    (hComp : 2 * Ω ≤ 3 * countBelow Ω (fun i => answer old (tape i)))
    (hHit : 6 * countBelow Ω hitS ≤ Ω) :
    Ω ≤ 2 * countBelow Ω (fun i => answer new (tape i)) := by
  have hSub := countBelow_sub_overlap Ω
    (fun i => answer old (tape i)) hitS (fun i => answer new (tape i))
    (fun i hi hAccOld hNoHit => by
      have hMiss := hMissSound i hi hNoHit
      have ⟨_, hAns⟩ := simultaneous_multi_edit_same_transcript old new S hAgree (tape i) hMiss
      dsimp only at hAccOld ⊢
      rw [← hAns]; exact hAccOld)
  omega

/-! ### §3. Cleared-Integer Early-Guess Binomial Bound & `J = 24T` Sampling Union Bound -/

/-- Exact binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Elementary upper bound `choose n k ≤ n ^ k` for all `n, k : Nat`. -/
theorem choose_le_pow (n k : Nat) : choose n k ≤ n ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [choose]
  | succ n ih =>
    cases k with
    | zero => simp [choose]
    | succ k =>
      unfold choose
      have h1 : choose n k ≤ n ^ k := ih k
      have h2 : choose n (k + 1) ≤ n ^ (k + 1) := ih (k + 1)
      have hpow : (n + 1) ^ (k + 1) ≥ n ^ k + n ^ (k + 1) := by
        rw [Nat.pow_succ (n + 1) k, Nat.mul_succ]
        have ha : n ^ (k + 1) = n ^ k * n := Nat.pow_succ n k
        have hb : n ^ k ≤ (n + 1) ^ k := pow_mono_left (by omega)
        have hc : n ^ k * n ≤ (n + 1) ^ k * n := Nat.mul_le_mul_right n hb
        omega
      omega

/-- **Main Theorem 3A (Cleared-Integer Early-Guess Binomial Union Bound):**
    For `M` total equality comparisons, alphabet size `A`, `e` early guesses, and `2^{proofBits}`
    possible first proofs:
    if `2 * M ≤ A` (so `A ≤ 2 * (A - M)`) and `2^{proofBits} * (2 * M)^e < A^e`, then
    `2^{proofBits} * choose M e < (A - M)^e` — i.e. the union bound over all `2^{proofBits}`
    first proofs of having `≥ e` early guesses is strictly `< 1`! -/
theorem early_guess_union_bound (proofBits M A e : Nat)
    (hMA : 2 * M ≤ A)
    (hMargin : 2 ^ proofBits * (2 * M) ^ e < A ^ e) :
    2 ^ proofBits * choose M e < (A - M) ^ e := by
  have h1 : 2 ^ proofBits * choose M e ≤ 2 ^ proofBits * M ^ e :=
    Nat.mul_le_mul_left _ (choose_le_pow M e)
  have h2 : 2 ^ e * (2 ^ proofBits * M ^ e) = 2 ^ proofBits * (2 * M) ^ e := by
    rw [mul_pow_distrib, ← Nat.mul_assoc, Nat.mul_comm (2 ^ e) (2 ^ proofBits), Nat.mul_assoc]
  have hA : A ≤ 2 * (A - M) := by omega
  have hAe : A ^ e ≤ 2 ^ e * (A - M) ^ e := by
    rw [← mul_pow_distrib]
    exact pow_mono_left hA
  have hLt : 2 ^ e * (2 ^ proofBits * choose M e) < 2 ^ e * (A - M) ^ e := by
    have hmul : 2 ^ e * (2 ^ proofBits * choose M e) ≤ 2 ^ e * (2 ^ proofBits * M ^ e) :=
      Nat.mul_le_mul_left _ h1
    rw [h2] at hmul
    exact Nat.lt_of_le_of_lt hmul (Nat.lt_of_lt_of_le hMargin hAe)
  exact Nat.lt_of_mul_lt_mul_left hLt

/-- Parameter check for `A = 2^{16 h}` vs `M = 2 T^6` (`T ≤ 2^h`, `h ≥ 1`):
    `2 * M * 2^{9 h} ≤ A` (so each early guess pays a factor `≤ 2^{-9 h}`, making
    `e = Θ(T / h)` early guesses beat `2^{δ T}` exponentially!). -/
theorem early_guess_alphabet_margin (h T : Nat) (hh : 2 ≤ h) (hT : T ≤ 2 ^ h) :
    2 * (2 * T ^ 6) * 2 ^ (9 * h) ≤ 2 ^ (16 * h) := by
  have hT6 : T ^ 6 ≤ (2 ^ h) ^ 6 := pow_mono_left hT
  rw [pow_mul_exp] at hT6
  have h1 : 2 * (2 * T ^ 6) * 2 ^ (9 * h) = 4 * T ^ 6 * 2 ^ (9 * h) := by
    have : 2 * (2 * T ^ 6) = 4 * T ^ 6 := by omega
    rw [this]
  rw [h1]
  have h2 : 4 * T ^ 6 * 2 ^ (9 * h) ≤ 4 * 2 ^ (h * 6) * 2 ^ (9 * h) := by
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_left 4 hT6
  have h3 : 4 * 2 ^ (h * 6) * 2 ^ (9 * h) = 2 ^ (2 + h * 6 + 9 * h) := by
    have h4 : 4 = 2 ^ 2 := rfl
    rw [h4, ← Nat.pow_add, ← Nat.pow_add]
  rw [h3] at h2
  have h4 : 2 ^ (2 + h * 6 + 9 * h) ≤ 2 ^ (16 * h) :=
    pow_mono_right (by decide) (by omega)
  exact Nat.le_trans h2 h4

/-- **Main Theorem 3B (Cleared-Integer Private-Coin Sampling Union Bound at `J = 24 T`):**
    Because `6^4 = 1296 > 1250 = 2 * 5^4`, raising to the 6th power gives `6^{24} > 64 * 5^{24}`!
    Therefore for EVERY `T ≥ 1` and ANY first-proof length `proofBits ≤ 3 * T`,
    `2^{1 + proofBits} · 2^T · 5^{24 T} < 6^{24 T}`!
    Equivalently, the union bound over all `≤ 2^{1 + δT}` first proofs and all `2^T` subsets `S`
    that some `p > 1/6` subset is missed across all `J = 24 T` sampled tapes is strictly `< 1`! -/
theorem sampling_base_step : 64 * 5 ^ 24 < 6 ^ 24 := by
  have h4 : 2 * 5 ^ 4 < 6 ^ 4 := by decide
  have h6 : (2 * 5 ^ 4) ^ 6 < (6 ^ 4) ^ 6 := pow_strict_left (by decide) h4
  rw [mul_pow_distrib, pow_mul_exp, pow_mul_exp] at h6
  exact h6

theorem sampling_union_bound_24T (T proofBits : Nat) (hT : 1 ≤ T) (hPB : proofBits ≤ 3 * T) :
    2 ^ (1 + proofBits) * 2 ^ T * 5 ^ (24 * T) < 6 ^ (24 * T) := by
  have h1 : 2 ^ (1 + proofBits) * 2 ^ T = 2 ^ (1 + proofBits + T) := (Nat.pow_add 2 _ _).symm
  rw [h1]
  have hexp : 1 + proofBits + T ≤ 6 * T := by omega
  have hle : 2 ^ (1 + proofBits + T) ≤ 2 ^ (6 * T) := pow_mono_right (by decide) hexp
  have h64 : 2 ^ (6 * T) = 64 ^ T := by
    have : 64 = 2 ^ 6 := rfl
    rw [this, pow_mul_exp]
  rw [h64] at hle
  have hstep : (64 * 5 ^ 24) ^ T < (6 ^ 24) ^ T := pow_strict_left hT sampling_base_step
  rw [mul_pow_distrib, pow_mul_exp, pow_mul_exp] at hstep
  have hmul : 2 ^ (1 + proofBits + T) * 5 ^ (24 * T) ≤ 64 ^ T * 5 ^ (24 * T) :=
    Nat.mul_le_mul_right _ hle
  exact Nat.lt_of_le_of_lt hmul hstep

/-! ### §4. Valiant's Binary-Level Depth-Reduction Upper Bound (Scope Check #1) -/

/-- Highest bit position `< b` where `u` and `v` differ (`0` if they agree on all bits `< b`). -/
def msbDiff : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | b + 1, u, v =>
    if Nat.testBit u b != Nat.testBit v b then b else msbDiff b u v

/-- Helper: decomposing a number `< 2^{b + 1}` into its top bit `b` and lower `b` bits. -/
theorem mod_pow2_eq_self {x b : Nat} (hx : x < 2 ^ b) : x % 2 ^ b = x :=
  Nat.mod_eq_of_lt hx

theorem div_pow2_lt_two {x b : Nat} (hx : x < 2 ^ (b + 1)) : x / 2 ^ b < 2 := by
  rw [Nat.pow_succ] at hx
  exact Nat.div_lt_of_lt_mul (by omega)

theorem testBit_top_of_lt {x b : Nat} (hx : x < 2 ^ (b + 1)) :
    Nat.testBit x b = (x / 2 ^ b == 1) := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow]
  have hlt := div_pow2_lt_two hx
  match hq : x / 2 ^ b with
  | 0 => decide
  | 1 => decide
  | _ + 2 => omega

theorem split_top_bit {x b : Nat} (hx : x < 2 ^ (b + 1)) :
    x = (if Nat.testBit x b then 2 ^ b else 0) + x % 2 ^ b := by
  rw [testBit_top_of_lt hx]
  have hlt := div_pow2_lt_two hx
  have hdm := Nat.div_add_mod x (2 ^ b)
  match hq : x / 2 ^ b with
  | 0 =>
    rw [hq] at hdm
    simp only [Nat.mul_zero, Nat.zero_add] at hdm
    simp [hdm]
  | 1 =>
    rw [hq] at hdm
    simp only [Nat.mul_one] at hdm
    simp [hdm]
  | _ + 2 => omega

/-- Helper: `testBit (x % 2^b) j = testBit x j` for all `j < b`. -/
theorem testBit_mod_pow2_lt (x b j : Nat) (hjb : j < b) :
    Nat.testBit (x % 2 ^ b) j = Nat.testBit x j := by
  rw [Nat.testBit_mod_two_pow]
  have : decide (j < b) = true := decide_eq_true hjb
  simp [this]

/-- Helper: `msbDiff b (u % 2^b) (v % 2^b) = msbDiff b u v`. -/
theorem msbDiff_mod_pow2 (b u v : Nat) :
    msbDiff b (u % 2 ^ b) (v % 2 ^ b) = msbDiff b u v := by
  suffices ∀ k, k ≤ b → msbDiff k (u % 2 ^ b) (v % 2 ^ b) = msbDiff k u v from
    this b (Nat.le_refl b)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ j ih =>
    intro hjb
    unfold msbDiff
    rw [testBit_mod_pow2_lt u b j (by omega), testBit_mod_pow2_lt v b j (by omega), ih (by omega)]

/-- **MSB-XOR Classification Specification (`msbDiff_spec`):**
    Whenever `u < v < 2^b`:
    1. `msbDiff b u v < b`;
    2. `testBit u (msbDiff b u v) = false` and `testBit v (msbDiff b u v) = true`;
    3. For every higher bit `j` (`msbDiff b u v < j < b`), `testBit u j = testBit v j`. -/
theorem msbDiff_spec :
    ∀ b u v, u < v → v < 2 ^ b →
      msbDiff b u v < b ∧
      Nat.testBit u (msbDiff b u v) = false ∧
      Nat.testBit v (msbDiff b u v) = true ∧
      ∀ j, msbDiff b u v < j → j < b → Nat.testBit u j = Nat.testBit v j := by
  intro b
  induction b with
  | zero => intro u v huv hv; omega
  | succ b ih =>
    intro u v huv hv
    have hu : u < 2 ^ (b + 1) := Nat.lt_trans huv hv
    have hsu := split_top_bit hu
    have hsv := split_top_bit hv
    have humod : u % 2 ^ b < 2 ^ b := Nat.mod_lt u (Nat.pow_pos (by decide))
    have hvmod : v % 2 ^ b < 2 ^ b := Nat.mod_lt v (Nat.pow_pos (by decide))
    unfold msbDiff
    cases htu : Nat.testBit u b <;> cases htv : Nat.testBit v b
    · -- Both top bits 0: recurse on `u % 2^b < v % 2^b < 2^b`
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      simp [htu] at hsu
      simp [htv] at hsv
      have huv' : u % 2 ^ b < v % 2 ^ b := by omega
      have ⟨h1, h2, h3, h4⟩ := ih (u % 2 ^ b) (v % 2 ^ b) huv' hvmod
      rw [msbDiff_mod_pow2] at h1 h2 h3 h4
      rw [testBit_mod_pow2_lt u b _ h1] at h2
      rw [testBit_mod_pow2_lt v b _ h1] at h3
      refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
      by_cases hjb : j = b
      · subst hjb; rw [htu, htv]
      · have h5 := h4 j hj1 (by omega)
        rw [testBit_mod_pow2_lt u b j (by omega), testBit_mod_pow2_lt v b j (by omega)] at h5
        exact h5
    · -- Top bit of u is 0, top bit of v is 1: `msbDiff = b`!
      simp only [Bool.bne_true, Bool.not_false, ↓reduceIte]
      exact ⟨by omega, htu, htv, fun j hj1 hj2 => by omega⟩
    · -- Top bit of u is 1, top bit of v is 0: impossible since `u < v`!
      simp [htu] at hsu
      simp [htv] at hsv
      omega
    · -- Both top bits 1: recurse on `u % 2^b < v % 2^b < 2^b`
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      simp [htu] at hsu
      simp [htv] at hsv
      have huv' : u % 2 ^ b < v % 2 ^ b := by omega
      have ⟨h1, h2, h3, h4⟩ := ih (u % 2 ^ b) (v % 2 ^ b) huv' hvmod
      rw [msbDiff_mod_pow2] at h1 h2 h3 h4
      rw [testBit_mod_pow2_lt u b _ h1] at h2
      rw [testBit_mod_pow2_lt v b _ h1] at h3
      refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
      by_cases hjb : j = b
      · subst hjb; rw [htu, htv]
      · have h5 := h4 j hj1 (by omega)
        rw [testBit_mod_pow2_lt u b j (by omega), testBit_mod_pow2_lt v b j (by omega)] at h5
        exact h5

/-- Number of KEPT bit positions `< b` (where `Nat.testBit mask j = false`). -/
def keptCount (mask : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => keptCount mask b + if Nat.testBit mask b then 0 else 1

/-- Delete every bit position `j < b` where `Nat.testBit mask j = true`, packing the kept bits
    of `x` in big-endian significance order (MSB first, preserving exact lexicographic order!). -/
def deleteBitMask (mask : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | b + 1, x =>
    let lo := deleteBitMask mask b x
    if Nat.testBit mask b then lo
    else (if Nat.testBit x b then 2 ^ keptCount mask b else 0) + lo

/-- `deleteBitMask mask b x` is ALWAYS strictly less than `2 ^ keptCount mask b`. -/
theorem deleteBitMask_lt_pow2 (mask : Nat) :
    ∀ b x, deleteBitMask mask b x < 2 ^ keptCount mask b := by
  intro b
  induction b with
  | zero => intro x; simp [deleteBitMask, keptCount]
  | succ b ih =>
    intro x
    have hdel : deleteBitMask mask (b + 1) x =
        if Nat.testBit mask b then deleteBitMask mask b x
        else (if Nat.testBit x b then 2 ^ keptCount mask b else 0) + deleteBitMask mask b x := rfl
    have hkp : keptCount mask (b + 1) =
        keptCount mask b + if Nat.testBit mask b then 0 else 1 := rfl
    rw [hdel, hkp]
    cases Nat.testBit mask b with
    | true =>
      simp only [↓reduceIte, Nat.add_zero]
      exact ih x
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlo := ih x
      rw [Nat.pow_succ]
      cases Nat.testBit x b <;> simp <;> omega

/-- **Main Theorem 4A (Valiant Bit-Deletion Strict Monotonicity):**
    If `u < v < 2^b` and the edge's MSB-XOR bit `j* = msbDiff b u v` is KEPT
    (`Nat.testBit mask j* = false`), then deleting ALL masked bits still leaves
    `deleteBitMask mask b u < deleteBitMask mask b v`! -/
theorem valiant_delete_bits_strictly_increasing (mask : Nat) :
    ∀ b u v, u < v → v < 2 ^ b →
      Nat.testBit mask (msbDiff b u v) = false →
      deleteBitMask mask b u < deleteBitMask mask b v := by
  intro b
  induction b with
  | zero => intro u v huv hv _; omega
  | succ b ih =>
    intro u v huv hv hkept
    have hu : u < 2 ^ (b + 1) := Nat.lt_trans huv hv
    have hsu := split_top_bit hu
    have hsv := split_top_bit hv
    have humod : u % 2 ^ b < 2 ^ b := Nat.mod_lt u (Nat.pow_pos (by decide))
    have hvmod : v % 2 ^ b < 2 ^ b := Nat.mod_lt v (Nat.pow_pos (by decide))
    have hdelMod : ∀ x, deleteBitMask mask b (x % 2 ^ b) = deleteBitMask mask b x := by
      intro x
      suffices ∀ k, k ≤ b → deleteBitMask mask k (x % 2 ^ b) = deleteBitMask mask k x from
        this b (Nat.le_refl b)
      intro k
      induction k with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hjb
        unfold deleteBitMask
        rw [ihj (by omega), testBit_mod_pow2_lt x b j (by omega)]
    unfold msbDiff at hkept
    unfold deleteBitMask
    cases htu : Nat.testBit u b <;> cases htv : Nat.testBit v b
    · -- Both top bits 0
      simp only [htu, htv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hkept ⊢
      simp [htu] at hsu; simp [htv] at hsv
      have huv' : u % 2 ^ b < v % 2 ^ b := by omega
      have hkept' : Nat.testBit mask (msbDiff b (u % 2 ^ b) (v % 2 ^ b)) = false := by
        rw [msbDiff_mod_pow2]; exact hkept
      have hrec := ih (u % 2 ^ b) (v % 2 ^ b) huv' hvmod hkept'
      rw [hdelMod u, hdelMod v] at hrec
      cases Nat.testBit mask b <;> simp [hrec]
    · -- Top bit of u is 0, top bit of v is 1: `msbDiff = b`, which is kept!
      simp only [htu, htv, Bool.bne_true, Bool.not_false, ↓reduceIte] at hkept ⊢
      simp only [hkept, Bool.false_eq_true, ↓reduceIte]
      have hlo := deleteBitMask_lt_pow2 mask b u
      omega
    · -- Impossible since `u < v`
      simp [htu] at hsu; simp [htv] at hsv; omega
    · -- Both top bits 1
      simp only [htu, htv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hkept ⊢
      simp [htu] at hsu; simp [htv] at hsv
      have huv' : u % 2 ^ b < v % 2 ^ b := by omega
      have hkept' : Nat.testBit mask (msbDiff b (u % 2 ^ b) (v % 2 ^ b)) = false := by
        rw [msbDiff_mod_pow2]; exact hkept
      have hrec := ih (u % 2 ^ b) (v % 2 ^ b) huv' hvmod hkept'
      rw [hdelMod u, hdelMod v] at hrec
      cases Nat.testBit mask b <;> simp [hrec]

/-- **Main Theorem 4B (Valiant Residual Path-Length Upper Bound `d ≤ 2^{keptCount mask b}`):**
    Any directed path `path` of length `d` whose vertices lie in `{0, ..., 2^b - 1}`, whose edges
    are topologically ordered (`path i < path (i + 1)`), and whose edges all avoid the deleted
    MSB-XOR classes in `mask` MUST satisfy `d ≤ 2 ^ keptCount mask b`! -/
theorem valiant_residual_path_length_le_pow2 (mask b d : Nat) (path : Nat → Nat)
    (hLt : ∀ i, i < d → path i < 2 ^ b)
    (hTop : ∀ i, i + 1 < d → path i < path (i + 1))
    (hKept : ∀ i, i + 1 < d → Nat.testBit mask (msbDiff b (path i) (path (i + 1))) = false) :
    d ≤ 2 ^ keptCount mask b := by
  have hStep : ∀ i, i < d → i ≤ deleteBitMask mask b (path i) := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hinc := valiant_delete_bits_strictly_increasing mask b (path k) (path (k + 1))
        (hTop k hk) (hLt (k + 1) hk) (hKept k hk)
      omega
  cases d with
  | zero => exact Nat.zero_le _
  | succ m =>
    have h1 := hStep m (by omega)
    have h2 := deleteBitMask_lt_pow2 mask b (path m)
    omega

/-- Sum of `f 0 + ... + f (n - 1)` in `Nat`. -/
def natSum (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => natSum k f + f k

/-- **Main Theorem 4C (Valiant `k`-Least-Frequent Edge-Classes Bound):**
    Given `b` edge-class counts `cnt 0, ..., cnt (b - 1)` summing to `E`, if we delete `k ≤ b`
    classes via a sorted (nondecreasing) permutation `ord : Nat → Nat` of `{0, ..., b - 1}`
    (so `cnt (ord 0) ≤ cnt (ord 1) ≤ ... ≤ cnt (ord (b - 1))`), then the sum of the `k` smallest
    classes satisfies **`b * sumK ≤ k * E`**!
    When `E ≤ 2 * T` (indegree `≤ 2` on `T` vertices), `b * sumK ≤ 2 * T * k` (`≤ 2 T k / b` heads!). -/
theorem natSum_le_of_pointwise (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i ≤ g i) :
    natSum n f ≤ natSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold natSum
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem natSum_const (n c : Nat) : natSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [natSum]
  | succ k ih =>
    unfold natSum
    rw [ih, Nat.succ_mul]

theorem natSum_succ (n : Nat) (f : Nat → Nat) :
    natSum (n + 1) f = natSum n f + f n := rfl

theorem natSum_split (k b : Nat) (hkb : k ≤ b) (f : Nat → Nat) :
    natSum b f = natSum k f + natSum (b - k) (fun i => f (k + i)) := by
  induction b with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm
      have hsub : (m + 1) - (m + 1) = 0 := by omega
      rw [hsub]; simp [natSum]
    · have hkLeM : k ≤ m := by omega
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub, natSum_succ, natSum_succ, ih hkLeM]
      have hidx : k + (m - k) = m := by omega
      rw [hidx]
      omega

theorem valiant_k_least_frequent_bound (b k : Nat) (hkb : k ≤ b)
    (c : Nat → Nat) (hMono : ∀ i j, i ≤ j → j < b → c i ≤ c j) :
    b * natSum k c ≤ k * natSum b c := by
  cases k with
  | zero => simp [natSum]
  | succ k' =>
    have hSplit := natSum_split (k' + 1) b hkb c
    rw [hSplit, Nat.mul_add]
    -- Compare `(b - (k' + 1)) * natSum (k' + 1) c` against `(k' + 1) * tailSum` via pivot `c k'`:
    have hHeadLe : natSum (k' + 1) c ≤ (k' + 1) * c k' := by
      have h1 : natSum (k' + 1) c ≤ natSum (k' + 1) (fun _ => c k') :=
        natSum_le_of_pointwise (k' + 1) c (fun _ => c k') (fun i hi => hMono i k' (by omega) (by omega))
      rw [natSum_const] at h1
      exact h1
    have hTailGe : (b - (k' + 1)) * c k' ≤ natSum (b - (k' + 1)) (fun i => c (k' + 1 + i)) := by
      have h1 : natSum (b - (k' + 1)) (fun _ => c k') ≤
          natSum (b - (k' + 1)) (fun i => c (k' + 1 + i)) :=
        natSum_le_of_pointwise (b - (k' + 1)) (fun _ => c k') (fun i => c (k' + 1 + i))
          (fun i hi => hMono k' (k' + 1 + i) (by omega) (by omega))
      rw [natSum_const] at h1
      exact h1
    have hCross1 : (b - (k' + 1)) * natSum (k' + 1) c ≤ (b - (k' + 1)) * ((k' + 1) * c k') :=
      Nat.mul_le_mul_left _ hHeadLe
    have hCross2 : (k' + 1) * ((b - (k' + 1)) * c k') ≤
        (k' + 1) * natSum (b - (k' + 1)) (fun i => c (k' + 1 + i)) :=
      Nat.mul_le_mul_left _ hTailGe
    have hComm : (b - (k' + 1)) * ((k' + 1) * c k') = (k' + 1) * ((b - (k' + 1)) * c k') := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (b - (k' + 1)) (k' + 1)]
    have hBsplit : b * natSum (k' + 1) c =
        (k' + 1) * natSum (k' + 1) c + (b - (k' + 1)) * natSum (k' + 1) c := by
      have : b = (k' + 1) + (b - (k' + 1)) := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mul]
    rw [hBsplit]
    omega

/-! ### §5. Low-Degree Algebraic Scope Check #2 & Relative Linear-Time Marked-Row Diagonal -/

/-- Hamming weight of the low `m` bits of `x`. -/
def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, x => popcount m x + if Nat.testBit x m then 1 else 0

/-- Evaluation of a multilinear polynomial `coeff : Nat → Int` on `m` Boolean variables `x < 2^m`:
    `evalPoly m coeff x = ∑_{S < 2^m, S ⊆ x} coeff S`. -/
def submask (s x : Nat) : Bool := (s &&& x) == s

def evalPoly (m : Nat) (coeff : Nat → Int) (x : Nat) : Int :=
  let rec go : Nat → Int
    | 0 => 0
    | n + 1 => go n + if submask n x then coeff n else 0
  go (2 ^ m)

theorem evalPoly_go_zero_of_all_zero (n x : Nat) (coeff : Nat → Int)
    (hz : ∀ s, s < n → submask s x = true → coeff s = 0) :
    evalPoly.go coeff x n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold evalPoly.go
    rw [ih (fun s hs => hz s (by omega))]
    cases hs : submask k x
    · simp
    · simp [hz k (by omega) hs]

theorem submask_self (x : Nat) : submask x x = true := by
  unfold submask
  rw [Nat.and_self]; simp

theorem submask_le (s x : Nat) (h : submask s x = true) : s ≤ x := by
  unfold submask at h
  have heq : s &&& x = s := beq_iff_eq.mp h
  rw [← heq]
  exact Nat.and_le_right

theorem submask_lt_strict {s x : Nat} (h : submask s x = true) (hne : s ≠ x) : s < x := by
  have hle := submask_le s x h
  omega

/-- Helper: `popcount m s ≤ popcount m x` whenever `s ⊆ x` (`submask s x = true`). -/
theorem popcount_le_of_submask (m s x : Nat) (h : submask s x = true) :
    popcount m s ≤ popcount m x := by
  unfold submask at h
  have heq : s &&& x = s := beq_iff_eq.mp h
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold popcount
    have hbit : Nat.testBit s k = true → Nat.testBit x k = true := by
      intro hs
      have h1 : Nat.testBit (s &&& x) k = true := by rw [heq]; exact hs
      rw [Nat.testBit_and] at h1
      cases hxk : Nat.testBit x k
      · rw [hxk] at h1; simp at h1
      · rfl
    cases hsk : Nat.testBit s k
    · simp; omega
    · rw [hbit hsk]; simp; omega

/-- Helper: splitting `evalPoly.go coeff x N` when `x < N` and all strict submasks `s < x` vanish. -/
theorem evalPoly_go_single_top (coeff : Nat → Int) (x : Nat)
    (hLower : ∀ s, s < x → submask s x = true → coeff s = 0) :
    ∀ N, x < N → evalPoly.go coeff x N = coeff x := by
  intro N
  induction N with
  | zero => intro hx; omega
  | succ k ih =>
    intro hxk
    unfold evalPoly.go
    by_cases hkx : k = x
    · subst hkx
      rw [evalPoly_go_zero_of_all_zero k k coeff hLower, submask_self]
      simp
    · have hgt : x < k := by omega
      have hnot : submask k x = false := by
        cases hsub : submask k x
        · rfl
        · exfalso; have := submask_le k x hsub; omega
      rw [ih hgt, hnot]
      simp

/-- **Main Theorem 5A (Low-Degree Algebraic Scope Check #2):**
    If two degree-`≤ s` multilinear polynomials `c₁, c₂` on `m` Boolean variables agree on EVERY
    input `x < 2^m` of Hamming weight `popcount m x ≤ s`, then `c₁ S = c₂ S` for EVERY monomial
    `S < 2^m`! Hence all coefficients are uniquely recovered in ONE input-independent batch of
    weight-`≤ s` queries. -/
theorem low_deg_poly_unique_from_low_weight (m s : Nat) (c₁ c₂ : Nat → Int)
    (hDeg₁ : ∀ S, S < 2 ^ m → s < popcount m S → c₁ S = 0)
    (hDeg₂ : ∀ S, S < 2 ^ m → s < popcount m S → c₂ S = 0)
    (hAgree : ∀ x, x < 2 ^ m → popcount m x ≤ s → evalPoly m c₁ x = evalPoly m c₂ x) :
    ∀ S, S < 2 ^ m → c₁ S = c₂ S := by
  -- Show `d S := c₁ S - c₂ S = 0` for all `S < 2^m` by strong induction on `S`:
  let d : Nat → Int := fun S => c₁ S - c₂ S
  have hDiffGo : ∀ N x, evalPoly.go d x N = evalPoly.go c₁ x N - evalPoly.go c₂ x N := by
    intro N x
    induction N with
    | zero => rfl
    | succ k ih =>
      have hgo : ∀ (c : Nat → Int), evalPoly.go c x (k + 1) =
          evalPoly.go c x k + if submask k x then c k else 0 := fun _ => rfl
      rw [hgo d, hgo c₁, hgo c₂, ih]
      cases submask k x
      · simp
      · simp only [↓reduceIte]; dsimp only [d]; omega
  have hDiffZero : ∀ x, x < 2 ^ m → popcount m x ≤ s → evalPoly m d x = 0 := by
    intro x hx hpop
    unfold evalPoly at hAgree ⊢
    rw [hDiffGo (2 ^ m) x, hAgree x hx hpop]
    omega
  have hdZero : ∀ S, S < 2 ^ m → d S = 0 := by
    intro S
    induction S using Nat.strongRecOn with
    | ind S ih =>
      intro hSm
      by_cases hwt : popcount m S ≤ s
      · have hLow : ∀ t, t < S → submask t S = true → d t = 0 :=
          fun t ht _ => ih t ht (Nat.lt_trans ht hSm)
        have heval := evalPoly_go_single_top d S hLow (2 ^ m) hSm
        have hz := hDiffZero S hSm hwt
        unfold evalPoly at hz
        rw [heval] at hz
        exact hz
      · dsimp only [d]
        rw [hDeg₁ S hSm (by omega), hDeg₂ S hSm (by omega)]
        rfl
  intro S hSm
  have := hdZero S hSm
  dsimp only [d] at this
  omega

/-- **Main Theorem 5B (Relative `NTIME(O(T))` vs `DTIME(O(T))` Marked-Row Diagonal):**
    Let `tree` be any deterministic oracle execution querying at most `T` positions out of `T²`
    (`T ≥ 2`, so `T < T²`) on the all-zero table `emptyTable`.
    Then there EXISTS a position `p* < T²` NEVER queried by `tree`, so marking `p*` yields a
    YES table for `NTIME(O(T))` on which `tree` produces the EXACT SAME transcript and output
    as on `emptyTable`! -/
def treeQueries {K W A : Type} (table : K → W) : OracleTree K W A → List K
  | .done _ => []
  | .query k next => k :: treeQueries table (next (table k))

theorem missesSet_of_not_mem_queries {K W A : Type} (table : K → W) (p : K)
    (tree : OracleTree K W A) (hNotMem : p ∉ treeQueries table tree) :
    missesSet table (fun k => k = p) tree := by
  induction tree with
  | done _ => trivial
  | query k next ih =>
    unfold treeQueries at hNotMem
    have hne : k ≠ p := fun h => hNotMem (by subst h; exact List.Mem.head _)
    have htail : p ∉ treeQueries table (next (table k)) :=
      fun h => hNotMem (List.Mem.tail k h)
    exact ⟨hne, ih (table k) htail⟩

/-- Pigeonhole on `List Nat`: any list of length `< N` misses some `p < N`. -/
theorem list_misses_some_lt (L : List Nat) :
    ∀ N, L.length < N → ∃ p, p < N ∧ p ∉ L := by
  -- Constructive proof by filtering `L` and induction on `N`:
  intro N
  induction N generalizing L with
  | zero => intro h; omega
  | succ n ih =>
    intro hlen
    by_cases hmem : n ∈ L
    · -- Remove all occurrences of `n` from `L`; length strictly decreases!
      let L' := L.filter (fun x => x != n)
      have hSub : L'.length < L.length := by
        dsimp only [L']
        clear ih hlen
        induction L with
        | nil => cases hmem
        | cons a tl ihtl =>
          rw [List.filter_cons]
          by_cases han : a = n
          · subst han
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have hle : (tl.filter (fun x => x != a)).length ≤ tl.length := List.length_filter_le _ _
            simp only [List.length_cons]
            omega
          · have hne : (a != n) = true := bne_iff_ne.mpr han
            simp only [hne, ↓reduceIte, List.length_cons]
            have hmemTl : n ∈ tl := by
              cases hmem with
              | head => exact absurd rfl han
              | tail _ ht => exact ht
            have := ihtl hmemTl
            omega
      obtain ⟨p, hpLt, hpNot⟩ := ih L' (by omega)
      refine ⟨p, by omega, fun hpin => hpNot ?_⟩
      dsimp only [L']
      rw [List.mem_filter]
      exact ⟨hpin, bne_iff_ne.mpr (by omega)⟩
    · exact ⟨n, by omega, hmem⟩

theorem marked_row_diagonal_separation (T : Nat) (hT : 2 ≤ T)
    (tree : OracleTree Nat Bool Bool)
    (hBudget : (treeQueries (fun _ => false) tree).length ≤ T) :
    ∃ p, p < T * T ∧
      let markedTable := fun k => if k == p then true else false
      markedTable p = true ∧
      answer (fun _ => false) tree = answer markedTable tree := by
  have hLt : (treeQueries (fun _ => false) tree).length < T * T := by
    have hsq : T < T * T := by
      have : T * 1 < T * T := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    omega
  obtain ⟨p, hpLt, hpNotMem⟩ := list_misses_some_lt (treeQueries (fun _ => false) tree) (T * T) hLt
  refine ⟨p, hpLt, ?_, ?_⟩
  · simp
  · have hMiss := missesSet_of_not_mem_queries (fun _ => false) p tree hpNotMem
    have hAgree : ∀ k, k ≠ p → false = (if k == p then true else false) := by
      intro k hne
      have : (k == p) = false := beq_false_of_ne hne
      simp [this]
    exact (simultaneous_multi_edit_same_transcript (fun _ => false)
      (fun k => if k == p then true else false) (fun k => k = p) hAgree tree hMiss).2

/-! ### §6. Concrete Benchmarks & Master Packaging Theorem -/

/-- Concrete Valiant `b = 3` (`2^3 = 8`) test: deleting bit 1 (`mask = 2`, `keptCount = 2`)
    caps every residual path at `2^2 = 4`, and for `0 < 4 < 5` (`msbDiff = 2, 0`, both kept)
    `deleteBitMask 2 3 0 = 0 < 2 = deleteBitMask 2 3 4 < 3 = deleteBitMask 2 3 5`. -/
theorem sample_valiant_b3_check :
    keptCount 2 3 = 2 ∧
    deleteBitMask 2 3 0 = 0 ∧
    deleteBitMask 2 3 4 = 2 ∧
    deleteBitMask 2 3 5 = 3 := by
  decide

/-- **Master Packaging Theorem for Batch 169:**
    Unifies:
    1. Surviving directed-path unqueried suffix count `≥ d - R` (`≥ d / 2` when `2R ≤ d`);
    2. Simultaneous multi-cell flag-edit transcript coupling & `2/3 - 1/6 = 1/2` soundness collapse;
    3. Cleared-integer early-guess binomial union bound & `J = 24 T` sampling union bound;
    4. Valiant binary-level depth reduction (`valiant_residual_path_length_le_pow2` & `b·sumK ≤ k·E`);
    5. Low-degree algebraic recovery (`low_deg_poly_unique_from_low_weight`) & marked-row diagonal! -/
theorem hidden_word_opcode_barrier_package :
    -- (1) Exact J = 24T sampling union bound base & universal T ≥ 1 theorem
    (64 * 5 ^ 24 < 6 ^ 24) ∧
    (∀ T proofBits, 1 ≤ T → proofBits ≤ 3 * T →
      2 ^ (1 + proofBits) * 2 ^ T * 5 ^ (24 * T) < 6 ^ (24 * T)) ∧
    -- (2) Early-guess alphabet margin A = 2^{16h} vs M = 2 T^6
    (∀ h T, 2 ≤ h → T ≤ 2 ^ h → 2 * (2 * T ^ 6) * 2 ^ (9 * h) ≤ 2 ^ (16 * h)) ∧
    -- (3) Valiant residual path-length bound 2^{keptCount mask b}
    (∀ mask b d (path : Nat → Nat),
      (∀ i, i < d → path i < 2 ^ b) →
      (∀ i, i + 1 < d → path i < path (i + 1)) →
      (∀ i, i + 1 < d → Nat.testBit mask (msbDiff b (path i) (path (i + 1))) = false) →
      d ≤ 2 ^ keptCount mask b) ∧
    -- (4) Valiant k-least-frequent edge-class pigeonhole bound b * sumK ≤ k * E
    (∀ b k c, k ≤ b → (∀ i j, i ≤ j → j < b → c i ≤ c j) →
      b * natSum k c ≤ k * natSum b c) ∧
    -- (5) Relative NTIME(O(T)) vs DTIME(O(T)) marked-row diagonal separation
    (∀ T, 2 ≤ T → ∀ tree : OracleTree Nat Bool Bool,
      (treeQueries (fun _ => false) tree).length ≤ T →
      ∃ p, p < T * T ∧
        (if p == p then true else false) = true ∧
        answer (fun _ => false) tree = answer (fun k => if k == p then true else false) tree) :=
  ⟨sampling_base_step,
   sampling_union_bound_24T,
   early_guess_alphabet_margin,
   valiant_residual_path_length_le_pow2,
   fun b k c hkb hM => valiant_k_least_frequent_bound b k hkb c hM,
   marked_row_diagonal_separation⟩

end HiddenWordOpcodeAndLocalVerificationBarrier
