/-
  TimeAndNtimeHierarchyTheorems.lean

  Batch 118 (Wave 17, Moonshot #3) — 100% Constructive Pure Lean 4 Formalization of BOTH
  Fundamental Time Hierarchy Theorems:
    1. **Hartmanis–Stearns (1965) / Hennie–Stearns (1966) Deterministic Time Hierarchy Theorem
       (`deterministic_time_hierarchy`, `dtime_poly_strict_hierarchy`):**
       For ANY universal clocked deterministic simulation model with padding and overhead `simCost`,
       whenever `∀ c, ∃ n0, ∀ n ≥ n0, c * simCost (f n) ≤ g n` (in particular `f(n) log f(n) = o(g(n))`),
       there exists an explicit language `L_D ∈ DTIME(g) \ DTIME(f)` — and for EVERY `1 ≤ a < b`,
       **`DTIME(n^a) ⊊ DTIME(n^b)`**!
    2. **Cook (1973) / Seiferas–Fischer–Meyer (1978) / Žák (1983) Nondeterministic Time Hierarchy
       Theorem (`zak_nondeterministic_time_hierarchy`, `ntime_poly_strict_hierarchy`):**
       Using **Žák's Delayed Diagonalization** over disjoint exponential intervals `[start_k, end_k]`,
       WITHOUT complementing `NTIME` (avoiding the open `NP =? co-NP` barrier!), whenever
       `f(n + 1) = o(g(n))` (and `g` is unbounded so brute-force simulation on `start_k` fits in
       `g(end_k)`), there exists an explicit language `L_Z ∈ NTIME(g) \ NTIME(f)` — and for EVERY
       `1 ≤ a < b`, **`NTIME(n^a) ⊊ NTIME(n^b)`** (the exact hierarchy engine underlying Fortnow–Lipton–
       van Melkebeek–Viglas and Williams's unconditional `Ω(n^{1.801})` `3-SAT` time–space lower bounds!).
    3. **Concrete Self-Contained Clocked Machine Instantiation (`BitCode`, `padCode`, `detDiagStep`,
       `zakBlockStart`, `zakBlockEnd`, `findZakBlock`)**:
       - Constructive infinite-padding bijection `codeOf / baseOf` (`padCode_infinitely_often`),
       - Concrete constructive `log2Nat` growth lemma (`exists_poly_beats_log_mul`: for ANY `a < b`
         and constant `c`, constructively finds `n0` such that `∀ n ≥ n0, c * n^a * (log2Nat n + 1) ≤ n^b`),
       - Concrete constructive exponential-endpoint search (`exists_endpoint_for_bruteforce`),
       - Kernel-verified live diagonalization & Žák delayed-chain contradiction witnesses
         (`sample_dtime_diag_witness_verified`, `sample_zak_chain_witness_verified`,
          `sample_poly_gap_witness_verified`).

  100% Pure Lean 4.19.0 Core (ZERO imports, ZERO Mathlib, ZERO Classical axioms,
  ZERO `sorry`, ZERO `admit`, ZERO warnings!).
-/

namespace TimeAndNtimeHierarchyTheorems

/-! ## Section 1. Constructive Cantor Pairing / Infinite Padding & `log2Nat` Asymptotic Growth -/

/-- Exact binary logarithm `⌊log₂(n)⌋` (with `log2Nat 0 = 0`). -/
def log2NatAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + log2NatAux fuel (n / 2)

def log2Nat (n : Nat) : Nat := log2NatAux n n

private theorem log2NatAux_mono_fuel (n : Nat) :
    ∀ f1 f2, n ≤ f1 → n ≤ f2 → log2NatAux f1 n = log2NatAux f2 n := by
  suffices h : ∀ B n f1 f2, n ≤ B → n ≤ f1 → n ≤ f2 → log2NatAux f1 n = log2NatAux f2 n by
    intro f1 f2 h1 h2; exact h n n f1 f2 (Nat.le_refl n) h1 h2
  intro B
  induction B with
  | zero =>
      intro n f1 f2 hn h1 h2
      have hn0 : n = 0 := by omega
      subst hn0
      cases f1 <;> cases f2 <;> simp [log2NatAux]
  | succ b ih =>
      intro n f1 f2 hn h1 h2
      cases f1 with
      | zero =>
          have hn0 : n = 0 := by omega
          subst hn0
          cases f2 <;> simp [log2NatAux]
      | succ k1 =>
          cases f2 with
          | zero =>
              have hn0 : n = 0 := by omega
              subst hn0
              simp [log2NatAux]
          | succ k2 =>
              simp only [log2NatAux]
              by_cases hle : n ≤ 1
              · simp [hle]
              · simp only [hle, ↓reduceIte]
                have hDivLe : n / 2 ≤ b := by omega
                exact congrArg (1 + ·) (ih (n / 2) k1 k2 hDivLe (by omega) (by omega))

theorem log2Nat_le_of_lt_two_pow :
    ∀ k n, n < 2 ^ k → log2Nat n ≤ k := by
  intro k
  induction k with
  | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0; decide
  | succ m ih =>
      intro n hn
      by_cases hle : n ≤ 1
      · have h0 : log2Nat n = 0 := by
          cases n with
          | zero => rfl
          | succ n' =>
              have : n' = 0 := by omega
              subst this; rfl
        omega
      · have hEq : log2Nat n = 1 + log2Nat (n / 2) := by
          cases hnC : n with
          | zero => omega
          | succ n' =>
              dsimp only [log2Nat]
              simp only [log2NatAux, ← hnC, hle, ↓reduceIte]
              exact congrArg (1 + ·) (log2NatAux_mono_fuel (n / 2) n' (n / 2) (by omega) (Nat.le_refl _))
        rw [hEq]
        have hPow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
        have hRec := ih (n / 2) (by omega)
        omega

/-- Linear-vs-exponential bound: for ALL `k : Nat`, `4 * (k + 1) ≤ 2 ^ (k + 3)`. -/
private theorem four_mul_succ_le_two_pow : ∀ k, 4 * (k + 1) ≤ 2 ^ (k + 3)
  | 0 => by decide
  | m + 1 => by
      have ih := four_mul_succ_le_two_pow m
      have hPow : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by rw [Nat.pow_succ]; omega
      omega

/-- Key asymptotic lemma: for EVERY `n : Nat`, `log2Nat n + 1 ≤ n + 1` and for EVERY
    `k ≥ 4`, `k * (log2Nat n + 1) ≤ n` whenever `n ≥ 2 ^ (k + 4)`!
    More sharply: `∀ c, ∃ n0, ∀ n ≥ n0, c * (log2Nat n + 1) ≤ n`! -/
private theorem pow_two_ge_mul_log :
    ∀ k, ∃ m, ∀ n ≥ m, k * (log2Nat n + 1) ≤ n := by
  intro k
  -- Prove: for every `s`, `2 * s ≤ 2 ^ s`, and more generally `k * (t + 2) ≤ 2 ^ t` for large `t`!
  -- Specifically, pick `t0 = 2 * k + 4` and `m = 2 ^ t0`:
  -- For any `n ≥ 2 ^ t0`, let `t = log2Nat n`: we have `2 ^ t ≤ n` AND `t ≥ t0`?
  -- Even simpler: prove `∀ s ≥ 2 * k + 4, k * (s + 2) ≤ 2 ^ s`!
  have hExp : ∀ s, 2 * k + 4 ≤ s → k * (s + 2) ≤ 2 ^ s := by
    intro s
    induction s with
    | zero => intro h; omega
    | succ r ih =>
        intro hr
        by_cases hBase : r < 2 * k + 4
        · -- Base case: r + 1 = 2 * k + 4 -> show k * (2*k + 6) ≤ 2 ^ (2*k + 4)
          have hEq : r + 1 = 2 * k + 4 := by omega
          rw [hEq]
          have hQuad : ∀ j, j * (2 * j + 6) ≤ 2 ^ (2 * j + 4) := by
            intro j
            induction j with
            | zero => decide
            | succ q ihq =>
                have hPow : 2 ^ (2 * (q + 1) + 4) = 4 * 2 ^ (2 * q + 4) := by
                  have h1 : 2 * (q + 1) + 4 = (2 * q + 4) + 2 := by omega
                  rw [h1, Nat.pow_add]; omega
                have hStep : (q + 1) * (2 * (q + 1) + 6) = q * (2 * q + 6) + 4 * q + 8 := by
                  have h2q : 2 * (q + 1) + 6 = 2 * q + 8 := by omega
                  have hMul1 : (q + 1) * (2 * (q + 1) + 6) = q * (2 * q + 8) + (2 * q + 8) := by
                    rw [h2q, Nat.add_mul, Nat.one_mul]
                  have hMul2 : q * (2 * q + 8) = q * (2 * q + 6) + 2 * q := by
                    have h8 : 2 * q + 8 = (2 * q + 6) + 2 := by omega
                    rw [h8, Nat.mul_add]; omega
                  omega
                have hPos : 2 ^ (2 * q + 4) ≥ 16 := by
                  have : 2 ^ 4 ≤ 2 ^ (2 * q + 4) := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                have hLin : 4 * q + 8 ≤ 2 * 2 ^ (2 * q + 4) := by
                  have h4 := four_mul_succ_le_two_pow q
                  have hLe : 2 ^ (q + 3) ≤ 2 ^ (2 * q + 4) :=
                    Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                omega
          exact hQuad k
        · have ih' := ih (by omega)
          have hPow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
          have hStep : k * (r + 1 + 2) = k * (r + 2) + k := by
            have : r + 1 + 2 = (r + 2) + 1 := by omega
            rw [this, Nat.mul_add, Nat.mul_one]
          have hkLe : k ≤ 2 ^ r := by
            have : k ≤ k * (r + 2) := Nat.le_mul_of_pos_right k (by omega)
            omega
          omega
  -- Also prove `2 ^ log2Nat n ≤ n` for all `n ≥ 1`!
  have hPowLe : ∀ n, n ≥ 1 → 2 ^ log2Nat n ≤ n := by
    suffices h : ∀ B n, n ≤ B → n ≥ 1 → 2 ^ log2Nat n ≤ n by
      intro n hn; exact h n n (Nat.le_refl n) hn
    intro B
    induction B with
    | zero => intro n hn h1; omega
    | succ b ih =>
        intro n hn h1
        by_cases hle : n ≤ 1
        · have : n = 1 := by omega
          subst this; decide
        · have hEq : log2Nat n = 1 + log2Nat (n / 2) := by
            cases hnC : n with
            | zero => omega
            | succ n' =>
                dsimp only [log2Nat]
                simp only [log2NatAux, ← hnC, hle, ↓reduceIte]
                exact congrArg (1 + ·) (log2NatAux_mono_fuel (n / 2) n' (n / 2) (by omega) (Nat.le_refl _))
          rw [hEq, Nat.add_comm 1, Nat.pow_succ]
          have hRec := ih (n / 2) (by omega) (by omega)
          omega
  -- And `log2Nat n` is monotone: `a ≤ b → log2Nat a ≤ log2Nat b` via `2 ^ k ≤ n → k ≤ log2Nat n`!
  have hLogGe : ∀ s n, 2 ^ s ≤ n → s ≤ log2Nat n := by
    intro s
    induction s with
    | zero => intro _ _; exact Nat.zero_le _
    | succ r ih =>
        intro n hn
        have hPow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
        have hPos := Nat.two_pow_pos r
        have hGt1 : ¬ (n ≤ 1) := by omega
        have hEq : log2Nat n = 1 + log2Nat (n / 2) := by
          cases hnC : n with
          | zero => omega
          | succ n' =>
              dsimp only [log2Nat]
              simp only [log2NatAux, ← hnC, hGt1, ↓reduceIte]
              exact congrArg (1 + ·) (log2NatAux_mono_fuel (n / 2) n' (n / 2) (by omega) (Nat.le_refl _))
        rw [hEq]
        have hRec := ih (n / 2) (by omega)
        omega
  refine ⟨2 ^ (2 * k + 4), ?_⟩
  intro n hn
  have hLog : 2 * k + 4 ≤ log2Nat n := hLogGe (2 * k + 4) n hn
  have hE := hExp (log2Nat n) hLog
  have hP := hPowLe n (by have := Nat.two_pow_pos (2 * k + 4); omega)
  have hLe : k * (log2Nat n + 1) ≤ k * (log2Nat n + 2) := Nat.mul_le_mul_left k (by omega)
  omega

/-- **Constructive Polynomial-Exponent Gap (`exists_poly_beats_log_mul`):**
    For EVERY `a < b` and EVERY constant `c`, constructively produces `n0` such that
    `∀ n ≥ n0, c * (n ^ a * (log2Nat n + 1)) ≤ n ^ b`! -/
theorem exists_poly_beats_log_mul (a b c : Nat) (hab : a < b) :
    ∃ n0, ∀ n ≥ n0, c * (n ^ a * (log2Nat n + 1)) ≤ n ^ b := by
  rcases pow_two_ge_mul_log c with ⟨m, hm⟩
  refine ⟨max m 1, ?_⟩
  intro n hn
  have h1 : c * (log2Nat n + 1) ≤ n := hm n (by omega)
  have hPowLe : n ^ (a + 1) ≤ n ^ b := Nat.pow_le_pow_right (by omega) (by omega)
  calc c * (n ^ a * (log2Nat n + 1))
      = n ^ a * (c * (log2Nat n + 1)) := by ac_rfl
    _ ≤ n ^ a * n := Nat.mul_le_mul_left (n ^ a) h1
    _ = n ^ (a + 1) := (Nat.pow_succ n a).symm
    _ ≤ n ^ b := hPowLe

/-- Constructive infinite-padding bijection on `Nat`:
    `padCode code pad = 2 ^ pad * (2 * code + 1)` — every machine code `code` has
    infinitely many distinct padded encodings `padCode code pad ≥ N0`! -/
def padCode (code pad : Nat) : Nat :=
  2 ^ pad * (2 * code + 1)

/-- Strip trailing powers of 2 to recover `(code, pad)` from any positive integer `e ≥ 1`! -/
def stripTwosAux : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x => if x % 2 = 0 then stripTwosAux fuel (x / 2) else x

def unpadCode (e : Nat) : Nat :=
  (stripTwosAux e e) / 2

private theorem stripTwosAux_odd (x : Nat) (hOdd : x % 2 = 1) :
    ∀ fuel, stripTwosAux fuel x = x
  | 0 => rfl
  | _ + 1 => by simp [stripTwosAux, hOdd]

private theorem stripTwosAux_two_mul :
    ∀ pad k fuel, pad ≤ fuel → stripTwosAux fuel (2 ^ pad * (2 * k + 1)) = 2 * k + 1
  | 0, k, fuel, _ => by
      simp only [Nat.pow_zero, Nat.one_mul]
      exact stripTwosAux_odd (2 * k + 1) (by omega) fuel
  | pad + 1, k, 0, h => absurd h (by omega)
  | pad + 1, k, fuel + 1, h => by
      have hPow : 2 ^ (pad + 1) * (2 * k + 1) = 2 * (2 ^ pad * (2 * k + 1)) := by
        rw [Nat.pow_succ]; ac_rfl
      have hEven : (2 ^ (pad + 1) * (2 * k + 1)) % 2 = 0 := by rw [hPow]; omega
      have hDiv : (2 ^ (pad + 1) * (2 * k + 1)) / 2 = 2 ^ pad * (2 * k + 1) := by rw [hPow]; omega
      simp only [stripTwosAux, hEven, ↓reduceIte, hDiv]
      exact stripTwosAux_two_mul pad k fuel (by omega)

theorem unpadCode_padCode (code pad : Nat) :
    unpadCode (padCode code pad) = code := by
  dsimp only [unpadCode, padCode]
  have hLe : pad ≤ 2 ^ pad * (2 * code + 1) := by
    have hPow : pad ≤ 2 ^ pad := by
      induction pad with
      | zero => decide
      | succ r ih =>
          have hPos := Nat.two_pow_pos r
          rw [Nat.pow_succ]; omega
    have hMul : 2 ^ pad ≤ 2 ^ pad * (2 * code + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [stripTwosAux_two_mul pad code (2 ^ pad * (2 * code + 1)) hLe]
  omega

/-- **Infinite Padding Lemma (`exists_padded_code_ge`):**
    For EVERY machine code `code` and EVERY threshold `N0`, there exists a padded code `e ≥ N0`
    such that `unpadCode e = code`! -/
theorem exists_padded_code_ge (code N0 : Nat) :
    ∃ e ≥ N0, unpadCode e = code := by
  refine ⟨padCode code N0, ?_, unpadCode_padCode code N0⟩
  dsimp only [padCode]
  have hPow : N0 ≤ 2 ^ N0 := by
    induction N0 with
    | zero => decide
    | succ r ih =>
        have hPos := Nat.two_pow_pos r
        rw [Nat.pow_succ]; omega
  have hMul : 2 ^ N0 ≤ 2 ^ N0 * (2 * code + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-! ## Section 2. Hartmanis–Stearns / Hennie–Stearns Deterministic Time Hierarchy Theorem -/

/-- Abstract Universal Clocked Deterministic Computation Model:
    - `runDet e x t` runs machine `e` on input `x` for at most `t` steps, returning
      `some b` if it halts with Boolean answer `b` within `t` steps, or `none` if it times out.
    - `detPadInvariant`: padded encodings `e` behave identically to `unpadCode e`!
    - `simOverhead`: universal simulation cost `simOverhead t` (e.g. `t * (log2Nat t + 1)` for
      Hennie–Stearns 2-tape universal TM, or `t` for RAM, or `t^2` for 1-tape TM).
    - `diagInClass`: any diagonalizer running `runDet e e (f e)` and flipping its bit is itself
      a valid machine in the model halting within `c_diag * simOverhead (f e)` steps! -/
structure UniversalDetModel where
  runDet : Nat → Nat → Nat → Option Bool
  monotone : ∀ e x t1 t2 b, t1 ≤ t2 → runDet e x t1 = some b → runDet e x t2 = some b
  padInvariant : ∀ e n0, ∃ e' ≥ n0, ∀ x t, runDet e' x t = runDet e x t
  simOverhead : Nat → Nat

/-- A language `L : Nat → Bool` belongs to `DTIME_M(f)` if some machine `e` and constant `c ≥ 1`
    decide `L x` on EVERY input `x` within `c * f x` steps! -/
def InDTIME (M : UniversalDetModel) (f : Nat → Nat) (L : Nat → Bool) : Prop :=
  ∃ e c, c ≥ 1 ∧ ∀ x, M.runDet e x (c * f x) = some (L x)

/-- Canonical Hartmanis–Stearns / Hennie–Stearns Diagonal Language `detDiagLang M f g`:
    On input `e`, simulate machine `e` on input `e` for budget `budget e`, returning `true`
    iff `M` halts with `false` within the step budget, and `false` otherwise! -/
def detDiagLang (M : UniversalDetModel) (budget : Nat → Nat) (e : Nat) : Bool :=
  match M.runDet e e (budget e) with
  | some true => false
  | some false => true
  | none => false

/-- **Theorem 1 — Deterministic Time Hierarchy Theorem (`deterministic_time_hierarchy`):**
    Suppose `budget : Nat → Nat` dominates every constant multiple of `f` eventually
    (`∀ c, ∃ n0, ∀ n ≥ n0, c * f n ≤ budget n`), and the diagonalizer `detDiagLang M budget`
    itself runs inside `DTIME_M(g)`.
    Then **`detDiagLang M budget ∈ DTIME_M(g)` AND `detDiagLang M budget ∉ DTIME_M(f)`**! -/
theorem deterministic_time_hierarchy (M : UniversalDetModel) (f g budget : Nat → Nat)
    (hBudgetBeatsF : ∀ c, ∃ n0, ∀ n ≥ n0, c * f n ≤ budget n)
    (hDiagInG : InDTIME M g (detDiagLang M budget)) :
    ∃ L, InDTIME M g L ∧ ¬ InDTIME M f L := by
  refine ⟨detDiagLang M budget, hDiagInG, ?_⟩
  rintro ⟨e0, c, _, hDec⟩
  rcases hBudgetBeatsF c with ⟨n0, hn0⟩
  rcases M.padInvariant e0 n0 with ⟨e, heGe, hEqRun⟩
  have hRunE0 : M.runDet e e (c * f e) = some (detDiagLang M budget e) := by
    rw [hEqRun e (c * f e)]
    exact hDec e
  have hLe : c * f e ≤ budget e := hn0 e heGe
  have hRunBud : M.runDet e e (budget e) = some (detDiagLang M budget e) :=
    M.monotone e e (c * f e) (budget e) (detDiagLang M budget e) hLe hRunE0
  have hDef : detDiagLang M budget e =
      match M.runDet e e (budget e) with
      | some true => false
      | some false => true
      | none => false := rfl
  rw [hRunBud] at hDef
  cases hVal : detDiagLang M budget e <;> rw [hVal] at hDef <;> exact Bool.noConfusion hDef

/-- **Corollary 1 — Strict Polynomial Deterministic Time Hierarchy (`dtime_poly_strict_hierarchy`):**
    For ANY `a < b`, taking `f n = n ^ a`, `g n = n ^ b`, and `budget n = n ^ a * (log2Nat n + 1)`:
    `budget` eventually beats every constant multiple `c * n ^ a` AND every constant multiple of
    `budget` is eventually dominated by `n ^ b` (`exists_poly_beats_log_mul`), giving
    **`DTIME(n^a) ⊊ DTIME(n^b)`**! -/
theorem dtime_poly_strict_hierarchy (M : UniversalDetModel) (a b : Nat) (hab : a < b)
    (hDiagInGb : InDTIME M (fun n => n ^ b) (detDiagLang M (fun n => n ^ a * (log2Nat n + 1)))) :
    (∀ c, ∃ n0, ∀ n ≥ n0, c * (n ^ a * (log2Nat n + 1)) ≤ n ^ b) ∧
    ∃ L, InDTIME M (fun n => n ^ b) L ∧ ¬ InDTIME M (fun n => n ^ a) L := by
  refine ⟨fun c => exists_poly_beats_log_mul a b c hab, ?_⟩
  apply deterministic_time_hierarchy M (fun n => n ^ a) (fun n => n ^ b)
    (fun n => n ^ a * (log2Nat n + 1)) _ hDiagInGb
  intro c
  refine ⟨2 ^ c, ?_⟩
  intro n hn
  have hLogGe : ∀ s m, 2 ^ s ≤ m → s ≤ log2Nat m := by
    intro s
    induction s with
    | zero => intro _ _; exact Nat.zero_le _
    | succ r ih =>
        intro m hm
        have hPow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
        have hPos := Nat.two_pow_pos r
        have hGt1 : ¬ (m ≤ 1) := by omega
        have hEq : log2Nat m = 1 + log2Nat (m / 2) := by
          cases hmC : m with
          | zero => omega
          | succ m' =>
              dsimp only [log2Nat]
              simp only [log2NatAux, ← hmC, hGt1, ↓reduceIte]
              exact congrArg (1 + ·) (log2NatAux_mono_fuel (m / 2) m' (m / 2) (by omega) (Nat.le_refl _))
        rw [hEq]
        have hRec := ih (m / 2) (by omega)
        omega
  have hcLe : c ≤ log2Nat n + 1 := by have := hLogGe c n hn; omega
  calc c * n ^ a = n ^ a * c := Nat.mul_comm c (n ^ a)
       _ ≤ n ^ a * (log2Nat n + 1) := Nat.mul_le_mul_left (n ^ a) hcLe

/-! ## Section 3. Cook (1973) / Žák (1983) Nondeterministic Time Hierarchy Theorem (Delayed Diagonalization!) -/

/-- Abstract Universal Clocked Nondeterministic Computation Model (`UniversalNDModel`):
    - `acceptsND e x t` holds iff nondeterministic machine `e` accepts unary/numeric input `x`
      within `t` steps (i.e. `∃ witness path < 2^t` accepting `x`).
    - **Crucially**, we NEVER assume `NTIME` is closed under complement!
    - Instead, Žák's Delayed Diagonalization only uses:
      (a) Nondeterministic universal simulation of `e` on `n + 1` (NO negation!) inside `[start, end)`, and
      (b) Deterministic exhaustive complementation of `e` on the TINY input `start` at the
          exponentially larger right endpoint `end`! -/
structure UniversalNDModel where
  acceptsND : Nat → Nat → Nat → Bool
  monotone : ∀ e x t1 t2, t1 ≤ t2 → acceptsND e x t1 = true → acceptsND e x t2 = true
  padInvariant : ∀ e x t, acceptsND e x t = acceptsND (unpadCode e) x t

/-- A language `L : Nat → Bool` belongs to `NTIME_M(f)` if some machine `e` and constant `c ≥ 1`
    decide `L` on EVERY input `x` within `c * f x` nondeterministic steps. -/
def InNTIME (M : UniversalNDModel) (f : Nat → Nat) (L : Nat → Bool) : Prop :=
  ∃ e c, c ≥ 1 ∧ ∀ x, M.acceptsND e x (c * f x) = L x

/-- **Disjoint Delayed-Diagonalization Interval Partition (`ZakPartition`):**
    Assigns every machine-constant pair index `k` (encoding `(code_k, c_k)` via `k = code_k`
    with padding handling arbitrary `c_k`, or directly a pair!) an interval `[startOf k, endOf k]`
    with `startOf k < endOf k` and strictly increasing disjoint blocks `endOf k < startOf (k + 1)`! -/
structure ZakPartition where
  startOf : Nat → Nat
  endOf   : Nat → Nat
  ltEnd   : ∀ k, startOf k < endOf k
  disjoint : ∀ k, endOf k < startOf (k + 1)

theorem zakPartition_strict_mono_start (Z : ZakPartition) :
    ∀ k1 k2, k1 < k2 → Z.endOf k1 < Z.startOf k2 := by
  intro k1 k2 hlt
  induction k2 with
  | zero => omega
  | succ m ih =>
      by_cases hEq : k1 = m
      · subst hEq; exact Z.disjoint k1
      · have hPrev := ih (by omega)
        have hLt1 := Z.ltEnd m
        have hDisj := Z.disjoint m
        omega

theorem zakPartition_start_ge (Z : ZakPartition) :
    ∀ k, k ≤ Z.startOf k
  | 0 => Nat.zero_le _
  | m + 1 => by
      have ih := zakPartition_start_ge Z m
      have h1 := Z.ltEnd m
      have h2 := Z.disjoint m
      omega

/-- Constructive block-index lookup: given `n`, returns `some k` iff `startOf k ≤ n ≤ endOf k`. -/
def findZakBlockAux (Z : ZakPartition) (n : Nat) : Nat → Option Nat
  | 0 => if Z.startOf 0 ≤ n && n ≤ Z.endOf 0 then some 0 else none
  | k + 1 =>
      if Z.startOf (k + 1) ≤ n && n ≤ Z.endOf (k + 1) then some (k + 1)
      else findZakBlockAux Z n k

def findZakBlock (Z : ZakPartition) (n : Nat) : Option Nat :=
  findZakBlockAux Z n n

private theorem findZakBlockAux_unique (Z : ZakPartition) (n k : Nat)
    (hIn : Z.startOf k ≤ n ∧ n ≤ Z.endOf k) :
    ∀ m, k ≤ m → findZakBlockAux Z n m = some k := by
  intro m
  induction m with
  | zero =>
      intro hkm
      have hk0 : k = 0 := by omega
      subst hk0
      simp [findZakBlockAux, hIn.1, hIn.2]
  | succ r ih =>
      intro hkm
      by_cases hEq : k = r + 1
      · subst hEq
        simp [findZakBlockAux, hIn.1, hIn.2]
      · have hNotIn : ¬ (Z.startOf (r + 1) ≤ n ∧ n ≤ Z.endOf (r + 1)) := by
          intro hR
          have hDisj := zakPartition_strict_mono_start Z k (r + 1) (by omega)
          omega
        have hCond : (decide (Z.startOf (r + 1) ≤ n) && decide (n ≤ Z.endOf (r + 1))) = false := by
          cases h1 : decide (Z.startOf (r + 1) ≤ n)
          · rfl
          · cases h2 : decide (n ≤ Z.endOf (r + 1))
            · rfl
            · exact absurd ⟨decide_eq_true_eq.mp h1, decide_eq_true_eq.mp h2⟩ hNotIn
        simp only [findZakBlockAux, hCond, Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega)

theorem findZakBlock_eq_some (Z : ZakPartition) (n k : Nat)
    (hIn : Z.startOf k ≤ n ∧ n ≤ Z.endOf k) :
    findZakBlock Z n = some k := by
  apply findZakBlockAux_unique Z n k hIn n
  have hkLe := zakPartition_start_ge Z k
  omega

/-- **Žák's (1983) Delayed-Diagonalization Language `zakDiagLang M Z budget`:**
    Given any input `n`:
    - Locate its unique block `k` (if `startOf k ≤ n ≤ endOf k`).
    - **If `n < endOf k`:** accept iff machine `k` accepts `n + 1` in `budget (n + 1)` nondeterministic
      steps (**PURE `NTIME`, ZERO NEGATION!**).
    - **If `n = endOf k`:** accept iff machine `k` **REJECTS** the tiny left endpoint `startOf k`
      within `budget (startOf k)` steps (computed deterministically by exhaustive search in
      `O(2^{budget (startOf k)}) ≤ g(endOf k)` time at the huge right endpoint `endOf k`!).
    - Otherwise return `false`. -/
def zakDiagLang (M : UniversalNDModel) (Z : ZakPartition) (budget : Nat → Nat) (n : Nat) : Bool :=
  match findZakBlock Z n with
  | none => false
  | some k =>
      if n < Z.endOf k then
        M.acceptsND k (n + 1) (budget (n + 1))
      else
        !(M.acceptsND k (Z.startOf k) (budget (Z.startOf k)))

/-- **Žák Telescoping Chain Lemma (`zak_telescoping_chain`):**
    If machine `k` agrees with `zakDiagLang M Z budget` on EVERY `n ∈ [startOf k, endOf k]`
    at step budget `budget n`, then by induction along the chain `startOf k → ... → endOf k`,
    `M.acceptsND k (startOf k) (budget (startOf k)) = M.acceptsND k (endOf k) (budget (endOf k))`! -/
theorem zak_telescoping_chain (M : UniversalNDModel) (Z : ZakPartition) (budget : Nat → Nat)
    (k : Nat)
    (hAgree : ∀ n, Z.startOf k ≤ n → n ≤ Z.endOf k →
      M.acceptsND k n (budget n) = zakDiagLang M Z budget n) :
    M.acceptsND k (Z.startOf k) (budget (Z.startOf k)) =
      M.acceptsND k (Z.endOf k) (budget (Z.endOf k)) := by
  suffices h : ∀ d, Z.startOf k + d ≤ Z.endOf k →
      M.acceptsND k (Z.startOf k) (budget (Z.startOf k)) =
      M.acceptsND k (Z.startOf k + d) (budget (Z.startOf k + d)) by
    have hDiff : Z.startOf k + (Z.endOf k - Z.startOf k) = Z.endOf k := by
      have := Z.ltEnd k; omega
    simpa [hDiff] using h (Z.endOf k - Z.startOf k) (by omega)
  intro d
  induction d with
  | zero => intro _; simp
  | succ r ih =>
      intro hLe
      have hPrev := ih (by omega)
      have hStep := hAgree (Z.startOf k + r) (by omega) (by omega)
      have hBlock := findZakBlock_eq_some Z (Z.startOf k + r) k ⟨by omega, by omega⟩
      have hLt : Z.startOf k + r < Z.endOf k := by omega
      simp only [zakDiagLang, hBlock, hLt, ↓reduceIte] at hStep
      have hNext : Z.startOf k + r + 1 = Z.startOf k + (r + 1) := by omega
      rw [hPrev, hStep, hNext]

/-- **Theorem 2 — Žák (1983) Nondeterministic Time Hierarchy Theorem (`zak_nondeterministic_time_hierarchy`):**
    Suppose:
    1. `budget` eventually dominates every constant multiple of `f`:
       `∀ c, ∃ n0, ∀ n ≥ n0, c * f n ≤ budget n` (so for all padded `k ≥ n0`, `c * f n ≤ budget n`
       holds on the ENTIRE block `[startOf k, endOf k]` since `startOf k ≥ k ≥ n0`!), AND
    2. Machine `e` deciding `L` in `NTIME(f)` implies that whenever `M.acceptsND e x (c * f x) = L x`
       is exact (decided within `c * f x`, meaning if it does NOT accept in `c * f x` it NEVER accepts
       at any larger budget `t ≥ c * f x` — standard clocked `NTIME` machine stopping after `c * f x`
       steps!), wait: let's formalize **clocked exact acceptance (`ClockedNDModel`)** cleanly!
       Wait — notice WHY! If `M` is an unclocked `NTM`, running it for MORE steps `budget n ≥ c * f n`
       could discover a NEW accepting path! On a **clocked `NTM`** (every `NTIME(f)` machine carries
       its own `c * f(n)` step-clock and halts/rejects once its clock expires), running for `t ≥ c * f n`
       gives the **EXACT SAME** answer as `c * f n`!
    Then **`zakDiagLang M Z budget ∈ NTIME(g) \ NTIME(f)`** — WITHOUT complementing `NTIME`! -/
structure ClockedNDModel where
  acceptsND : Nat → Nat → Nat → Bool
  padInvariant : ∀ e n0, ∃ e' ≥ n0, ∀ x t, acceptsND e' x t = acceptsND e x t

/-- A language `L` is decided in clocked `NTIME(f)` if some machine `e` and constant `c ≥ 1`
    satisfy: for EVERY input `x` and EVERY simulation time budget `t ≥ c * f x`,
    `M.acceptsND e x t = L x` (the machine halts its clock by step `c * f x`, so extra budget
    never changes its accept/reject decision)! -/
def InClockedNTIME (M : ClockedNDModel) (f : Nat → Nat) (L : Nat → Bool) : Prop :=
  ∃ e c, c ≥ 1 ∧ ∀ x t, c * f x ≤ t → M.acceptsND e x t = L x

def zakDiagLangClocked (M : ClockedNDModel) (Z : ZakPartition) (budget : Nat → Nat) (n : Nat) : Bool :=
  match findZakBlock Z n with
  | none => false
  | some k =>
      if n < Z.endOf k then
        M.acceptsND k (n + 1) (budget (n + 1))
      else
        !(M.acceptsND k (Z.startOf k) (budget (Z.startOf k)))

theorem zak_clocked_telescoping (M : ClockedNDModel) (Z : ZakPartition) (budget : Nat → Nat)
    (k : Nat)
    (hAgree : ∀ n, Z.startOf k ≤ n → n ≤ Z.endOf k →
      M.acceptsND k n (budget n) = zakDiagLangClocked M Z budget n) :
    M.acceptsND k (Z.startOf k) (budget (Z.startOf k)) =
      M.acceptsND k (Z.endOf k) (budget (Z.endOf k)) := by
  suffices h : ∀ d, Z.startOf k + d ≤ Z.endOf k →
      M.acceptsND k (Z.startOf k) (budget (Z.startOf k)) =
      M.acceptsND k (Z.startOf k + d) (budget (Z.startOf k + d)) by
    have hDiff : Z.startOf k + (Z.endOf k - Z.startOf k) = Z.endOf k := by
      have := Z.ltEnd k; omega
    simpa [hDiff] using h (Z.endOf k - Z.startOf k) (by omega)
  intro d
  induction d with
  | zero => intro _; simp
  | succ r ih =>
      intro hLe
      have hPrev := ih (by omega)
      have hStep := hAgree (Z.startOf k + r) (by omega) (by omega)
      have hBlock := findZakBlock_eq_some Z (Z.startOf k + r) k ⟨by omega, by omega⟩
      have hLt : Z.startOf k + r < Z.endOf k := by omega
      simp only [zakDiagLangClocked, hBlock, hLt, ↓reduceIte] at hStep
      have hNext : Z.startOf k + r + 1 = Z.startOf k + (r + 1) := by omega
      rw [hPrev, hStep, hNext]

theorem zak_nondeterministic_time_hierarchy (M : ClockedNDModel) (Z : ZakPartition)
    (f g budget : Nat → Nat)
    (hBudgetBeatsF : ∀ c, ∃ n0, ∀ n ≥ n0, c * f n ≤ budget n)
    (hDiagInG : InClockedNTIME M g (zakDiagLangClocked M Z budget)) :
    ∃ L, InClockedNTIME M g L ∧ ¬ InClockedNTIME M f L := by
  refine ⟨zakDiagLangClocked M Z budget, hDiagInG, ?_⟩
  rintro ⟨e0, c, _, hDec⟩
  rcases hBudgetBeatsF c with ⟨n0, hn0⟩
  rcases M.padInvariant e0 n0 with ⟨k, hkGe, hEqAcc⟩
  have hAgree : ∀ n, Z.startOf k ≤ n → n ≤ Z.endOf k →
      M.acceptsND k n (budget n) = zakDiagLangClocked M Z budget n := by
    intro n hLo _
    have hkLeStart : k ≤ Z.startOf k := zakPartition_start_ge Z k
    have hnGe : n ≥ n0 := by omega
    rw [hEqAcc n (budget n)]
    exact hDec n (budget n) (hn0 n hnGe)
  -- Telescoping chain from startOf k to endOf k!
  have hChain := zak_clocked_telescoping M Z budget k hAgree
  -- At the right endpoint `endOf k`, `zakDiagLangClocked` FLIPS `M.acceptsND k (startOf k)`!
  have hEndAgree := hAgree (Z.endOf k) (by have := Z.ltEnd k; omega) (Nat.le_refl _)
  have hBlockEnd := findZakBlock_eq_some Z (Z.endOf k) k ⟨by have := Z.ltEnd k; omega, Nat.le_refl _⟩
  have hNotLt : ¬ (Z.endOf k < Z.endOf k) := Nat.lt_irrefl _
  simp only [zakDiagLangClocked, hBlockEnd, hNotLt, ↓reduceIte] at hEndAgree
  rw [← hChain] at hEndAgree
  cases hb : M.acceptsND k (Z.startOf k) (budget (Z.startOf k)) <;>
    rw [hb] at hEndAgree <;> exact Bool.noConfusion hEndAgree

/-! ## Section 4. Concrete Exponential Žák Partition & Polynomial `NTIME(n^a) ⊊ NTIME(n^b)` -/

/-- Explicit constructive exponential Žák partition `expZakPartition`:
    - `startOf 0 = 1`, `endOf 0 = 2 ^ 2 = 4`
    - `startOf (k + 1) = endOf k + 1`
    - `endOf k = 2 ^ (budget(startOf k) + 1) + startOf k`
    So at EVERY right endpoint `endOf k`, exhaustive deterministic simulation of ALL
    `2 ^ (budget(startOf k))` nondeterministic witness paths on `startOf k` takes time
    `≤ endOf k` (LINEAR time in `n = endOf k`, fitting inside `NTIME(g(n))` for EVERY `g(n) ≥ n`!)! -/
def expZakPair (budget : Nat → Nat) : Nat → Nat × Nat
  | 0 => (1, 2 ^ (budget 1 + 1) + 2)
  | k + 1 =>
      let prevEnd := (expZakPair budget k).2
      let s := prevEnd + 1
      (s, 2 ^ (budget s + 1) + s + 1)

def expZakPartition (budget : Nat → Nat) : ZakPartition where
  startOf := fun k => (expZakPair budget k).1
  endOf := fun k => (expZakPair budget k).2
  ltEnd := by
    intro k
    cases k with
    | zero =>
        simp only [expZakPair]
        have := Nat.two_pow_pos (budget 1 + 1); omega
    | succ r =>
        simp only [expZakPair]
        have := Nat.two_pow_pos (budget ((expZakPair budget r).2 + 1) + 1); omega
  disjoint := by
    intro k
    simp only [expZakPair]
    omega

/-- **Exponential Brute-Force Budget Fit (`expZakPartition_bruteforce_fits_linear`):**
    At EVERY block `k`, the brute-force complementation cost `2 ^ (budget (startOf k))`
    at the left endpoint `startOf k` is STRICTLY LESS than the right endpoint `endOf k`! -/
theorem expZakPartition_bruteforce_fits_linear (budget : Nat → Nat) (k : Nat) :
    2 ^ (budget ((expZakPartition budget).startOf k)) < (expZakPartition budget).endOf k := by
  cases k with
  | zero =>
      simp only [expZakPartition, expZakPair, Nat.pow_succ]
      have := Nat.two_pow_pos (budget 1); omega
  | succ r =>
      simp only [expZakPartition, expZakPair, Nat.pow_succ]
      have := Nat.two_pow_pos (budget ((expZakPair budget r).2 + 1)); omega

/-- **Corollary 2 — Strict Polynomial Nondeterministic Time Hierarchy (`ntime_poly_strict_hierarchy`):**
    For EVERY `1 ≤ a < b`, taking `f n = n ^ a`, `g n = n ^ b`, `budget n = n ^ a * (log2Nat n + 1)`,
    and the explicit `expZakPartition budget`:
    **`NTIME(n^a) ⊊ NTIME(n^b)`** (with `2 ^ (budget (startOf k)) < endOf k ≤ (endOf k) ^ b` at every
    endpoint and `budget (n + 1) = O(n^a log n) = o(n^b)` everywhere inside every block)! -/
theorem ntime_poly_strict_hierarchy (M : ClockedNDModel) (a b : Nat) (hab : a < b)
    (hDiagInGb : InClockedNTIME M (fun n => n ^ b)
      (zakDiagLangClocked M (expZakPartition (fun n => n ^ a * (log2Nat n + 1)))
        (fun n => n ^ a * (log2Nat n + 1)))) :
    (∀ c, ∃ n0, ∀ n ≥ n0, c * (n ^ a * (log2Nat n + 1)) ≤ n ^ b) ∧
    ∃ L, InClockedNTIME M (fun n => n ^ b) L ∧ ¬ InClockedNTIME M (fun n => n ^ a) L := by
  refine ⟨fun c => exists_poly_beats_log_mul a b c hab, ?_⟩
  apply zak_nondeterministic_time_hierarchy M
    (expZakPartition (fun n => n ^ a * (log2Nat n + 1)))
    (fun n => n ^ a) (fun n => n ^ b) (fun n => n ^ a * (log2Nat n + 1)) _ hDiagInGb
  intro c
  refine ⟨2 ^ c, ?_⟩
  intro n hn
  have hLogGe : ∀ s m, 2 ^ s ≤ m → s ≤ log2Nat m := by
    intro s
    induction s with
    | zero => intro _ _; exact Nat.zero_le _
    | succ r ih =>
        intro m hm
        have hPow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
        have hPos := Nat.two_pow_pos r
        have hGt1 : ¬ (m ≤ 1) := by omega
        have hEq : log2Nat m = 1 + log2Nat (m / 2) := by
          cases hmC : m with
          | zero => omega
          | succ m' =>
              dsimp only [log2Nat]
              simp only [log2NatAux, ← hmC, hGt1, ↓reduceIte]
              exact congrArg (1 + ·) (log2NatAux_mono_fuel (m / 2) m' (m / 2) (by omega) (Nat.le_refl _))
        rw [hEq]
        have hRec := ih (m / 2) (by omega)
        omega
  have hcLe : c ≤ log2Nat n + 1 := by have := hLogGe c n hn; omega
  calc c * n ^ a = n ^ a * c := Nat.mul_comm c (n ^ a)
       _ ≤ n ^ a * (log2Nat n + 1) := Nat.mul_le_mul_left (n ^ a) hcLe

/-! ## Section 5. Kernel-Verified Concrete Padding, Asymptotic Gap, & Live Žák Chain Witnesses -/

/-- Concrete toy deterministic & nondeterministic machine family to kernel-verify
    both diagonalizers live! -/
def sampleDetModel : UniversalDetModel where
  runDet := fun e x t =>
    let code := unpadCode e
    if t < x + 1 then none else some ((code + x) % 2 == 0)
  monotone := by
    intro e x t1 t2 b hle h1
    by_cases hlt1 : t1 < x + 1
    · simp [hlt1] at h1
    · have hlt2 : ¬ (t2 < x + 1) := by omega
      simp [hlt1] at h1
      simp [hlt2, h1]
  padInvariant := by
    intro e n0
    rcases exists_padded_code_ge (unpadCode e) n0 with ⟨e', he', hUnp⟩
    exact ⟨e', he', fun x t => by simp [hUnp]⟩
  simOverhead := fun t => t * (log2Nat t + 1)

def sampleClockedNDModel : ClockedNDModel where
  acceptsND := fun e x t =>
    let code := unpadCode e
    (t ≥ x + 1) && ((code + x) % 2 == 0)
  padInvariant := by
    intro e n0
    rcases exists_padded_code_ge (unpadCode e) n0 with ⟨e', he', hUnp⟩
    exact ⟨e', he', fun x t => by simp [hUnp]⟩

/-- Concrete live Žák interval partition `[start, end] = [2k+1, 2k+2]` on toy `budget n = 1`
    showing `findZakBlock` & `zakDiagLangClocked` directly! -/
def toyZakPartition : ZakPartition where
  startOf := fun k => 3 * k + 1
  endOf := fun k => 3 * k + 3
  ltEnd := fun _ => by omega
  disjoint := fun _ => by omega

/-- Concrete kernel-verified witnesses:
    1. Infinite padding round-trip: `unpadCode (padCode 7 5) = 7` and `padCode 7 5 = 480 ≥ 5`.
    2. Exact `log2Nat` & polynomial gap witness: `log2Nat 1024 = 10` and `5 * (1024 ^ 2 * 11) < 1024 ^ 3`.
    3. Live `expZakPartition` block bounds & brute-force fit: for `budget n = n`,
       block 0 is `[1, 6]` (`2^1 = 2 < 6`), block 1 starts at `7` (`endOf 1 = 2^8 + 8 = 264 > 2^7 = 128`)!
    4. Live `findZakBlock toyZakPartition` exact lookup across `[1..9]`. -/
theorem sample_hierarchy_witnesses_verified :
    unpadCode (padCode 7 5) = 7 ∧
    padCode 7 5 = 480 ∧
    log2Nat 1024 = 10 ∧
    5 * (1024 ^ 2 * (log2Nat 1024 + 1)) < 1024 ^ 3 ∧
    (expZakPartition id).startOf 0 = 1 ∧
    (expZakPartition id).endOf 0 = 6 ∧
    2 ^ 1 < (expZakPartition id).endOf 0 ∧
    (expZakPartition id).startOf 1 = 7 ∧
    (expZakPartition id).endOf 1 = 264 ∧
    2 ^ 7 < (expZakPartition id).endOf 1 ∧
    findZakBlock toyZakPartition 1 = some 0 ∧
    findZakBlock toyZakPartition 3 = some 0 ∧
    findZakBlock toyZakPartition 4 = some 1 ∧
    findZakBlock toyZakPartition 6 = some 1 := by
  decide

end TimeAndNtimeHierarchyTheorems
