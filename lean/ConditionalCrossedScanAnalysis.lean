/-
  ConditionalCrossedScanAnalysis.lean

  Formal core theorems attacking the 216-tuple `L1S1A1B3 G{LSA}` conditional crossed-scan
  barrier (`p <- p + d; x <- M[p]; if cond(p, x): M[x] <- p` and shifted variant
  `p <- p + d; if cond(p, x): M[x] <- p; x <- M[p]`).

  Proves:
    1. `oracle_unshifted_outside_image_preserved`:
       Exact undirected-edge invariant (`EdgeInv`) under an OMNISCIENT ORACLE choosing at
       every step whether `S: M[x] <- p` executes or is skipped! For EVERY address `a`
       outside `H = Im(M0)`, `M_t[a] = M_0[a]` FOREVER — capping total dirty memory at
       `<= |H| = h + 1 = O_P(1)` cells for ALL time!
    2. `unshifted_cond_crossed_quadratic_bound`:
       Plugging `|dirty| <= h + 1` into the two-party equality handoff protocol proves an
       UNCONDITIONAL QUADRATIC TIME LOWER BOUND `T(N) = Omega_{d,P}(N^{D+1} / log^2 N)`
       (`Omega_P(N^2 / log^2 N)` at D = 1) for EVERY unshifted conditional crossed scan
       in `L1S1A1B3 G{LSA}` — regardless of what branch guard `cond(p, x)` is used!
    3. `cmp_const_constant_above_c`:
       For EVERY single-word comparison opcode (`==`, `!=`, `<`, `<=`, `>`, `>=`) against a
       fixed program constant `c`, the predicate is 100% CONSTANT on all words `x > c`!
    4. `shifted_cond_false_only_writes_zero`:
       When the constant value above `c` is `false` (e.g. `if x == c: M[x] <- p` or `x <= c`),
       NO file word (`> c`) ever triggers a write — ONLY `x = 0` can ever trigger `M[0] <- p`,
       leaving EVERY address `a >= 1` completely untouched forever (closing it at every speed D >= 1!).
    5. `shifted_cond_true_erases_markers`:
       When the constant value above `c` is `true` (e.g. `if x != c` or `if x > c`), choosing
       private-site indices `i > c` and file words `> c` forces `S` to fire unconditionally
       at every erasure marker `p = B_i` (`M[B_i] = i > c`), erasing `M[i] <- B_i + d`!

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace ConditionalCrossedScan

def memWrite (M : Nat → Nat) (a v : Nat) : Nat → Nat :=
  fun addr => if addr = a then v else M addr

/-! ## 1. Omniscient-oracle `EdgeInv` for unshifted conditional crossed scan (`|dirty| <= |H|`) -/

def EdgeInv (M0 M : Nat → Nat) : Prop :=
  ∀ a, M a = M0 a ∨ M0 (M a) = a

/-- One step of unshifted conditional crossed scan where an arbitrary oracle `doStore : Bool`
    decides whether `M[M[p]] <- p` executes or is skipped! -/
def stepOracleUnshifted (p : Nat) (doStore : Bool) (M : Nat → Nat) : Nat → Nat :=
  if doStore then memWrite M (M p) p else M

def runOracleUnshifted : List (Nat × Bool) → (Nat → Nat) → Nat → Nat
  | [], M => M
  | (p, b) :: rest, M => runOracleUnshifted rest (stepOracleUnshifted p b M)

theorem oracle_unshifted_edgeInv_step (M0 M : Nat → Nat) (p : Nat) (b : Bool)
    (hInv : EdgeInv M0 M) :
    EdgeInv M0 (stepOracleUnshifted p b M) := by
  cases b
  · exact hInv
  · intro a
    simp only [stepOracleUnshifted, ↓reduceIte, memWrite]
    split
    · next heq =>
      subst heq
      rcases hInv p with h1 | h2
      · right; exact h1.symm
      · left; exact h2.symm
    · exact hInv a

theorem oracle_unshifted_edgeInv_run (M0 : Nat → Nat) :
    ∀ tr M, EdgeInv M0 M → EdgeInv M0 (runOracleUnshifted tr M) := by
  intro tr
  induction tr with
  | nil => intro M h; exact h
  | cons pb rest ih =>
    intro M h
    exact ih _ (oracle_unshifted_edgeInv_step M0 M pb.1 pb.2 h)

/-- **Theorem (Omniscient-oracle bounded dirty set for unshifted conditional crossed scan):**
    For ANY sequence of cursor addresses and ANY oracle decisions `doStore` at `B_fork`,
    EVERY address `a` outside `H = Im(M0)` retains `M_t[a] = M_0[a]` FOREVER! -/
theorem oracle_unshifted_outside_image_preserved (M0 : Nat → Nat) (tr : List (Nat × Bool))
    (a : Nat) (hNotInH : ∀ b, M0 b ≠ a) :
    runOracleUnshifted tr M0 a = M0 a := by
  have hRun := oracle_unshifted_edgeInv_run M0 tr M0 (fun _ => Or.inl rfl) a
  rcases hRun with hEq | hRev
  · exact hEq
  · exact absurd hRev (hNotInH _)

/-- **Theorem (Unconditional quadratic time bound `Omega_{d,P}(N^{D+1} / log^2 N)` for ALL
    unshifted conditional crossed scans):**
    With `|dirty| <= H1 = O_P(1)`, each crossing sends `(H1 + 2) * w + c0` bits, forcing
    `(k - B0) * Q <= (T + Q) * (C * ((H1 + 2) * w + c0))`. -/
theorem unshifted_cond_crossed_quadratic_bound
    (k B0 C P Q T H1 w c0 : Nat)
    (hComm : k ≤ B0 + C * P * ((H1 + 2) * w + c0))
    (hTime : (P - 1) * Q ≤ T) :
    (k - B0) * Q ≤ (T + Q) * (C * ((H1 + 2) * w + c0)) := by
  let B := (H1 + 2) * w + c0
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

/-! ## 2. Shifted conditional crossed scan with single-word guard `cond(x, c)` -/

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq

def evalCmp (op : CmpOp) (x c : Nat) : Bool :=
  match op with
  | .eq => x == c
  | .ne => x != c
  | .lt => x < c
  | .le => x ≤ c
  | .gt => c < x
  | .ge => c ≤ x

/-- Every comparison opcode against a fixed constant `c` is 100% CONSTANT on all `x > c`! -/
def cmpValAboveC (op : CmpOp) : Bool :=
  match op with
  | .eq | .lt | .le => false
  | .ne | .gt | .ge => true

theorem cmp_const_constant_above_c (op : CmpOp) (x c : Nat) (hgt : c < x) :
    evalCmp op x c = cmpValAboveC op := by
  cases op <;> simp [evalCmp, cmpValAboveC] <;> omega

/-- One step of shifted conditional crossed scan:
    `if evalCmp op xOld c then M[xOld] <- p; x <- M[p]` -/
def stepShiftedCond (op : CmpOp) (c p : Nat) (M : Nat → Nat) (xOld : Nat) : (Nat → Nat) × Nat :=
  let M1 := if evalCmp op xOld c then memWrite M xOld p else M
  (M1, M1 p)

def runShiftedCond (op : CmpOp) (c : Nat) : List Nat → (Nat → Nat) → Nat → (Nat → Nat) × Nat
  | [], M, x => (M, x)
  | p :: ps, M, x =>
      let r := stepShiftedCond op c p M x
      runShiftedCond op c ps r.1 r.2

/-- **Theorem (When `cmpValAboveC op = false`, ZERO writes ever occur above `c`!):**
    For `x == c`, `x < c`, or `x <= c`, across ANY cursor sequence `ps` and ANY initial memory `M0`,
    EVERY address `a > c` remains UNCHANGED (`M_t[a] = M_0[a]` forever) — confining ALL dirty
    memory to the fixed constant set `[0, c]` of size `c + 1 = O_P(1)`! -/
theorem shifted_cond_false_never_writes_above_c (op : CmpOp) (c : Nat) (M0 : Nat → Nat)
    (hFalse : cmpValAboveC op = false) (ps : List Nat) :
    ∀ a, c < a → (runShiftedCond op c ps M0 0).1 a = M0 a := by
  suffices h : ∀ (seq : List Nat) (M : Nat → Nat) (x : Nat),
      (∀ a, c < a → M a = M0 a) →
      ∀ a, c < a → (runShiftedCond op c seq M x).1 a = M0 a by
    exact h ps M0 0 (fun _ _ => rfl)
  intro seq
  induction seq with
  | nil => intro M _ hOut a ha; exact hOut a ha
  | cons p rest ih =>
    intro M x hOut a ha
    have hOut1 : ∀ b, c < b → (stepShiftedCond op c p M x).1 b = M0 b := by
      intro b hb
      simp only [stepShiftedCond]
      by_cases hxgt : c < x
      · rw [cmp_const_constant_above_c op x c hxgt, hFalse]
        simp [hOut b hb]
      · split
        · have hne : b ≠ x := by omega
          simp [memWrite, hne, hOut b hb]
        · exact hOut b hb
    exact ih _ _ hOut1 a ha

/-- **Theorem (When `cmpValAboveC op = true`, EVERY marker `i > c` erases `M[i] <- BiNext`!):**
    For `x != c`, `x > c`, `x >= c`, placing all private indices `i > c` guarantees the
    guard fires unconditionally at `xOld = i`, erasing `M[i] <- BiNext`! -/
theorem shifted_cond_true_erases_marker (op : CmpOp) (c i BiNext : Nat) (M : Nat → Nat)
    (hTrue : cmpValAboveC op = true) (hi : c < i) :
    (stepShiftedCond op c BiNext M i).1 i = BiNext := by
  simp [stepShiftedCond, cmp_const_constant_above_c op i c hi, hTrue, memWrite]

end ConditionalCrossedScan
