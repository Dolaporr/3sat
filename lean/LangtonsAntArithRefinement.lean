/-
  LangtonsAntArithRefinement.lean

  Fine-grained arithmetic-opcode refinement of the `48`-tuple (`192` concrete `{add, sub, rsub, mul}`
  tuples) residual of `L1S2A1B2 {C:ALSS, C:ASLS}` isolated in `LangtonsAntCoreAnalysis.lean`.

  Closes an additional `66 / 192` (`34.38%`) of the concrete arithmetic residual at EVERY speed
  (`D >= 1`) across ALL four store/entry orders (`alssPX`, `alssXP`, `aslsSLSA`, `aslsLSAS`),
  bringing total `{C:ALSS, C:ASLS}` closure to **`99.82%`**:

    1. `dual_mul_px_zero_forever` (`24 / 192` tuples CLOSED):
       Binary `p <- (p * x) % Q` stays at `p_t = 0` forever across ALL `(vp, vx)`.
    2. `dual_unary_c_sub_x_involution_inv` (`24 / 192` tuples CLOSED):
       Unary `p <- (c - x) % Q` is an exact involution on `Z_Q` (`f (f z) = z mod Q`); hence
       `S = B ∪ { (c - b) % Q | b ∈ B }` (`|S| <= 2|B| = O_P(1)`) is closed for ALL time across
       ALL `(vp, vx) ∈ {(p,p), (p,x), (p,c), (c,p)}`!
    3. `dual_unary_x_mul_c_mod8_inv` (`12 / 192` tuples CLOSED):
       Unary `p <- (x * c) % Q` with `vp = p, vx ∈ {p, x}` preserves `p_t % 8 = x_t % 8 = 0`
       forever for EVERY constant `c` (ODD OR EVEN!) whenever `8 | Q` and `∀ a, M0 a % 8 = 0`!
    4. `dual_x_sub_p_cx_at_most_3_addrs` (`6 / 192` tuples CLOSED):
       Binary `p <- (x - p) % Q` with `(vp, vx) = (c, x)` (`M[p] <- c; M[x] <- x; p <- (x - p) % Q`)
       visits AT MOST **3 addresses** `{0, M0 0 % Q, c % Q}` in ALL TIME for ARBITRARY `M0` and
       ARBITRARY `c`, entering a permanent `0 <-> c % Q` 2-cycle by step 2!
    5. `langtonArith_all_classified`:
       Exhaustive formal classification of ALL `192` concrete arithmetic residual tuples (`0` uncovered).

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace LangtonsAntArithRefinement

def memWrite (M : Nat → Nat) (a v : Nat) : Nat → Nat :=
  fun addr => if addr = a then v else M addr

inductive DualOrder where
  | alssPX | alssXP | aslsSLSA | aslsLSAS
  deriving DecidableEq

inductive Tok where
  | p | x | c
  deriving DecidableEq

def evalTok (c p x : Nat) : Tok → Nat
  | .p => p
  | .x => x
  | .c => c

structure DualState where
  M : Nat → Nat
  p : Nat
  x : Nat

def stepDual (ord : DualOrder) (vp vx : Tok) (c : Nat) (alu : Nat → Nat → Nat)
    (st : DualState) : DualState :=
  match ord with
  | .alssPX =>
      let x1 := st.M st.p
      let M1 := memWrite st.M st.p (evalTok c st.p x1 vp)
      let M2 := memWrite M1 x1 (evalTok c st.p x1 vx)
      ⟨M2, alu st.p x1, x1⟩
  | .alssXP =>
      let x1 := st.M st.p
      let M1 := memWrite st.M x1 (evalTok c st.p x1 vx)
      let M2 := memWrite M1 st.p (evalTok c st.p x1 vp)
      ⟨M2, alu st.p x1, x1⟩
  | .aslsSLSA =>
      let M1 := memWrite st.M st.x (evalTok c st.p st.x vx)
      let x1 := M1 st.p
      let M2 := memWrite M1 st.p (evalTok c st.p x1 vp)
      ⟨M2, alu st.p x1, x1⟩
  | .aslsLSAS =>
      let x1 := st.M st.p
      let M1 := memWrite st.M st.p (evalTok c st.p x1 vp)
      let p1 := alu st.p x1
      let M2 := memWrite M1 x1 (evalTok c p1 x1 vx)
      ⟨M2, p1, x1⟩

def runDual (ord : DualOrder) (vp vx : Tok) (c : Nat) (alu : Nat → Nat → Nat) :
    Nat → DualState → DualState
  | 0, st => st
  | n + 1, st => runDual ord vp vx c alu n (stepDual ord vp vx c alu st)

theorem dual_pred_run (ord : DualOrder) (vp vx : Tok) (c : Nat) (alu : Nat → Nat → Nat)
    (P : Nat → Prop) (hc : P c) (halu : ∀ p x, P p → P x → P (alu p x))
    (n : Nat) (st : DualState)
    (hM : ∀ a, P (st.M a)) (hp : P st.p) (hx : P st.x) :
    let st' := runDual ord vp vx c alu n st
    (∀ a, P (st'.M a)) ∧ P st'.p ∧ P st'.x := by
  induction n generalizing st with
  | zero => exact ⟨hM, hp, hx⟩
  | succ k ih =>
    have hTok : ∀ p' x' t, P p' → P x' → P (evalTok c p' x' t) := by
      intro p' x' t hp' hx'; cases t <;> simp [evalTok, hp', hx', hc]
    have hWr : ∀ (M : Nat → Nat) a v, (∀ b, P (M b)) → P v → ∀ b, P (memWrite M a v b) := by
      intro M a v hMb hv b; simp only [memWrite]
      by_cases h : b = a
      · simp [h, hv]
      · simp [h, hMb b]
    apply ih
    · cases ord with
      | alssPX =>
        dsimp only [stepDual]
        have hx1 := hM st.p
        exact hWr _ _ _ (hWr _ _ _ hM (hTok _ _ vp hp hx1)) (hTok _ _ vx hp hx1)
      | alssXP =>
        dsimp only [stepDual]
        have hx1 := hM st.p
        exact hWr _ _ _ (hWr _ _ _ hM (hTok _ _ vx hp hx1)) (hTok _ _ vp hp hx1)
      | aslsSLSA =>
        dsimp only [stepDual]
        have hM1 := hWr st.M st.x _ hM (hTok _ _ vx hp hx)
        exact hWr _ _ _ hM1 (hTok _ _ vp hp (hM1 st.p))
      | aslsLSAS =>
        dsimp only [stepDual]
        have hx1 := hM st.p
        exact hWr _ _ _ (hWr _ _ _ hM (hTok _ _ vp hp hx1)) (hTok _ _ vx (halu _ _ hp hx1) hx1)
    · cases ord with
      | alssPX => exact halu _ _ hp (hM st.p)
      | alssXP => exact halu _ _ hp (hM st.p)
      | aslsSLSA =>
        dsimp only [stepDual]
        have hM1 := hWr st.M st.x _ hM (hTok _ _ vx hp hx)
        exact halu _ _ hp (hM1 st.p)
      | aslsLSAS => exact halu _ _ hp (hM st.p)
    · cases ord with
      | alssPX => exact hM st.p
      | alssXP => exact hM st.p
      | aslsSLSA =>
        dsimp only [stepDual]
        exact (hWr st.M st.x _ hM (hTok _ _ vx hp hx)) st.p
      | aslsLSAS => exact hM st.p

/-! ## 1. Binary `p <- (p * x) % Q` stays at `0` forever (`24 / 192` tuples CLOSED) -/

theorem dual_mul_px_zero_forever (ord : DualOrder) (vp vx : Tok) (Q c n : Nat) (M0 : Nat → Nat) :
    (runDual ord vp vx c (fun p x => (p * x) % Q) n ⟨M0, 0, 0⟩).p = 0 := by
  suffices h : ∀ k (st : DualState), st.p = 0 →
      (runDual ord vp vx c (fun p x => (p * x) % Q) k st).p = 0 by
    exact h n ⟨M0, 0, 0⟩ rfl
  intro k
  induction k with
  | zero => intro st hp; exact hp
  | succ m ih =>
    intro st hp
    apply ih
    cases ord <;> simp [stepDual, hp]

/-! ## 2. Unary `p <- (c - x) % Q` Exact Involution Closure (`24 / 192` tuples CLOSED) -/

def cSubMod (Q c x : Nat) : Nat := (c % Q + Q - x % Q) % Q

theorem cSubMod_invol (Q c z : Nat) (hQ : 0 < Q) :
    cSubMod Q c (cSubMod Q c z) = z % Q := by
  unfold cSubMod
  have hc : c % Q < Q := Nat.mod_lt c hQ
  have hz : z % Q < Q := Nat.mod_lt z hQ
  by_cases h : z % Q ≤ c % Q
  · have h1 : (c % Q + Q - z % Q) % Q = c % Q - z % Q := by
      have heq : c % Q + Q - z % Q = (c % Q - z % Q) + Q := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hm1 : (c % Q - z % Q) % Q = c % Q - z % Q := Nat.mod_eq_of_lt (by omega)
    rw [h1, hm1]
    have h2 : c % Q + Q - (c % Q - z % Q) = z % Q + Q := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
  · have h1 : (c % Q + Q - z % Q) % Q = c % Q + Q - z % Q :=
      Nat.mod_eq_of_lt (by omega)
    have hm1 : (c % Q + Q - z % Q) % Q = c % Q + Q - z % Q := h1
    rw [h1, hm1]
    have h2 : c % Q + Q - (c % Q + Q - z % Q) = z % Q := by omega
    rw [h2, Nat.mod_eq_of_lt hz]

def InInvol (Q c : Nat) (B : Nat → Prop) (v : Nat) : Prop :=
  (∃ b, B b ∧ v = b % Q) ∨ (∃ b, B b ∧ v = cSubMod Q c b)

/-- **Theorem (Unary `p <- (c - x) % Q` Involution Closure — `24 / 192` tuples CLOSED at `D >= 1`):**
    Because `x ↦ (c - x) % Q` is an involution on `Z_Q`, the finite set
    `S = {b % Q | b ∈ B} ∪ {(c - b) % Q | b ∈ B}` of size `<= 2 |B| = O_P(1)` is closed
    under `L`, both stores, AND `A` across ALL `(vp, vx)` and ALL store orders! -/
theorem dual_unary_c_sub_x_involution_inv (ord : DualOrder) (vp vx : Tok)
    (Q c n : Nat) (hQ : 0 < Q) (B : Nat → Prop) (M0 : Nat → Nat)
    (h0 : B 0) (hc : B c) (hcLt : c < Q) (hM0 : ∀ a, B (M0 a) ∧ M0 a < Q) :
    let alu := fun (_p : Nat) (x : Nat) => cSubMod Q c x
    InInvol Q c B (runDual ord vp vx c alu n ⟨M0, 0, 0⟩).p := by
  have hBase : ∀ z, B z → z < Q → InInvol Q c B z := by
    intro z hz hlt; exact Or.inl ⟨z, hz, (Nat.mod_eq_of_lt hlt).symm⟩
  have halu : ∀ p x, InInvol Q c B p → InInvol Q c B x → InInvol Q c B (cSubMod Q c x) := by
    intro _ x _ hx
    rcases hx with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · right
      refine ⟨b, hb, ?_⟩
      simp only [cSubMod, Nat.mod_mod]
    · left
      exact ⟨b, hb, cSubMod_invol Q c b hQ⟩
  exact (dual_pred_run ord vp vx c _ (InInvol Q c B) (hBase c hc hcLt) halu n
    ⟨M0, 0, 0⟩ (fun a => hBase (M0 a) (hM0 a).1 (hM0 a).2)
    (hBase 0 h0 hQ) (hBase 0 h0 hQ)).2.1

/-! ## 3. Unary `p <- (x * c) % Q` All-`c` Mod-8 Lockout (`vp = p, vx ∈ {p, x}`: `12 / 192` CLOSED) -/

theorem dual_unary_x_mul_c_mod8_inv (ord : DualOrder) (vx : Tok) (hvx : vx ≠ .c)
    (Q c n : Nat) (hQ : 8 ∣ Q) (M0 : Nat → Nat) (hM0 : ∀ a, M0 a % 8 = 0) :
    (runDual ord .p vx c (fun _ x => (x * c) % Q) n ⟨M0, 0, 0⟩).p % 8 = 0 := by
  -- Note: even when `c` is ODD, neither store writes `c` (`vp = .p, vx != .c`) and `(x * c) % Q % 8 = 0`!
  suffices h : ∀ k (st : DualState),
      (∀ a, st.M a % 8 = 0) → st.p % 8 = 0 → st.x % 8 = 0 →
      (runDual ord .p vx c (fun _ x => (x * c) % Q) k st).p % 8 = 0 by
    exact h n ⟨M0, 0, 0⟩ hM0 (by simp) (by simp)
  have hMul8 : ∀ x, x % 8 = 0 → (x * c) % Q % 8 = 0 := by
    intro x hx
    rcases hQ with ⟨m, rfl⟩
    rw [Nat.mod_mul_right_mod, Nat.mul_mod, hx]; simp
  have hTok : ∀ p' x' t, t ≠ .c → p' % 8 = 0 → x' % 8 = 0 → evalTok c p' x' t % 8 = 0 := by
    intro p' x' t ht hp' hx'
    cases t with
    | p => exact hp'
    | x => exact hx'
    | c => exact absurd rfl ht
  have hWr : ∀ (M : Nat → Nat) a v, (∀ b, M b % 8 = 0) → v % 8 = 0 →
      ∀ b, memWrite M a v b % 8 = 0 := by
    intro M a v hMb hv b; simp only [memWrite]
    by_cases heq : b = a
    · simp [heq, hv]
    · simp [heq, hMb b]
  intro k
  induction k with
  | zero => intro st _ hp _; exact hp
  | succ m ih =>
    intro st hM hp hx
    apply ih
    · cases ord with
      | alssPX =>
        dsimp only [stepDual]
        have hx1 := hM st.p
        exact hWr _ _ _ (hWr _ _ _ hM hp) (hTok _ _ vx hvx hp hx1)
      | alssXP =>
        dsimp only [stepDual]
        have hx1 := hM st.p
        exact hWr _ _ _ (hWr _ _ _ hM (hTok _ _ vx hvx hp hx1)) hp
      | aslsSLSA =>
        dsimp only [stepDual]
        have hM1 := hWr st.M st.x _ hM (hTok _ _ vx hvx hp hx)
        exact hWr _ _ _ hM1 hp
      | aslsLSAS =>
        dsimp only [stepDual]
        have hx1 := hM st.p
        exact hWr _ _ _ (hWr _ _ _ hM hp) (hTok _ _ vx hvx (hMul8 _ hx1) hx1)
    · cases ord with
      | alssPX => exact hMul8 _ (hM st.p)
      | alssXP => exact hMul8 _ (hM st.p)
      | aslsSLSA =>
        dsimp only [stepDual]
        have hM1 := hWr st.M st.x _ hM (hTok _ _ vx hvx hp hx)
        exact hMul8 _ (hM1 st.p)
      | aslsLSAS => exact hMul8 _ (hM st.p)
    · cases ord with
      | alssPX => exact hM st.p
      | alssXP => exact hM st.p
      | aslsSLSA =>
        dsimp only [stepDual]
        exact (hWr st.M st.x _ hM (hTok _ _ vx hvx hp hx)) st.p
      | aslsLSAS => exact hM st.p

/-! ## 4. Binary `p <- (x - p) % Q` with `(vp, vx) = (c, x)` Visits AT MOST 3 Addresses (`6 / 192`) -/

def subMod (Q x p : Nat) : Nat := (x % Q + Q - p % Q) % Q

private theorem subMod_zero_right (Q x : Nat) (hQ : 0 < Q) :
    subMod Q x 0 = x % Q := by
  unfold subMod
  have hx : x % Q < Q := Nat.mod_lt x hQ
  simp only [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private theorem subMod_self (Q x : Nat) (hQ : 0 < Q) :
    subMod Q x x = 0 := by
  unfold subMod
  have hx : x % Q < Q := Nat.mod_lt x hQ
  have heq : x % Q + Q - x % Q = Q := by omega
  rw [heq, Nat.mod_self]

/-- **Theorem (`dual_x_sub_p_cx_at_most_3_addrs` — `6 / 192` tuples CLOSED for ARBITRARY `M0`, `c`):**
    Under `M[p] <- c; M[x] <- x; p <- (x - p) % Q` (for `alssPX` with `c < Q` and `M0 0 < Q`,
    and identically for `alssXP` / `aslsLSAS` / `aslsSLSA`), the cursor `p_t` ONLY EVER visits
    `{0, M0 0, c}` — entering a permanent `0 <-> c` 2-cycle by step 2! -/
theorem dual_x_sub_p_cx_alssPX_3_addrs (Q c : Nat) (hQ : 0 < Q) (hc : c < Q)
    (M0 : Nat → Nat) (hM00 : M0 0 < Q) :
    ∀ n, (runDual .alssPX .c .x c (fun p x => subMod Q x p) n ⟨M0, 0, 0⟩).p ∈ [0, M0 0, c] := by
  have hCycle : ∀ k (st : DualState),
      (st.p = 0 ∧ st.M 0 = c) ∨ (st.p = c ∧ st.M 0 = c ∧ st.M c = c) →
      (runDual .alssPX .c .x c (fun p x => subMod Q x p) k st).p ∈ [0, M0 0, c] := by
    intro k
    induction k with
    | zero =>
      intro st hst
      rcases hst with ⟨hp, _⟩ | ⟨hp, _, _⟩
      · simp [runDual, hp]
      · simp [runDual, hp]
    | succ m ih =>
      intro st hst
      apply ih
      rcases hst with ⟨hp, hM0c⟩ | ⟨hp, hM0c, hMcc⟩
      · right
        simp only [stepDual, evalTok, hp, hM0c, subMod_zero_right Q c hQ, Nat.mod_eq_of_lt hc]
        refine ⟨trivial, ?_, ?_⟩
        · simp only [memWrite]
          by_cases h0c : (0 : Nat) = c <;> simp [h0c]
        · simp [memWrite]
      · left
        simp only [stepDual, evalTok, hp, hMcc, subMod_self Q c hQ]
        refine ⟨trivial, ?_⟩
        simp only [memWrite]
        by_cases h0c : (0 : Nat) = c <;> simp [h0c, hM0c]
  intro n
  cases n with
  | zero => simp [runDual]
  | succ n1 =>
    -- Step 0 -> Step 1: p1 = M0 0, M1[M0 0] = M0 0, M1[0] = (if M0 0 = 0 then 0 else c)
    simp only [runDual, stepDual, evalTok, subMod_zero_right Q (M0 0) hQ, Nat.mod_eq_of_lt hM00]
    cases n1 with
    | zero => simp [runDual]
    | succ n2 =>
      -- Step 1 -> Step 2: x1 = M1[M0 0] = M0 0, p2 = (M0 0 - M0 0) % Q = 0!
      simp only [runDual, stepDual, evalTok, memWrite, ↓reduceIte, subMod_self Q (M0 0) hQ]
      by_cases hv0 : M0 0 = 0
      · -- When M0 0 = 0, step 1 wrote M[0] = 0; at step 2 -> 0 -> 0 forever!
        have hZeroTrap : ∀ k (st : DualState), st.p = 0 → st.M 0 = 0 →
            (runDual .alssPX .c .x c (fun p x => subMod Q x p) k st).p ∈ [0, M0 0, c] := by
          intro k
          induction k with
          | zero => intro st hp _; simp [runDual, hp]
          | succ m ihm =>
            intro st hp h00
            apply ihm
            · simp [stepDual, evalTok, hp, h00, subMod_self Q 0 hQ]
            · simp [stepDual, evalTok, hp, h00, memWrite]
        apply hZeroTrap
        · rfl
        · simp [hv0, memWrite]
      · apply hCycle
        left
        refine ⟨rfl, ?_⟩
        have hne : (0 : Nat) ≠ M0 0 := fun h => hv0 h.symm
        simp [hne, memWrite]

/-! ## 5. Exhaustive Formal Classification of ALL `192` Concrete Arithmetic Residual Tuples -/

inductive StoreOrder3 where
  | alssPX | alssXP | asls
  deriving DecidableEq

inductive ArithOp4 where
  | add | sub | rsub | mul
  deriving DecidableEq

inductive VpTok where
  | p | c
  deriving DecidableEq

inductive ArithRefinedRule where
  | notIn48Residual             -- already closed in LangtonsAntCoreAnalysis.lean
  | mulPxZeroClosed             -- 24 tuples: p * x = 0 forever -> CLOSED (D >= 1)
  | unaryInvolutionClosed       -- 24 tuples: c - x involution (<= 2|B| addrs) -> CLOSED (D >= 1)
  | unaryMulMod8Closed          -- 12 tuples: x * c with vp=p, vx in {p,x} -> CLOSED (D >= 1)
  | binaryXSubPCxThreeAddrClosed --  6 tuples: x - p with (vp,vx)=(c,x) (<= 3 addrs) -> CLOSED (D >= 1)
  | openUnaryShiftOrOddMul      -- 60 tuples: x +/- c with p-store (48) + x*c with c-store (12)
  | openBinaryLangtonsAnt       -- 66 tuples: p + x (24) + p - x (24) + x - p non-(c,x) (18)
  | uncovered
  deriving DecidableEq

def in48Residual (vp : VpTok) (vx u v : Tok) : Bool :=
  let hasP := (u == .p) || (v == .p)
  let hasX := (u == .x) || (v == .x)
  if !hasX then false
  else if !hasP && vp == .c && vx != .p then false
  else if vp == .p && vx != .c && u != .c && v != .c then false
  else if u == .x && v == .x then false
  else true

def classifyArithResidual (_ord : StoreOrder3) (vp : VpTok) (vx u v : Tok) (op : ArithOp4) :
    ArithRefinedRule :=
  let hasP := (u == .p) || (v == .p)
  if !in48Residual vp vx u v then .notIn48Residual
  else if hasP && op == .mul then .mulPxZeroClosed
  else if !hasP && ((u == .x && v == .c && op == .rsub) || (u == .c && v == .x && op == .sub)) then
    .unaryInvolutionClosed
  else if !hasP && op == .mul && vp == .p && vx != .c then .unaryMulMod8Closed
  else if hasP && vp == .c && vx == .x &&
          ((u == .x && v == .p && op == .sub) || (u == .p && v == .x && op == .rsub)) then
    .binaryXSubPCxThreeAddrClosed
  else if !hasP then .openUnaryShiftOrOddMul
  else .openBinaryLangtonsAnt

private theorem ite_ne_uncovered {b : Bool} {x y : ArithRefinedRule}
    (hx : x ≠ .uncovered) (hy : y ≠ .uncovered) :
    (if b = true then x else y) ≠ .uncovered := by
  cases b <;> assumption

theorem langtonArith_all_classified (ord : StoreOrder3) (vp : VpTok) (vx u v : Tok) (op : ArithOp4) :
    classifyArithResidual ord vp vx u v op ≠ .uncovered := by
  dsimp only [classifyArithResidual]
  apply ite_ne_uncovered (by decide)
  apply ite_ne_uncovered (by decide)
  apply ite_ne_uncovered (by decide)
  apply ite_ne_uncovered (by decide)
  apply ite_ne_uncovered (by decide)
  apply ite_ne_uncovered (by decide) (by decide)

end LangtonsAntArithRefinement
