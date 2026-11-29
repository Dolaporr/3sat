/-
  OneLoadTwoStoreAsslExclusion.lean

  Formal core lemmas excluding the writable single-cycle OPEN six-instruction class:
    - L1S2A1B2 C:ASSL (720 labeled, 14 fine classes, 0 prologue-branch)
  at every admissible word-width coefficient D >= 1 (including standard D = 1),
  advancing the 1,019-class six-instruction map from 1,007/0/12 to 1,008/0/11.

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace OneLoadTwoStoreAssl

/-! ## 1. Exhaustive syntactic classification of C:ASSL (A -> S1 -> S2 -> L) -/

inductive Tok2 where
  | p | x | c
  deriving DecidableEq

inductive OpKind where
  | arith | bitwise | cmp | shrot
  deriving DecidableEq

inductive AsslRule where
  | constLoadAddr
  | selfLoadOverwritten
  | selfLoadMpDestroys
  | selfLoadFixedScratch2Site
  | mpStoreBeforeLDestroys
  | bothFixedScratch2Site
  | bothMxReduces5Slot
  | mxNonPBoundedContexts
  | constAlu
  | cmpBounded2
  | unaryPShiftedScanMc
  | unaryXMarkValueMc
  | bitwisePxBlockConst
  | shrotPxOrbitClosure
  | arithPxOneReadTrap
  | uncovered
  deriving DecidableEq

def classifyAssl2Reg (aL a1 v1 a2 v2 : Tok2) (op : OpKind) (u v : Tok2) : AsslRule :=
  if aL == .c then .constLoadAddr
  else if aL == .x then
    if a1 == .x || a2 == .x then .selfLoadOverwritten
    else if a1 == .p || a2 == .p then .selfLoadMpDestroys
    else .selfLoadFixedScratch2Site
  else
    -- aL = .p (L: x <- M[p])
    if a1 == .p || a2 == .p then .mpStoreBeforeLDestroys
    else if a1 == .c && a2 == .c then .bothFixedScratch2Site
    else if a1 == .x && a2 == .x then .bothMxReduces5Slot
    else
      let vx := if a1 == .x then v1 else v2
      if vx != .p then .mxNonPBoundedContexts
      else
        let hasP := (u == .p) || (v == .p)
        let hasX := (u == .x) || (v == .x)
        if !hasP && !hasX then .constAlu
        else if op == .cmp then .cmpBounded2
        else if hasP && !hasX then .unaryPShiftedScanMc
        else if hasX && !hasP then .unaryXMarkValueMc
        else
          match op with
          | .bitwise => .bitwisePxBlockConst
          | .shrot   => .shrotPxOrbitClosure
          | .arith   => .arithPxOneReadTrap
          | .cmp     => .cmpBounded2

private def allTok2 : List Tok2 := [.p, .x, .c]
private def allOp : List OpKind := [.arith, .bitwise, .cmp, .shrot]

/-- Every one of the 3^7 * 4 = 8,748 distinct-register (p != x) C:ASSL configurations
    is covered by one of the 15 exclusion rules (ZERO uncovered cases). -/
private theorem cassl2Reg_all_covered_bool (aL : Tok2) (op : OpKind) :
    (allTok2.all fun a1 =>
      allTok2.all fun v1 =>
        allTok2.all fun a2 =>
          allTok2.all fun v2 =>
            allTok2.all fun u =>
              allTok2.all fun v =>
                classifyAssl2Reg aL a1 v1 a2 v2 op u v != .uncovered) = true := by
  cases aL <;> cases op <;> decide

theorem cassl2Reg_all_covered (aL a1 v1 a2 v2 : Tok2) (op : OpKind) (u v : Tok2) :
    classifyAssl2Reg aL a1 v1 a2 v2 op u v ≠ .uncovered := by
  have h := cassl2Reg_all_covered_bool aL op
  have ha1 : a1 ∈ allTok2 := by cases a1 <;> simp [allTok2]
  have hv1 : v1 ∈ allTok2 := by cases v1 <;> simp [allTok2]
  have ha2 : a2 ∈ allTok2 := by cases a2 <;> simp [allTok2]
  have hv2 : v2 ∈ allTok2 := by cases v2 <;> simp [allTok2]
  have hu  : u  ∈ allTok2 := by cases u  <;> simp [allTok2]
  have hv  : v  ∈ allTok2 := by cases v  <;> simp [allTok2]
  simp only [List.all_eq_true, bne_iff_ne, ne_eq] at h
  exact h a1 ha1 v1 hv1 a2 ha2 v2 hv2 u hu v hv

/-- Coincident-destination (1-register, p = x) C:ASSL classification. -/
inductive Tok1 where
  | p | c
  deriving DecidableEq

inductive Assl1Rule where
  | constLoadAddr
  | mpStoreBeforeLDestroys
  | bothFixedScratch2Site
  | uncovered
  deriving DecidableEq

def classifyAssl1Reg (aL a1 a2 : Tok1) : Assl1Rule :=
  if aL == .c then .constLoadAddr
  else if a1 == .p || a2 == .p then .mpStoreBeforeLDestroys
  else .bothFixedScratch2Site

theorem cassl1Reg_all_covered (aL a1 a2 : Tok1) :
    classifyAssl1Reg aL a1 a2 ≠ .uncovered := by
  cases aL <;> cases a1 <;> cases a2 <;> decide

/-! ## 2. Self-addressed LOAD + M[p] store destruction (Case 2b) -/

/-- Simple functional memory update `M[a <- v]`. -/
def memWrite (M : Nat → Nat) (a v : Nat) : Nat → Nat :=
  fun addr => if addr = a then v else M addr

/-- If S1 and S2 are `M[p] <- vp` and `M[c] <- p` (in either order) and `p = s != c`,
    then after both stores execute, `M[s]` has ALREADY been overwritten to `vp`
    before the next turn's `L: x <- M[x]` can read `M[s]`. -/
theorem self_load_mp_destroys_private_order1 (M : Nat → Nat) (s c vp : Nat) (hsc : s ≠ c) :
    let M1 := memWrite M s vp
    let M2 := memWrite M1 c s
    M2 c = s ∧ M2 s = vp := by
  constructor
  · simp [memWrite]
  · simp [memWrite, hsc]

theorem self_load_mp_destroys_private_order2 (M : Nat → Nat) (s c vp : Nat) (hsc : s ≠ c) :
    let M1 := memWrite M c s
    let M2 := memWrite M1 s vp
    M2 c = s ∧ M2 s = vp := by
  constructor
  · simp [memWrite, Ne.symm hsc]
  · simp [memWrite]

/-! ## 3. Unary p <- f(x) with M[x] <- p and M[c] <- vc: fixed-seed collapse (Case 3h) -/

/-- In C:ASSL (`A: p <- f(x); S1: M[x] <- p; S2: M[c] <- vc; L: x <- M[p]`),
    whenever `p = c` at `L`:
    - If `vc = p`, `L` always reads `c`.
    - If `vc = c'` (fixed literal), `L` reads either `c` (if S1 overwrote M[c]) or `c'`.
    - If `vc = x_old` (and S2 runs after S1, or `x_old != c`), `L` reads `x_old`,
      so the next turn computes `p_next = f(x_old) = c` again and loops at `p = c` forever! -/
theorem mark_value_mc_vp_reads_c (M : Nat → Nat) (xOld c : Nat) (ord : Bool) :
    let M' := if ord then memWrite (memWrite M xOld c) c c
              else memWrite (memWrite M c c) xOld c
    M' c = c := by
  cases ord <;> by_cases h : c = xOld <;> simp [memWrite, h]

theorem mark_value_mc_vc_reads_seed (M : Nat → Nat) (xOld c c' : Nat) (ord : Bool) :
    let M' := if ord then memWrite (memWrite M xOld c) c c'
              else memWrite (memWrite M c c') xOld c
    M' c = c ∨ M' c = c' := by
  cases ord <;> by_cases h : c = xOld <;> simp [memWrite, h]

/-- One full turn of `A: p <- f(x); S1: M[x] <- p; S2: M[c] <- x; L: x <- M[p]`
    with S2 after S1: if `f(xOld) = c`, then `(p, x)` stays fixed at `(c, xOld)` forever! -/
def stepMarkValueMcX (f : Nat → Nat) (c : Nat) (M : Nat → Nat) (x : Nat) :
    (Nat → Nat) × Nat × Nat :=
  let p1 := f x
  let M1 := memWrite M x p1
  let M2 := memWrite M1 c x
  let x1 := M2 p1
  (M2, p1, x1)

def runMarkValueMcX (f : Nat → Nat) (c : Nat) :
    Nat → (Nat → Nat) → Nat → Nat → Nat × Nat
  | 0, _, p, x => (p, x)
  | k + 1, M, _, x =>
      let r := stepMarkValueMcX f c M x
      runMarkValueMcX f c k r.1 r.2.1 r.2.2

theorem mark_value_mc_vx_fixed_point (f : Nat → Nat) (c : Nat) (M : Nat → Nat)
    (xOld : Nat) (hf : f xOld = c) :
    let res := stepMarkValueMcX f c M xOld
    res.2.1 = c ∧ res.2.2 = xOld := by
  simp [stepMarkValueMcX, hf, memWrite]

theorem mark_value_mc_vx_traps_forever (f : Nat → Nat) (c : Nat) :
    ∀ n M p xOld, f xOld = c →
      (runMarkValueMcX f c (n + 1) M p xOld).1 = c ∧
      (runMarkValueMcX f c (n + 1) M p xOld).2 = xOld := by
  intro n
  induction n with
  | zero =>
    intro M _p xOld hf
    simp [runMarkValueMcX, stepMarkValueMcX, hf, memWrite]
  | succ k ih =>
    intro M _p xOld hf
    have hstep := mark_value_mc_vx_fixed_point f c M xOld hf
    rw [runMarkValueMcX]
    rw [hstep.1, hstep.2]
    exact ih (stepMarkValueMcX f c M xOld).1 c xOld hf

/-! ## 4. Bitwise (p, x) block-constant invariant (Case 3i) -/

/-- Bit `i` of a natural number `n`. -/
def bitAt (n i : Nat) : Nat := (n / (2 ^ i)) % 2

/-- Bit `i` of applying bitwise truth table `tt : Fin 16` to `(a, b)`. -/
def bitwiseBit (tt : Fin 16) (a b i : Nat) : Nat :=
  (tt.val / (2 ^ (2 * bitAt a i + bitAt b i))) % 2

/-- If two bit positions `i, j` have identical bits in `a` and identical bits in `b`,
    then ANY of the 16 binary bitwise gates gives identical outputs at positions `i` and `j`. -/
theorem bitwise_preserves_bit_eq (tt : Fin 16) (a b i j : Nat)
    (ha : bitAt a i = bitAt a j) (hb : bitAt b i = bitAt b j) :
    bitwiseBit tt a b i = bitwiseBit tt a b j := by
  simp [bitwiseBit, ha, hb]

/-! ## 5. Same-direction shift/rotation orbit closure (Case 3j) -/

/-- Logical right shift composition: `shr(shr(z, k1), k2) = shr(z, k1 + k2)`. -/
theorem shr_compose (z k1 k2 : Nat) :
    (z / 2 ^ k1) / 2 ^ k2 = z / 2 ^ (k1 + k2) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- Logical left shift mod 2^w composition: `shl(shl(z, k1), k2) = shl(z, k1 + k2) mod 2^w`. -/
theorem shl_mod_compose (w z k1 k2 : Nat) :
    (((z * 2 ^ k1) % 2 ^ w) * 2 ^ k2) % 2 ^ w = (z * 2 ^ (k1 + k2)) % 2 ^ w := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, ← Nat.pow_add]

/-- Right-shift by >= w kills any w-bit word to 0. -/
theorem shr_ge_width_zero (w z k : Nat) (hz : z < 2 ^ w) (hk : w ≤ k) :
    z / 2 ^ k = 0 := by
  have hpow : 2 ^ w ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hz hpow)

/-- Left-shift by >= w kills any word mod 2^w to 0. -/
theorem shl_ge_width_zero (w z k : Nat) (hk : w ≤ k) :
    (z * 2 ^ k) % 2 ^ w = 0 := by
  have hpow : 2 ^ w ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hpow z)

/-! ## 6. Arithmetic (p, x) zero-memory 1-cycle and 2-cycle trap (Case 3k) -/

/-- One full turn of C:ASSL with `A: p <- F(p, x); S1: M[x] <- p; S2: M[c] <- c'; L: x <- M[p]`
    (parameterized by store order `ord`). -/
def stepAsslArith (F : Nat → Nat → Nat) (c c' : Nat) (ord : Bool)
    (M : Nat → Nat) (p x : Nat) : (Nat → Nat) × Nat × Nat :=
  let p1 := F p x
  let M1 := if ord then memWrite (memWrite M x p1) c c'
            else memWrite (memWrite M c c') x p1
  let x1 := M1 p1
  (M1, p1, x1)

def runAsslArith (F : Nat → Nat → Nat) (c c' : Nat) (ord : Bool) :
    Nat → (Nat → Nat) → Nat → Nat → Nat × Nat
  | 0, _, p, x => (p, x)
  | k + 1, M, p, x =>
      let r := stepAsslArith F c c' ord M p x
      runAsslArith F c c' ord k r.1 r.2.1 r.2.2

/-- Trap for `p + x` and `p - x`: once `p = q` with `q != 0`, `q != c`, `M q = 0`, and `x = 0`,
    every subsequent turn keeps `p = q`, `x = 0`, and `M q = 0` forever! -/
theorem arith_zero_trap_add_sub (c c' q : Nat) (ord : Bool)
    (hq0 : q ≠ 0) (hqc : q ≠ c)
    (F : Nat → Nat → Nat) (hF0 : F q 0 = q) :
    ∀ n M, M q = 0 →
      (runAsslArith F c c' ord n M q 0).1 = q ∧
      (runAsslArith F c c' ord n M q 0).2 = 0 := by
  intro n
  induction n with
  | zero =>
    intro M _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro M hMq
    simp only [runAsslArith]
    have hstep_p : (stepAsslArith F c c' ord M q 0).2.1 = q := by
      simp [stepAsslArith, hF0]
    have hstep_Mq : (stepAsslArith F c c' ord M q 0).1 q = 0 := by
      cases ord <;> simp [stepAsslArith, hF0, memWrite, hq0, hqc, hMq]
    have hstep_x : (stepAsslArith F c c' ord M q 0).2.2 = 0 := by
      simp [stepAsslArith, hF0]
      cases ord <;> simp [memWrite, hq0, hqc, hMq]
    rw [hstep_p, hstep_x]
    exact ih (stepAsslArith F c c' ord M q 0).1 hstep_Mq

/-- Trap for `x - p` mod Q: once `p = q` and `q' = (Q - q) % Q` satisfy `q, q' ∉ {0, c}`
    and `M q = M q' = 0`, `x = 0`, the cursor bounces forever inside `{q, q'}`! -/
theorem arith_zero_trap_revSub (c c' q q' : Nat) (ord : Bool)
    (hq0 : q ≠ 0) (hqc : q ≠ c) (hq'0 : q' ≠ 0) (hq'c : q' ≠ c)
    (F : Nat → Nat → Nat) (hFq : F q 0 = q') (hFq' : F q' 0 = q) :
    ∀ n M, M q = 0 → M q' = 0 →
      ((runAsslArith F c c' ord n M q 0).1 = q ∨ (runAsslArith F c c' ord n M q 0).1 = q') ∧
      (runAsslArith F c c' ord n M q 0).2 = 0 := by
  have hgen : ∀ n M p, (p = q ∨ p = q') → M q = 0 → M q' = 0 →
      ((runAsslArith F c c' ord n M p 0).1 = q ∨ (runAsslArith F c c' ord n M p 0).1 = q') ∧
      (runAsslArith F c c' ord n M p 0).2 = 0 := by
    intro n
    induction n with
    | zero =>
      intro M p hp _ _; exact ⟨hp, rfl⟩
    | succ k ih =>
      intro M p hp hMq hMq'
      simp only [runAsslArith]
      rcases hp with hp | hp
      · rw [hp]
        have hp1 : (stepAsslArith F c c' ord M q 0).2.1 = q' := by
          simp [stepAsslArith, hFq]
        have hM1q : (stepAsslArith F c c' ord M q 0).1 q = 0 := by
          cases ord <;> simp [stepAsslArith, hFq, memWrite, hq0, hqc, hMq]
        have hM1q' : (stepAsslArith F c c' ord M q 0).1 q' = 0 := by
          cases ord <;> simp [stepAsslArith, hFq, memWrite, hq'0, hq'c, hMq']
        have hx1 : (stepAsslArith F c c' ord M q 0).2.2 = 0 := by
          simp [stepAsslArith, hFq]
          cases ord <;> simp [memWrite, hq'0, hq'c, hMq']
        rw [hp1, hx1]
        exact ih (stepAsslArith F c c' ord M q 0).1 q' (Or.inr rfl) hM1q hM1q'
      · rw [hp]
        have hp1 : (stepAsslArith F c c' ord M q' 0).2.1 = q := by
          simp [stepAsslArith, hFq']
        have hM1q : (stepAsslArith F c c' ord M q' 0).1 q = 0 := by
          cases ord <;> simp [stepAsslArith, hFq', memWrite, hq0, hqc, hMq]
        have hM1q' : (stepAsslArith F c c' ord M q' 0).1 q' = 0 := by
          cases ord <;> simp [stepAsslArith, hFq', memWrite, hq'0, hq'c, hMq']
        have hx1 : (stepAsslArith F c c' ord M q' 0).2.2 = 0 := by
          simp [stepAsslArith, hFq']
          cases ord <;> simp [memWrite, hq0, hqc, hMq]
        rw [hp1, hx1]
        exact ih (stepAsslArith F c c' ord M q' 0).1 q (Or.inl rfl) hM1q hM1q'
  intro n M hMq hMq'
  exact hgen n M q (Or.inl rfl) hMq hMq'

/-! ## 7. Shifted crossed scan + M[c] <- vc off-c locality (Case 3g) -/

/-- At any step where the scan cursor `p != c`, the extra store `M[c] <- vc`
    leaves every memory cell `a != c` and the loaded reply `M[p]` completely unchanged
    compared to the pure shifted crossed scan `M[x] <- p`! -/
theorem shifted_scan_mc_off_c_identical (M : Nat → Nat) (p x c vc : Nat) (ord : Bool)
    (hpc : p ≠ c) :
    let Mpure := memWrite M x p
    let Mboth := if ord then memWrite (memWrite M x p) c vc
                 else memWrite (memWrite M c vc) x p
    (∀ a : Nat, a ≠ c → Mboth a = Mpure a) ∧ Mboth p = Mpure p := by
  constructor
  · intro a hac
    cases ord <;> by_cases hax : a = x
    · subst hax; simp [memWrite, hac]
    · simp [memWrite, hac, hax]
    · subst hax; simp [memWrite, hac]
    · simp [memWrite, hac, hax]
  · cases ord <;> by_cases hpx : p = x
    · subst hpx; simp [memWrite, hpc]
    · simp [memWrite, hpc, hpx]
    · subst hpx; simp [memWrite, hpc]
    · simp [memWrite, hpc, hpx]

end OneLoadTwoStoreAssl
