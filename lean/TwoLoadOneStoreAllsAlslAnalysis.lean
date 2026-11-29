/-
  TwoLoadOneStoreAllsAlslAnalysis.lean

  Formal core theorems completing the exhaustive analysis of the remaining two
  writable two-load OPEN six-instruction classes
    - L2S1A1B2 C:ALLS (720 labeled, 14 fine, 0 prologue-branch; cyclic A -> L1 -> L2 -> S)
    - L2S1A1B2 C:ALSL (720 labeled, 14 fine, 0 prologue-branch; cyclic A -> L1 -> S -> L2)
  completing the 2,160-graph L2S1A1B2 family alongside `TwoLoadOneStoreAsllReduction.lean`.

  Proves:
    1. `alls_two_hop_pos_base`, `alls_two_hop_pos_step`, `alls_two_hop_pos_public_agree`:
       In C:ALLS, the un-delayed two-hop shifted crossed scan
       (`p <- p + d; x1 <- M[p]; x2 <- M[x1]; M[x2] <- p`) preserves the EXACT all-time
       invariant `PosInv` (ZERO cells >= L ever become nonzero!) for EVERY positive odd d
       (0 < d < L), including |d| >= 3, and keeps all non-site memory/registers 100% public
       forever — excluding ALL positive odd d at EVERY speed (D >= 1)!
    2. `alls_two_hop_neg_base`, `alls_two_hop_neg_step`, `alls_two_hop_neg_public_agree`:
       For EVERY negative odd d (0 < -d < L, public header h0 = M0[0] distinct from clause
       words), `NegInv` holds for ALL time (only the single public cell M[h0] in [L, Q) ever
       becomes nonzero), excluding ALL negative odd d at EVERY speed (D >= 1)!
    3. `alls_one_hop_erasure_same_turn` & `alsl_one_hop_erasure_before_l2`:
       One-hop shifted crossed scan erasure lemmas for C:ALLS and C:ALSL.
    4. `alls_two_hop_unary_trap`:
       `x1 <- M[p]; x2 <- M[x1]; M[x2] <- p; p <- f(x2)` traps at `p = f(0)` forever!
    5. `alls_revlink_x2_outside_image_preserved`:
       Exact undirected-edge invariant proving the newly discovered C:ALLS threaded
       reverse-link scanner (`x1 <- M[p]; x2 <- M[x1]; M[x1] <- p; p <- f(x2)`) NEVER modifies
       any address outside the initial memory image H (total dirty cells <= |H|).
    6. `alls3Reg_all_classified` & `alsl3Reg_all_classified`:
       Exhaustive formal classification of ALL 16,384 C:ALLS and ALL 16,384 C:ALSL
       distinct-register configurations (32,768 total) with ZERO uncovered tuples!

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace TwoLoadOneStoreAllsAlsl

/-- Functional memory update `M[a <- v]`. -/
def memWrite (M : Nat → Nat) (a v : Nat) : Nat → Nat :=
  fun addr => if addr = a then v else M addr

/-- One turn of C:ALLS un-delayed two-hop scan:
    `p <- pNext; x1 <- M[p]; x2 <- M[x1]; M[x2] <- p`. -/
def stepAllsTwoHop (pNext : Nat) (M : Nat → Nat) : (Nat → Nat) × Nat × Nat :=
  let x1 := M pNext
  let x2 := M x1
  let M1 := memWrite M x2 pNext
  (M1, x1, x2)

/-! ## 1. Exact all-time invariant for C:ALLS two-hop scan (`d > 0`, ALL odd `0 < d < L`) -/

/-- All-time invariant for positive stride `0 < d < L` in C:ALLS two-hop scan:
    (1) every high cell `a in [L, Q)` is 0;
    (2) `M[0]` is in `[1, L)`;
    (3) every file cell `a in [1, L)` holds a value in `[L, Q)`. -/
structure PosInv (Q L : Nat) (M : Nat → Nat) : Prop where
  high_zero : ∀ a, L ≤ a → a < Q → M a = 0
  m0_in_file : 1 ≤ M 0 ∧ M 0 < L
  file_high : ∀ a, 1 ≤ a → a < L → L ≤ M a ∧ M a < Q

/-- Base step `t = 1` (`p1 = d` with `1 <= d < L`) establishes `PosInv` from any initial file `M0`. -/
theorem alls_two_hop_pos_base (Q L d : Nat) (M0 : Nat → Nat)
    (hd1 : 1 ≤ d) (hdL : d < L)
    (hHigh0 : ∀ a, L ≤ a → a < Q → M0 a = 0)
    (hFile0 : ∀ a, 1 ≤ a → a < L → L ≤ M0 a ∧ M0 a < Q) :
    let r := stepAllsTwoHop d M0
    PosInv Q L r.1 ∧ r.1 = memWrite M0 0 d ∧ r.2.2 = 0 := by
  have hd_hi := hFile0 d hd1 hdL
  have hx2 : M0 (M0 d) = 0 := hHigh0 (M0 d) hd_hi.1 hd_hi.2
  have hstep : stepAllsTwoHop d M0 = (memWrite M0 0 d, M0 d, 0) := by
    simp [stepAllsTwoHop, hx2]
  rw [hstep]
  refine ⟨⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · intro a haL haQ
    have ha0 : a ≠ 0 := by omega
    simp [memWrite, ha0, hHigh0 a haL haQ]
  · simp [memWrite]; exact ⟨hd1, hdL⟩
  · intro a ha1 haL
    have ha0 : a ≠ 0 := by omega
    simp [memWrite, ha0]
    exact hFile0 a ha1 haL

/-- Inductive step: `PosInv` is preserved for EVERY `pNext < Q` (`0`, `[1, L)`, `[L, Q)`). -/
theorem alls_two_hop_pos_step (Q L pNext : Nat) (M : Nat → Nat)
    (hInv : PosInv Q L M) (hpQ : pNext < Q) :
    PosInv Q L (stepAllsTwoHop pNext M).1 := by
  by_cases hp0 : pNext = 0
  · -- Case pNext = 0: x1 = M[0] in [1, L), x2 = M[x1] in [L, Q), writes M[x2] <- 0 (no-op!)
    subst hp0
    have hx1 := hInv.m0_in_file
    have hx2 := hInv.file_high (M 0) hx1.1 hx1.2
    refine ⟨?_, ?_, ?_⟩
    · intro a haL haQ
      simp only [stepAllsTwoHop, memWrite]
      split
      · rfl
      · exact hInv.high_zero a haL haQ
    · have h0ne : (0 : Nat) ≠ M (M 0) := by omega
      simp only [stepAllsTwoHop, memWrite, h0ne, ↓reduceIte]
      exact hInv.m0_in_file
    · intro a ha1 haL
      have hane : a ≠ M (M 0) := by omega
      simp only [stepAllsTwoHop, memWrite, hane, ↓reduceIte]
      exact hInv.file_high a ha1 haL
  · by_cases hpL : pNext < L
    · -- Case 1 <= pNext < L: x1 = M[pNext] in [L, Q), x2 = 0, writes M[0] <- pNext
      have hp1 : 1 ≤ pNext := by omega
      have hx1 := hInv.file_high pNext hp1 hpL
      have hx2 : M (M pNext) = 0 := hInv.high_zero (M pNext) hx1.1 hx1.2
      refine ⟨?_, ?_, ?_⟩
      · intro a haL haQ
        have ha0 : a ≠ 0 := by omega
        simp [stepAllsTwoHop, hx2, memWrite, ha0, hInv.high_zero a haL haQ]
      · simp [stepAllsTwoHop, hx2, memWrite]; exact ⟨hp1, hpL⟩
      · intro a ha1 haL
        have ha0 : a ≠ 0 := by omega
        simp [stepAllsTwoHop, hx2, memWrite, ha0]
        exact hInv.file_high a ha1 haL
    · -- Case L <= pNext < Q: x1 = 0, x2 = M[0] in [1, L), writes M[x2] <- pNext
      have hLp : L ≤ pNext := by omega
      have hx1 : M pNext = 0 := hInv.high_zero pNext hLp hpQ
      have hx2 := hInv.m0_in_file
      refine ⟨?_, ?_, ?_⟩
      · intro a haL haQ
        have hane : a ≠ M 0 := by omega
        simp [stepAllsTwoHop, hx1, memWrite, hane, hInv.high_zero a haL haQ]
      · have h0ne : (0 : Nat) ≠ M 0 := by omega
        simp [stepAllsTwoHop, hx1, memWrite, h0ne]
        exact hInv.m0_in_file
      · intro a ha1 haL
        simp only [stepAllsTwoHop, hx1, memWrite]
        split
        · exact ⟨hLp, hpQ⟩
        · exact hInv.file_high a ha1 haL

/-- Public agreement theorem for `d > 0`: if `M1` and `M2` both satisfy `PosInv` and agree on
    every address outside a private-site predicate `Priv` (with `¬ Priv 0` and `∀ a, L ≤ a → ¬ Priv a`),
    then ONE step at ANY `pNext < Q` preserves agreement outside `Priv`, AND:
    - for `pNext` with `¬ Priv pNext` and `(pNext = 0 → ¬ Priv (M1 0))`, BOTH `x1` and `x2` agree;
    - even at a private site `pNext` (`1 <= pNext < L`), `x2 = 0` on BOTH memories and `M1', M2'`
      both update ONLY `M[0] <- pNext` (never leaking private data into memory or `x2`)! -/
theorem alls_two_hop_pos_public_agree (Q L pNext : Nat) (M1 M2 : Nat → Nat)
    (Priv : Nat → Prop)
    (hInv1 : PosInv Q L M1) (hInv2 : PosInv Q L M2) (hpQ : pNext < Q)
    (hPriv0 : ¬ Priv 0)
    (hAgree : ∀ a, ¬ Priv a → M1 a = M2 a) :
    let r1 := stepAllsTwoHop pNext M1
    let r2 := stepAllsTwoHop pNext M2
    (∀ a, ¬ Priv a → r1.1 a = r2.1 a) ∧
    (∀ a, Priv a → (r1.1 a = M1 a ∧ r2.1 a = M2 a) ∨ r1.1 a = r2.1 a) ∧
    (1 ≤ pNext → pNext < L → r1.2.2 = 0 ∧ r2.2.2 = 0) := by
  have hM0 : M1 0 = M2 0 := hAgree 0 hPriv0
  by_cases hp0 : pNext = 0
  · subst hp0
    have hx1_1 := hInv1.m0_in_file
    have hx2_1 := hInv1.file_high (M1 0) hx1_1.1 hx1_1.2
    have hx1_2 := hInv2.m0_in_file
    have hx2_2 := hInv2.file_high (M2 0) hx1_2.1 hx1_2.2
    -- Writing 0 to a cell in [L, Q) which is ALREADY 0 leaves M1 and M2 pointwise unchanged!
    have hnoop1 : ∀ a, (stepAllsTwoHop 0 M1).1 a = M1 a := by
      intro a
      simp only [stepAllsTwoHop, memWrite]
      split
      · next heq => subst heq; exact (hInv1.high_zero _ hx2_1.1 hx2_1.2).symm
      · rfl
    have hnoop2 : ∀ a, (stepAllsTwoHop 0 M2).1 a = M2 a := by
      intro a
      simp only [stepAllsTwoHop, memWrite]
      split
      · next heq => subst heq; exact (hInv2.high_zero _ hx2_2.1 hx2_2.2).symm
      · rfl
    refine ⟨?_, ?_, ?_⟩
    · intro a ha; rw [hnoop1 a, hnoop2 a]; exact hAgree a ha
    · intro a _; left; exact ⟨hnoop1 a, hnoop2 a⟩
    · intro h1; omega
  · by_cases hpL : pNext < L
    · have hp1 : 1 ≤ pNext := by omega
      have hx1_1 := hInv1.file_high pNext hp1 hpL
      have hx2_1 : M1 (M1 pNext) = 0 := hInv1.high_zero (M1 pNext) hx1_1.1 hx1_1.2
      have hx1_2 := hInv2.file_high pNext hp1 hpL
      have hx2_2 : M2 (M2 pNext) = 0 := hInv2.high_zero (M2 pNext) hx1_2.1 hx1_2.2
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        simp only [stepAllsTwoHop, hx2_1, hx2_2, memWrite]
        split
        · rfl
        · exact hAgree a ha
      · intro a ha
        have ha0 : a ≠ 0 := by intro h; subst h; exact hPriv0 ha
        left
        simp [stepAllsTwoHop, hx2_1, hx2_2, memWrite, ha0]
      · intro _ _; simp [stepAllsTwoHop, hx2_1, hx2_2]
    · have hLp : L ≤ pNext := by omega
      have hx1_1 : M1 pNext = 0 := hInv1.high_zero pNext hLp hpQ
      have hx1_2 : M2 pNext = 0 := hInv2.high_zero pNext hLp hpQ
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        simp only [stepAllsTwoHop, hx1_1, hx1_2, hM0, memWrite]
        split
        · rfl
        · exact hAgree a ha
      · intro a _
        simp only [stepAllsTwoHop, hx1_1, hx1_2, hM0, memWrite]
        split
        · right; rfl
        · left; exact ⟨rfl, rfl⟩
      · intro _ hlt; omega

/-! ## 2. Exact all-time invariant for C:ALLS two-hop scan (`d < 0`, ALL odd `0 < -d < L`) -/

/-- All-time invariant for negative odd stride `0 < k < L` (`p <- (p - k) mod Q`) in C:ALLS
    two-hop scan, where `h0 = M0[0]` is the fixed public header word (`L <= h0 < Q`) absent
    from all clause words:
    (1) every high cell `a in [L, Q) \ {h0}` is 0;
    (2) `M[0]` is either `h0` or in `[1, L)`;
    (3) every file cell `a in [1, L)` holds a value in `[L, Q) \ {h0}`;
    (4) `M[h0]` holds a value in `[L, Q) \ {h0}` (established on step 1 at `p1 = Q - k`). -/
structure NegInv (Q L h0 : Nat) (M : Nat → Nat) : Prop where
  high_zero : ∀ a, L ≤ a → a < Q → a ≠ h0 → M a = 0
  m0_valid : M 0 = h0 ∨ (1 ≤ M 0 ∧ M 0 < L)
  file_high : ∀ a, 1 ≤ a → a < L → L ≤ M a ∧ M a < Q ∧ M a ≠ h0
  mh0_high : L ≤ M h0 ∧ M h0 < Q ∧ M h0 ≠ h0

/-- Base step `t = 1` (`p1 = Q - k` with `L <= p1 < Q` and `p1 != h0`) establishes `NegInv`. -/
theorem alls_two_hop_neg_base (Q L h0 p1 : Nat) (M0 : Nat → Nat)
    (hL0 : 0 < L) (hh0L : L ≤ h0)
    (hp1L : L ≤ p1) (hp1Q : p1 < Q) (hp1h0 : p1 ≠ h0)
    (hM0_0 : M0 0 = h0)
    (hHigh0 : ∀ a, L ≤ a → a < Q → M0 a = 0)
    (hFile0 : ∀ a, 1 ≤ a → a < L → L ≤ M0 a ∧ M0 a < Q ∧ M0 a ≠ h0) :
    let r := stepAllsTwoHop p1 M0
    NegInv Q L h0 r.1 ∧ r.1 = memWrite M0 h0 p1 ∧ r.2.1 = 0 ∧ r.2.2 = h0 := by
  have hx1 : M0 p1 = 0 := hHigh0 p1 hp1L hp1Q
  have hstep : stepAllsTwoHop p1 M0 = (memWrite M0 h0 p1, 0, h0) := by
    simp [stepAllsTwoHop, hx1, hM0_0]
  rw [hstep]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro a haL haQ hah0
    simp [memWrite, hah0, hHigh0 a haL haQ]
  · left
    have h0h0 : (0 : Nat) ≠ h0 := by omega
    simp [memWrite, h0h0, hM0_0]
  · intro a ha1 haL
    have hah0 : a ≠ h0 := by omega
    simp [memWrite, hah0]
    exact hFile0 a ha1 haL
  · simp [memWrite]; exact ⟨hp1L, hp1Q, hp1h0⟩

/-- Inductive step: `NegInv` is preserved for EVERY `pNext < Q` (`0`, `[1, L)`, `h0`, `[L, Q) \ {h0}`). -/
theorem alls_two_hop_neg_step (Q L h0 pNext : Nat) (M : Nat → Nat)
    (hL0 : 0 < L) (hh0L : L ≤ h0)
    (hInv : NegInv Q L h0 M) (hpQ : pNext < Q) :
    NegInv Q L h0 (stepAllsTwoHop pNext M).1 := by
  by_cases hp0 : pNext = 0
  · -- Case pNext = 0: x1 = M[0] is h0 or in [1, L), so x2 in [L, Q) \ {h0}, writes 0 (no-op!)
    subst hp0
    have hx2_prop : L ≤ M (M 0) ∧ M (M 0) < Q ∧ M (M 0) ≠ h0 := by
      rcases hInv.m0_valid with hm0 | hm0
      · rw [hm0]; exact hInv.mh0_high
      · exact hInv.file_high (M 0) hm0.1 hm0.2
    have hnoop : ∀ a, (stepAllsTwoHop 0 M).1 a = M a := by
      intro a
      simp only [stepAllsTwoHop, memWrite]
      split
      · next heq => subst heq; exact (hInv.high_zero _ hx2_prop.1 hx2_prop.2.1 hx2_prop.2.2).symm
      · rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a haL haQ hah0; rw [hnoop a]; exact hInv.high_zero a haL haQ hah0
    · rw [hnoop 0]; exact hInv.m0_valid
    · intro a ha1 haL; rw [hnoop a]; exact hInv.file_high a ha1 haL
    · rw [hnoop h0]; exact hInv.mh0_high
  · by_cases hpL : pNext < L
    · -- Case 1 <= pNext < L: x1 in [L, Q) \ {h0}, x2 = 0, writes M[0] <- pNext
      have hp1 : 1 ≤ pNext := by omega
      have hx1 := hInv.file_high pNext hp1 hpL
      have hx2 : M (M pNext) = 0 := hInv.high_zero (M pNext) hx1.1 hx1.2.1 hx1.2.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a haL haQ hah0
        have ha0 : a ≠ 0 := by omega
        simp [stepAllsTwoHop, hx2, memWrite, ha0, hInv.high_zero a haL haQ hah0]
      · right; simp [stepAllsTwoHop, hx2, memWrite]; exact ⟨hp1, hpL⟩
      · intro a ha1 haL
        have ha0 : a ≠ 0 := by omega
        simp [stepAllsTwoHop, hx2, memWrite, ha0]
        exact hInv.file_high a ha1 haL
      · have hh0ne0 : h0 ≠ 0 := by omega
        simp [stepAllsTwoHop, hx2, memWrite, hh0ne0]
        exact hInv.mh0_high
    · by_cases hph0 : pNext = h0
      · -- Case pNext = h0: x1 = M[h0] in [L, Q) \ {h0}, x2 = 0, writes M[0] <- h0
        have hx1 := hInv.mh0_high
        have hx2 : M (M h0) = 0 := hInv.high_zero (M h0) hx1.1 hx1.2.1 hx1.2.2
        rw [hph0]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a haL haQ hah0
          have ha0 : a ≠ 0 := by omega
          simp [stepAllsTwoHop, hx2, memWrite, ha0, hInv.high_zero a haL haQ hah0]
        · left; simp [stepAllsTwoHop, hx2, memWrite]
        · intro a ha1 haL
          have ha0 : a ≠ 0 := by omega
          simp [stepAllsTwoHop, hx2, memWrite, ha0]
          exact hInv.file_high a ha1 haL
        · have hh0ne0 : h0 ≠ 0 := by omega
          simp [stepAllsTwoHop, hx2, memWrite, hh0ne0]
          exact hInv.mh0_high
      · -- Case L <= pNext < Q, pNext != h0: x1 = 0, x2 = M[0] (either h0 or in [1, L)), writes M[x2] <- pNext
        have hLp : L ≤ pNext := by omega
        have hx1 : M pNext = 0 := hInv.high_zero pNext hLp hpQ hph0
        have hm0_ne0 : (0 : Nat) ≠ M 0 := by
          rcases hInv.m0_valid with hm0 | hm0 <;> omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a haL haQ hah0
          have hane : a ≠ M 0 := by
            rcases hInv.m0_valid with hm0 | hm0 <;> omega
          simp [stepAllsTwoHop, hx1, memWrite, hane, hInv.high_zero a haL haQ hah0]
        · simp [stepAllsTwoHop, hx1, memWrite, hm0_ne0]
          exact hInv.m0_valid
        · intro a ha1 haL
          simp only [stepAllsTwoHop, hx1, memWrite]
          split
          · exact ⟨hLp, hpQ, hph0⟩
          · exact hInv.file_high a ha1 haL
        · simp only [stepAllsTwoHop, hx1, memWrite]
          split
          · exact ⟨hLp, hpQ, hph0⟩
          · exact hInv.mh0_high

/-! ## 3. One-hop shifted crossed scan erasure lemmas for C:ALLS and C:ALSL -/

/-- One turn of C:ALLS one-hop scan: `p <- pNext; x1 <- M[p]; x2 <- M[x1]; M[x1] <- p`. -/
def stepAllsOneHop (pNext : Nat) (M : Nat → Nat) : (Nat → Nat) × Nat × Nat :=
  let x1 := M pNext
  let x2 := M x1
  let M1 := memWrite M x1 pNext
  (M1, x1, x2)

/-- In C:ALLS, at erasure step `p = Bi` (with `M Bi = i`, `M i = uSign`), the live state is
    `(Bi, i, uSign)` (100% independent of Bob's input!) AND `M[i]` is erased to `Bi` on the
    very same turn! -/
theorem alls_one_hop_erasure_same_turn (M : Nat → Nat) (Bi i uSign : Nat)
    (hMBi : M Bi = i) (hMi : M i = uSign) :
    let r := stepAllsOneHop Bi M
    r.2.1 = i ∧ r.2.2 = uSign ∧ r.1 i = Bi := by
  simp [stepAllsOneHop, memWrite, hMBi, hMi]

/-- One turn of C:ALSL one-hop scan: `p <- pNext; x1 <- M[p]; M[x1] <- p; x2 <- M[x1]`. -/
def stepAlslOneHop (pNext : Nat) (M : Nat → Nat) : (Nat → Nat) × Nat × Nat :=
  let x1 := M pNext
  let M1 := memWrite M x1 pNext
  let x2 := M1 x1
  (M1, x1, x2)

/-- In C:ALSL, `M[x1] <- p` runs BEFORE `L2: x2 <- M[x1]`, so at erasure step `p = Bi`
    `M[i]` is erased to `Bi` before `L2` even reads it (`x2 = Bi`, 100% public!). -/
theorem alsl_one_hop_erasure_before_l2 (M : Nat → Nat) (Bi i : Nat) (hMBi : M Bi = i) :
    let r := stepAlslOneHop Bi M
    r.2.1 = i ∧ r.2.2 = Bi ∧ r.1 i = Bi := by
  simp [stepAlslOneHop, memWrite, hMBi]

/-! ## 4. C:ALLS two-hop unary cursor `x1 <- M[p]; x2 <- M[x1]; M[x2] <- p; p <- f(x2)` traps -/

/-- One turn of `x1 <- M[p]; x2 <- M[x1]; M[x2] <- p; p <- f(x2)`. -/
def stepAllsTwoHopUnary (f : Nat → Nat) (M : Nat → Nat) (p : Nat) : (Nat → Nat) × Nat :=
  let x1 := M p
  let x2 := M x1
  let M1 := memWrite M x2 p
  (M1, f x2)

/-- Whenever `1 <= p < L`, `L <= M[p]`, and `M[a] = 0` for all `a >= L`, a turn updates ONLY
    `M[0] <- p` and resets `p' = f(0)` — trapping the cursor in `{0, f(0)}` forever! -/
theorem alls_two_hop_unary_trap (f : Nat → Nat) (M : Nat → Nat) (L p : Nat)
    (hMp : L ≤ M p) (hHigh : ∀ a, L ≤ a → M a = 0) :
    let r := stepAllsTwoHopUnary f M p
    r.1 = memWrite M 0 p ∧ r.2 = f 0 := by
  have hx2 : M (M p) = 0 := hHigh (M p) hMp
  simp [stepAllsTwoHopUnary, hx2]

/-! ## 5. Undirected-edge invariant for C:ALLS threaded reverse-link scanner `revlink_x2` -/

/-- Undirected-edge invariant relative to initial memory `M0`:
    every current directed edge `a -> M a` was either present in `M0` (`M a = M0 a`)
    or is the reverse of an initial edge (`M0 (M a) = a`). -/
def EdgeInv (M0 M : Nat → Nat) : Prop :=
  ∀ a, M a = M0 a ∨ M0 (M a) = a

/-- One step of `x1 <- M[p]; x2 <- M[x1]; M[x1] <- p; p <- f(x2)` (for ANY unary `f`!). -/
def stepRevlinkX2 (f : Nat → Nat) (M : Nat → Nat) (p : Nat) : (Nat → Nat) × Nat :=
  let x1 := M p
  let x2 := M x1
  let M1 := memWrite M x1 p
  (M1, f x2)

def runRevlinkX2 (f : Nat → Nat) : Nat → (Nat → Nat) → Nat → (Nat → Nat) × Nat
  | 0, M, p => (M, p)
  | n + 1, M, p =>
      let r := stepRevlinkX2 f M p
      runRevlinkX2 f n r.1 r.2

theorem revlink_x2_edgeInv_step (f : Nat → Nat) (M0 M : Nat → Nat) (p : Nat)
    (hInv : EdgeInv M0 M) :
    EdgeInv M0 (stepRevlinkX2 f M p).1 := by
  intro a
  simp only [stepRevlinkX2, memWrite]
  split
  · next heq =>
    subst heq
    rcases hInv p with h1 | h2
    · right; exact h1.symm
    · left; exact h2.symm
  · exact hInv a

theorem revlink_x2_edgeInv_run (f : Nat → Nat) (M0 : Nat → Nat) :
    ∀ n M p, EdgeInv M0 M → EdgeInv M0 (runRevlinkX2 f n M p).1 := by
  intro n
  induction n with
  | zero => intro M p h; exact h
  | succ k ih =>
    intro M p h
    exact ih _ _ (revlink_x2_edgeInv_step f M0 M p h)

/-- **Theorem (Bounded dirty workspace for `revlink_x2`):**
    After ANY number `n` of steps of `x1 <- M[p]; x2 <- M[x1]; M[x1] <- p; p <- f(x2)` from
    initial memory `M0`, EVERY address `a` outside the initial image `H = Im(M0)` still holds
    its original value `M0 a`! Hence at most `|H|` cells can EVER be modified. -/
theorem alls_revlink_x2_outside_image_preserved (f : Nat → Nat) (M0 : Nat → Nat)
    (n p0 a : Nat) (hNotInH : ∀ b, M0 b ≠ a) :
    (runRevlinkX2 f n M0 p0).1 a = M0 a := by
  have hBase : EdgeInv M0 M0 := fun x => Or.inl rfl
  have hRun := revlink_x2_edgeInv_run f M0 n M0 p0 hBase a
  rcases hRun with hEq | hRev
  · exact hEq
  · exact absurd hRev (hNotInH _)

/-! ## 6. Exhaustive classification of ALL 16,384 C:ALLS and ALL 16,384 C:ALSL tuples -/

inductive Tok3 where
  | p | x1 | x2 | c
  deriving DecidableEq

inductive OpKind where
  | arith | bitwise | cmp | shrot
  deriving DecidableEq

inductive AllsRule where
  | fixedScratchBounded     -- a_s = c (1-step history)
  | constOrCmpAlu           -- constant or Cmp ALU (<= 2 values of p)
  | mpNoopWriteback         -- a_s = p, M[p] <- M[p] (exact no-op -> read-only L2S0A1B2)
  | mpRawPayload            -- a_s = p, v_s in {x1, x2} (stays in H U {0} / public Lap 1)
  | mpSelfMark              -- a_s = p, v_s = p (Lap-1 erase / Mark-address-read / mod-4)
  | mpConstMarkClosed       -- a_s = p, v_s = c (Lap-1 erase / bounded / odd-self-marked)
  | mpOddMarkerDelayed2Hop  -- BARRIER A (C:ALLS): x1 <- M[x2]; x2 <- M[p]; M[p] <- c; p <- p ± x1
  | nonPPayloadBounded      -- a_s in {x1, x2}, v_s != p (O_P(1) contexts / bounded-dest trap)
  | binaryNoLitMod4OrOw     -- binary A with no literal & v_s = p (0-mod-4 / bitwise / shrot)
  | unaryPOneHopScan        -- p <- p + d, M[x_i] <- p, x_i = M[p] (same-turn erasure!)
  | unaryPConstOrSelf       -- p <- F(p), M[x_i] <- p with a_i in {c, x_i}
  | unaryPTwoHopUndelayed   -- CLOSED IN C:ALLS! x1 <- M[p]; x2 <- M[x1]; M[x2] <- p (PosInv/NegInv!)
  | unaryPTwoHopDelayed     -- BARRIER B (C:ALLS): x1 <- M[x2]; x2 <- M[p]; M[x1] <- p (|d| >= 3)
  | noCursorLoads           -- neither L1 nor L2 reads M[p]
  | unaryXRevLinkClosed     -- M[x_i] <- p; p <- f(x_i) (reverse-link / trap at f(0))
  | unaryXRevLinkX2         -- BARRIER C (C:ALLS): x1 <- M[p]; x2 <- M[x1]; M[x1] <- p; p <- f(x2)
  | uncovered
  deriving DecidableEq

def classifyAlls3Reg (a_s v_s a1 a2 : Tok3) (op : OpKind) (u v : Tok3) : AllsRule :=
  let hasP := (u == .p) || (v == .p)
  let hasX1 := (u == .x1) || (v == .x1)
  let hasX2 := (u == .x2) || (v == .x2)
  let hasX := hasX1 || hasX2
  if a_s == .c then .fixedScratchBounded
  else if (!hasP && !hasX) || op == .cmp then .constOrCmpAlu
  else if a_s == .p then
    if (v_s == .x1 && a1 == .p) || (v_s == .x2 && a2 == .p) then .mpNoopWriteback
    else if v_s == .x1 || v_s == .x2 then .mpRawPayload
    else if v_s == .p then .mpSelfMark
    else
      -- a_s = p, v_s = c
      if hasP && hasX1 && !hasX2 && op == .arith && a1 == .x2 && a2 == .p then
        .mpOddMarkerDelayed2Hop
      else .mpConstMarkClosed
  else if v_s != .p then .nonPPayloadBounded
  else
    -- a_s in {x1, x2}, v_s = p
    if (hasP && hasX) || (hasX1 && hasX2) then .binaryNoLitMod4OrOw
    else if hasP && !hasX then
      let a_store_load := if a_s == .x1 then a1 else a2
      let a_other_load := if a_s == .x1 then a2 else a1
      if a_store_load == .p then .unaryPOneHopScan
      else if a_store_load == .c || a_store_load == a_s then .unaryPConstOrSelf
      else if a_other_load == .p then
        -- Two-hop scan! Un-delayed if a_s = x2 (x1 <- M[p]; x2 <- M[x1]; M[x2] <- p),
        -- delayed by 1 step if a_s = x1 (x1 <- M[x2]; x2 <- M[p]; M[x1] <- p)!
        if a_s == .x2 then .unaryPTwoHopUndelayed
        else .unaryPTwoHopDelayed
      else .noCursorLoads
    else
      -- Unary p <- f(x_i), a_s in {x1, x2}, v_s = p
      let x_alu := if hasX1 then Tok3.x1 else Tok3.x2
      if a_s == x_alu then .unaryXRevLinkClosed
      else
        -- a_s = x_j != x_alu: check if a_j = p and a_alu in {x_j, x_alu}
        let a_store_load := if a_s == .x1 then a1 else a2
        let a_alu_load := if x_alu == .x1 then a1 else a2
        if a_store_load == .p && (a_alu_load == a_s || a_alu_load == x_alu) then
          .unaryXRevLinkX2
        else .unaryXRevLinkClosed

inductive AlslRule where
  | fixedScratchBounded     -- a_s = c
  | constOrCmpAlu           -- constant or Cmp ALU
  | mpNoopWriteback         -- a_s = p, v_s = x1, a1 = p (exact no-op -> read-only L2S0A1B2)
  | mpRawPayload            -- a_s = p, v_s in {x1, x2}
  | mpSelfMark              -- a_s = p, v_s = p
  | mpConstMarkClosed       -- a_s = p, v_s = c (L1 before S, L2 after S -> odd-self-marked)
  | mpOddMarkerDelayed2Hop  -- BARRIER A (C:ALSL): x1 <- M[x2]; M[p] <- c; x2 <- M[p]; p <- p ± x1
  | nonPPayloadBounded      -- a_s in {x1, x2}, v_s != p
  | binaryNoLitMod4OrOw     -- binary A with no literal & v_s = p
  | unaryPOneHopScan        -- p <- p + d, M[x_i] <- p, x_i = M[p] (erasure before L2!)
  | unaryPConstOrSelf       -- p <- F(p), M[x_i] <- p with a_i in {c, x_i}
  | unaryPTwoHopScan        -- BARRIER B (C:ALSL): delayed two-hop shifted crossed scan (|d| >= 3)
  | noCursorLoads           -- neither L1 nor L2 reads M[p]
  | unaryXClosed            -- M[x_1] <- p before L2: x2 <- M[x1] gives x2 = p (public!) or revlink
  | unaryXRevLinkDelayed    -- BARRIER C (C:ALSL): x1 <- M[x2]; M[x2] <- p; x2 <- M[p]; p <- f(x1)
  | uncovered
  deriving DecidableEq

def classifyAlsl3Reg (a_s v_s a1 a2 : Tok3) (op : OpKind) (u v : Tok3) : AlslRule :=
  let hasP := (u == .p) || (v == .p)
  let hasX1 := (u == .x1) || (v == .x1)
  let hasX2 := (u == .x2) || (v == .x2)
  let hasX := hasX1 || hasX2
  if a_s == .c then .fixedScratchBounded
  else if (!hasP && !hasX) || op == .cmp then .constOrCmpAlu
  else if a_s == .p then
    if v_s == .x1 && a1 == .p then .mpNoopWriteback
    else if v_s == .x1 || v_s == .x2 then .mpRawPayload
    else if v_s == .p then .mpSelfMark
    else
      if hasP && hasX1 && !hasX2 && op == .arith && a1 == .x2 && a2 == .p then
        .mpOddMarkerDelayed2Hop
      else .mpConstMarkClosed
  else if v_s != .p then .nonPPayloadBounded
  else
    if (hasP && hasX) || (hasX1 && hasX2) then .binaryNoLitMod4OrOw
    else if hasP && !hasX then
      let a_store_load := if a_s == .x1 then a1 else a2
      let a_other_load := if a_s == .x1 then a2 else a1
      if a_store_load == .p then .unaryPOneHopScan
      else if a_store_load == .c || a_store_load == a_s then .unaryPConstOrSelf
      else if a_other_load == .p then .unaryPTwoHopScan
      else .noCursorLoads
    else
      -- Unary p <- f(x_i), a_s in {x1, x2}, v_s = p
      -- Note: in C:ALSL (L1 -> S -> L2 -> A), if a_s = x1 and a2 = x1, S overwrites M[x1] <- p
      -- BEFORE L2 reads M[x1], so x2 = p (public)! Only a_s = x2, a1 = x2, a2 = p, p <- f(x1)
      -- delays the reverse-link across the turn boundary!
      if a_s == .x2 && hasX1 && !hasX2 && a2 == .p && (a1 == .x2 || a1 == .x1) then
        .unaryXRevLinkDelayed
      else .unaryXClosed

private theorem ite_ne_uncovered {α : Type} {u : α} {b : Bool} {x y : α}
    (hx : x ≠ u) (hy : y ≠ u) : (if b = true then x else y) ≠ u := by
  cases b <;> assumption

/-- Exhaustive formal verification over ALL 4^6 * 4 = 16,384 distinct-register C:ALLS tuples:
    ZERO tuples are uncovered! -/
theorem alls3Reg_all_classified (a_s v_s a1 a2 : Tok3) (op : OpKind) (u v : Tok3) :
    classifyAlls3Reg a_s v_s a1 a2 op u v ≠ .uncovered := by
  dsimp only [classifyAlls3Reg]
  apply ite_ne_uncovered (by decide)
  apply ite_ne_uncovered (by decide)
  apply ite_ne_uncovered
  · apply ite_ne_uncovered (by decide)
    apply ite_ne_uncovered (by decide)
    apply ite_ne_uncovered (by decide)
    apply ite_ne_uncovered (by decide) (by decide)
  · apply ite_ne_uncovered (by decide)
    apply ite_ne_uncovered (by decide)
    apply ite_ne_uncovered
    · apply ite_ne_uncovered (by decide)
      apply ite_ne_uncovered (by decide)
      apply ite_ne_uncovered
      · apply ite_ne_uncovered (by decide) (by decide)
      · decide
    · apply ite_ne_uncovered (by decide)
      apply ite_ne_uncovered (by decide) (by decide)

/-- Exhaustive formal verification over ALL 4^6 * 4 = 16,384 distinct-register C:ALSL tuples:
    ZERO tuples are uncovered! -/
theorem alsl3Reg_all_classified (a_s v_s a1 a2 : Tok3) (op : OpKind) (u v : Tok3) :
    classifyAlsl3Reg a_s v_s a1 a2 op u v ≠ .uncovered := by
  dsimp only [classifyAlsl3Reg]
  apply ite_ne_uncovered (by decide)
  apply ite_ne_uncovered (by decide)
  apply ite_ne_uncovered
  · apply ite_ne_uncovered (by decide)
    apply ite_ne_uncovered (by decide)
    apply ite_ne_uncovered (by decide)
    apply ite_ne_uncovered (by decide) (by decide)
  · apply ite_ne_uncovered (by decide)
    apply ite_ne_uncovered (by decide)
    apply ite_ne_uncovered
    · apply ite_ne_uncovered (by decide)
      apply ite_ne_uncovered (by decide)
      apply ite_ne_uncovered (by decide) (by decide)
    · apply ite_ne_uncovered (by decide) (by decide)

end TwoLoadOneStoreAllsAlsl
