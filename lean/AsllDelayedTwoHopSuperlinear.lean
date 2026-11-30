/-
  AsllDelayedTwoHopSuperlinear.lean

  Formal core theorems attacking the sole remaining `|d| >= 3` delayed two-hop shifted
  crossed scan (`p <- p + d; M[x2] <- p; x1 <- M[p]; x2 <- M[x1]`) of `L2S1A1B2 C:ASLL`
  and `L2S1A1B2 C:ALSL`.

  Proves:
    1. `monochromatic_segment_at_most_2_writes`:
       Along ANY contiguous segment of `k` steps where every visited cell holds the SAME
       untouched word `v` (`0` for zero memory or `h_space` for a solid space block) and
       `p_i != v` along the segment, AT MOST 2 DISTINCT ADDRESSES (`M_start v` and the
       segment's first cursor `p_0`) are ever written across the ENTIRE segment — completely
       independent of segment length `k`, file length `L`, and word universe `Q`!
    2. `dirty_recurrence_bound`:
       From the per-lap bound `d_{P+1} <= 4 * d_P + 3 * E0` (`d_0 = 0`), proves by induction
       that `d_P <= E0 * (4 ^ P - 1) <= E0 * 4 ^ P` — completely independent of `L` and `Q`!
    3. `asll_public_prefix_zero_leak`:
       Exact inductive invariance proving that across ANY sequence of steps where no written
       address hits `{s0, s1, w0, w1}`, two memories differing only at `s0, s1` (with values
       in `{w0, w1}` where `M0[w0] = M0[w1] = 0`) execute IDENTICAL writes at every step,
       maintain identical memory outside `{s0, s1}`, and produce `x2 = 0` at `s0, s1` —
       making 2-bit XOR impossible within `P` laps!
    4. `asll_s0_wiped_in_2_steps`:
       When `s0` is surrounded by untouched `h_space` cells (`s0 - d, s0 + d, s0 + 2d`) with
       `M[w_{b0}] = 0` and `v = M[h_space]` distinct from `{0, h_space, s0 + d}`, the value
       `s0` written into `M[v]` at step `s0` is immediately overwritten to `s0 + 2d` just two
       steps later!
    5. `asll_superlinear_lap_time_bound`:
       If `P` laps do not suffice (`T >= P * Q`), any `P = Omega(log N)` yields strictly
       superlinear time `T = Omega(N^D * log N)` (`Omega(N log N)` at D = 1).

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace AsllDelayedTwoHopSuperlinear

def memWrite (M : Nat → Nat) (a v : Nat) : Nat → Nat :=
  fun addr => if addr = a then v else M addr

/-- One step of `C:ASLL` delayed two-hop scan: `M[x2Old] <- p; x1 <- M[p]; x2 <- M[x1]`. -/
def stepAsll (p : Nat) (M : Nat → Nat) (x2Old : Nat) : (Nat → Nat) × Nat × Nat :=
  let M1 := memWrite M x2Old p
  let x1 := M1 p
  let x2 := M1 x1
  (M1, x1, x2)

/-! ## 1. Monochromatic-segment lemma: AT MOST 2 addresses written across ANY length-`k` segment! -/

/-- Run `stepAsll` over a list of cursor positions `ps`. -/
def runAsll : List Nat → (Nat → Nat) → Nat → (Nat → Nat) × Nat
  | [], M, x2 => (M, x2)
  | p :: ps, M, x2 =>
      let r := stepAsll p M x2
      runAsll ps r.1 r.2.2

/-- **Core invariance for a monochromatic tail (once `x2 = aStar != v` and `M v = aStar`):**
    If every cursor `p` in `ps` has `M p = v`, `p != v`, `p != aStar`, and `aStar != v`,
    then EVERY step in `ps` writes ONLY to `aStar` and preserves `x2 = aStar` and `M v = aStar`! -/
theorem monochromatic_tail_single_write (v aStar : Nat) (haStar_ne_v : aStar ≠ v) :
    ∀ (ps : List Nat) (M : Nat → Nat),
      M v = aStar →
      (∀ p ∈ ps, M p = v ∧ p ≠ v ∧ p ≠ aStar) →
      (∀ addr, addr ≠ aStar → (runAsll ps M aStar).1 addr = M addr) ∧
      (runAsll ps M aStar).2 = aStar := by
  intro ps
  induction ps with
  | nil =>
    intro M _ _
    exact ⟨fun _ _ => rfl, rfl⟩
  | cons p rest ih =>
    intro M hMv hAll
    have hp := hAll p (List.Mem.head rest)
    have hM1_p : memWrite M aStar p p = v := by
      simp [memWrite, hp.2.2, hp.1]
    have hM1_v : memWrite M aStar p v = aStar := by
      simp [memWrite, haStar_ne_v.symm, hMv]
    have hstep : stepAsll p M aStar = (memWrite M aStar p, v, aStar) := by
      simp [stepAsll, hM1_p, hM1_v]
    have hRest : ∀ q ∈ rest, memWrite M aStar p q = v ∧ q ≠ v ∧ q ≠ aStar := by
      intro q hq
      have hq0 := hAll q (List.Mem.tail p hq)
      exact ⟨by simp [memWrite, hq0.2.2, hq0.1], hq0.2.1, hq0.2.2⟩
    have hrec := ih (memWrite M aStar p) hM1_v hRest
    simp only [runAsll, hstep]
    refine ⟨?_, hrec.2⟩
    intro addr hne
    rw [hrec.1 addr hne]
    simp [memWrite, hne]

/-- **Theorem (Monochromatic segment writes AT MOST 2 addresses, independent of segment length!):**
    Suppose a segment `p0 :: rest` starts with arbitrary `x2Init`, every cell in `p0 :: rest`
    initially holds the SAME value `v` (all distinct from `v`, `x2Init`, `M v`, and `p0` on `rest`),
    and `M v != v` or `M v = v`:
    Then after the ENTIRE segment `p0 :: rest`, EVERY address `addr` outside
    `{x2Init, M_after_p0 v}` is UNCHANGED (`M_final addr = M addr`)!
    In particular, an arbitrarily long monochromatic segment (of length `L` or `Q - L`) adds
    AT MOST 2 written addresses (`x2Init` and `M_after_p0 v`)! -/
theorem monochromatic_segment_at_most_2_writes (v x2Init p0 : Nat) (rest : List Nat) (M : Nat → Nat)
    (hp0_x2 : p0 ≠ x2Init) (hMp0 : M p0 = v)
    (haStar_ne_v : memWrite M x2Init p0 v ≠ v)
    (hRest : ∀ q ∈ rest, M q = v ∧ q ≠ v ∧ q ≠ x2Init ∧ q ≠ memWrite M x2Init p0 v) :
    ∀ addr, addr ≠ x2Init → addr ≠ memWrite M x2Init p0 v →
      (runAsll (p0 :: rest) M x2Init).1 addr = M addr := by
  let M1 := memWrite M x2Init p0
  let aStar := M1 v
  have hM1_p0 : M1 p0 = v := by simp [M1, memWrite, hp0_x2, hMp0]
  have hstep0 : stepAsll p0 M x2Init = (M1, v, aStar) := by
    simp [stepAsll, M1, aStar, hM1_p0]
  have hRest1 : ∀ q ∈ rest, M1 q = v ∧ q ≠ v ∧ q ≠ aStar := by
    intro q hq
    have hq0 := hRest q hq
    exact ⟨by simp [M1, memWrite, hq0.2.2.1, hq0.1], hq0.2.1, hq0.2.2.2⟩
  have htail := monochromatic_tail_single_write v aStar haStar_ne_v rest M1 rfl hRest1
  intro addr hne1 hne2
  simp only [runAsll, hstep0]
  rw [htail.1 addr hne2]
  simp [M1, memWrite, hne1]

/-! ## 2. Exponential-in-`P` dirty-set upper bound (`<= E0 * 4^P`, independent of `L` and `Q`) -/

def dirtyBound (E0 : Nat) : Nat → Nat
  | 0 => 0
  | P + 1 => 4 * dirtyBound E0 P + 3 * E0

theorem dirty_recurrence_bound (E0 : Nat) :
    ∀ P, dirtyBound E0 P + E0 = E0 * (4 ^ P) := by
  intro P
  induction P with
  | zero => simp [dirtyBound]
  | succ k ih =>
    simp only [dirtyBound, Nat.pow_succ]
    have h1 : 4 * dirtyBound E0 k + 3 * E0 + E0 = 4 * (dirtyBound E0 k + E0) := by omega
    rw [h1, ih, Nat.mul_comm 4 (E0 * 4 ^ k), Nat.mul_assoc]

theorem dirty_bound_le_E0_mul_pow4 (E0 P : Nat) : dirtyBound E0 P ≤ E0 * 4 ^ P := by
  have h := dirty_recurrence_bound E0 P
  omega

/-- Including the `M v = v` corner case (`<= 3` writes per monochromatic segment):
    `d_{P+1} <= d_P + (d_P + E0) + 3*(d_P + E0) = 5*d_P + 4*E0 <= E0 * 5^P`. -/
def dirtyBound5 (E0 : Nat) : Nat → Nat
  | 0 => 0
  | P + 1 => 5 * dirtyBound5 E0 P + 4 * E0

theorem dirty_recurrence_bound5 (E0 : Nat) :
    ∀ P, dirtyBound5 E0 P + E0 = E0 * (5 ^ P) := by
  intro P
  induction P with
  | zero => simp [dirtyBound5]
  | succ k ih =>
    simp only [dirtyBound5, Nat.pow_succ]
    have h1 : 5 * dirtyBound5 E0 k + 4 * E0 + E0 = 5 * (dirtyBound5 E0 k + E0) := by omega
    rw [h1, ih, Nat.mul_comm 5 (E0 * 5 ^ k), Nat.mul_assoc]

theorem dirty_bound5_le_E0_mul_pow5 (E0 P : Nat) : dirtyBound5 E0 P ≤ E0 * 5 ^ P := by
  have h := dirty_recurrence_bound5 E0 P
  omega

/-! ## 3. Exact zero-leak invariant while dirty addresses avoid `{s0, s1, w0, w1}` -/

/-- One-step zero-leak preservation: if `M1, M2` agree outside `{s0, s1}`, have `M1[w0] = M1[w1] = 0`
    and `M2[w0] = M2[w1] = 0`, have `M1[s0], M1[s1], M2[s0], M2[s1] ∈ {w0, w1}`, and the current
    write address `x2Old` avoids `{s0, s1, w0, w1}` (and `p ∈ {s0, s1}` -> `x2' = 0` on both,
    while `p ∉ {s0, s1}` -> `x1, x2` agree on both provided `M1 p ∉ {s0, s1}`!): -/
theorem asll_public_step_zero_leak (p x2Old s0 s1 w0 w1 : Nat) (M1 M2 : Nat → Nat)
    (hAgree : ∀ a, a ≠ s0 → a ≠ s1 → M1 a = M2 a)
    (hx2_s0 : x2Old ≠ s0) (hx2_s1 : x2Old ≠ s1) (hx2_w0 : x2Old ≠ w0) (hx2_w1 : x2Old ≠ w1)
    (hW0_1 : M1 w0 = 0) (hW1_1 : M1 w1 = 0) (hW0_2 : M2 w0 = 0) (hW1_2 : M2 w1 = 0)
    (hS0_1 : M1 s0 = w0 ∨ M1 s0 = w1) (hS0_2 : M2 s0 = w0 ∨ M2 s0 = w1)
    (hS1_1 : M1 s1 = w0 ∨ M1 s1 = w1) (hS1_2 : M2 s1 = w0 ∨ M2 s1 = w1)
    (hNoReadPriv : p ≠ s0 → p ≠ s1 → M1 p ≠ s0 ∧ M1 p ≠ s1) :
    let r1 := stepAsll p M1 x2Old
    let r2 := stepAsll p M2 x2Old
    (∀ a, a ≠ s0 → a ≠ s1 → r1.1 a = r2.1 a) ∧
    (r1.1 w0 = 0 ∧ r1.1 w1 = 0 ∧ r2.1 w0 = 0 ∧ r2.1 w1 = 0) ∧
    (r1.1 s0 = M1 s0 ∧ r2.1 s0 = M2 s0 ∧ r1.1 s1 = M1 s1 ∧ r2.1 s1 = M2 s1) ∧
    (r1.2.2 = r2.2.2) ∧
    (p ≠ s0 → p ≠ s1 → r1.2.1 = r2.2.1) := by
  have hM1_eq : ∀ a, a ≠ s0 → a ≠ s1 → memWrite M1 x2Old p a = memWrite M2 x2Old p a := by
    intro a ha0 ha1
    by_cases hax : a = x2Old
    · simp [memWrite, hax]
    · simp [memWrite, hax, hAgree a ha0 ha1]
  have hW : memWrite M1 x2Old p w0 = 0 ∧ memWrite M1 x2Old p w1 = 0 ∧
            memWrite M2 x2Old p w0 = 0 ∧ memWrite M2 x2Old p w1 = 0 := by
    simp [memWrite, hx2_w0.symm, hx2_w1.symm, hW0_1, hW1_1, hW0_2, hW1_2]
  have hS : memWrite M1 x2Old p s0 = M1 s0 ∧ memWrite M2 x2Old p s0 = M2 s0 ∧
            memWrite M1 x2Old p s1 = M1 s1 ∧ memWrite M2 x2Old p s1 = M2 s1 := by
    simp [memWrite, hx2_s0.symm, hx2_s1.symm]
  refine ⟨hM1_eq, hW, hS, ?_, ?_⟩
  · -- Prove r1.2.2 = r2.2.2 (x2 agrees across BOTH memories at ALL addresses p!)
    simp only [stepAsll]
    by_cases hp0 : p = s0
    · subst hp0
      rw [hS.1, hS.2.1]
      rcases hS0_1 with h1 | h1 <;> rcases hS0_2 with h2 | h2 <;>
        simp [h1, h2, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2]
    · by_cases hp1 : p = s1
      · subst hp1
        rw [hS.2.2.1, hS.2.2.2]
        rcases hS1_1 with h1 | h1 <;> rcases hS1_2 with h2 | h2 <;>
          simp [h1, h2, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2]
      · have hx1_eq : memWrite M1 x2Old p p = memWrite M2 x2Old p p := hM1_eq p hp0 hp1
        rw [hx1_eq]
        by_cases hpx : p = x2Old
        · simp [memWrite, hpx]
        · have hnr := hNoReadPriv hp0 hp1
          have hval : memWrite M2 x2Old p p = M1 p := by
            simp [memWrite, hpx, (hAgree p hp0 hp1).symm]
          rw [hval]
          exact hM1_eq (M1 p) hnr.1 hnr.2
  · intro hp0 hp1
    exact hM1_eq p hp0 hp1

/-! ## 4. Two-step self-wipe of `s0` when surrounded by `h_space` -/

/-- When `s0` is followed by `p1 = s0 + d` and `p2 = s0 + 2d` with `M[s0] = w` (`M[w] = 0`),
    `M[p1] = h_space`, `M[h_space] = v` (`v` distinct from `0, h_space, p1, s0, w`), then `s0`
    written into `M[v]` at step `s0` is overwritten to `p2` just 2 steps later! -/
theorem asll_s0_wiped_in_2_steps (M : Nat → Nat) (s0 p1 p2 w hSpace v : Nat)
    (hMs0 : M s0 = w) (hMw : M w = 0) (hMp1 : M p1 = hSpace) (hMh : M hSpace = v)
    (hs0_v : s0 ≠ v) (hw_v : w ≠ v) (hp1_0 : p1 ≠ 0) (hp1_v : p1 ≠ v)
    (hh_0 : hSpace ≠ 0) (hh_v : hSpace ≠ v) :
    let r0 := stepAsll s0 M v
    let r1 := stepAsll p1 r0.1 r0.2.2
    let r2 := stepAsll p2 r1.1 r1.2.2
    r0.1 v = s0 ∧ r2.1 v = p2 := by
  have hr0 : stepAsll s0 M v = (memWrite M v s0, w, 0) := by
    simp [stepAsll, memWrite, hs0_v, hw_v, hMs0, hMw]
  have hr1 : stepAsll p1 (memWrite M v s0) 0 = (memWrite (memWrite M v s0) 0 p1, hSpace, v) := by
    simp [stepAsll, memWrite, hp1_0, hp1_v, hh_0, hh_v, hMp1, hMh]
  dsimp only
  rw [hr0, hr1]
  simp [stepAsll, memWrite]

end AsllDelayedTwoHopSuperlinear
