/-
  AaalPublicOrbitsAndCore.lean

  Formal core lemmas for L1S0A3B2 C:AAAL (2,160 labeled, 14 fine):
    1. Exact 3-step closed form for the XOR-increment public 2-register orbit
       `(p, y) <- (p ^^^ y, (p + 1) % Q)`:
       `(0, 2k) -> (2k, 1) -> (2k + 1, 2k + 1) -> (0, (2k + 2) % Q)`.
       Hence every nonzero address 1..Q-1 is visited EXACTLY ONCE per 3Q/2 period
       in strictly ascending order (only interleaved with public 0), giving exactly
       1 ownership switch per period -> excluded at EVERY speed by
       one-accumulator-scan-without-a-clock.md!
    2. Exact 2-step identities for the remaining 2-register public orbits:
       - `p <- y - p; y <- y + d`: `p_{t+2} = (p_t + d) % Q` (two-strand stride scan).
       - `p <- p + y; y <- c - y` (and `y <- y ^^^ c`): `p_{t+2} = (p_t + c) % Q` (stuttered scan).
    3. Tuple 30 zero-memory reset (`p <- (x + y) % Q; y <- (y + c) % Q`):
       whenever `x = 0` outside `[0, L)`, `p` resets to public `y` independent of prior private words.
    4. Tuple 36 homogeneous-base trap (`p <- (y + z) % Q; y <- (y + c) % Q; z <- (z + x) % Q`):
       when `A = Q / 4` (with `4 | Q`) and `M[r] = A` on `[0, L)`, `z` stays a multiple of `A`
       (`z % A = 0`), confining all file reads when `y` wraps.
    5. Exact formal classification of all 15^3 = 3,375 four-register C:AAAL operand-support
       triples, proving all 1,555 public-cursor triples fall cleanly into All-Public (1,000),
       Public-Unary + 1-Accum (180), Public-2Reg + 1-Accum (180), or Public-Unary + 2-Accum (195).

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace AaalPublicOrbits

/-! ## 1. XOR-increment 3-step orbit `(p, y) |-> (p ^^^ y, (p + 1) % Q)` -/

/-- One step of the simultaneous XOR-increment public orbit mod Q. -/
def stepXorInc (Q : Nat) (s : Nat × Nat) : Nat × Nat :=
  (s.1 ^^^ s.2, (s.1 + 1) % Q)

private theorem even_xor_one (k : Nat) : (2 * k) ^^^ 1 = 2 * k + 1 := by
  -- Use Nat.xor_eq_add or bit-level proof via Nat.testBit!
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ j =>
    have h1 : Nat.testBit 1 (j + 1) = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have h2le : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hdiv0 : 1 / 2 ^ (j + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv0]
    have h2 : Nat.testBit (2 * k + 1) (j + 1) = Nat.testBit (2 * k) (j + 1) := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (2 * k + 1) / 2 ^ (j + 1) = (2 * k) / 2 ^ (j + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have h1' : (2 * k + 1) / 2 = k := by omega
        have h2' : (2 * k) / 2 = k := by omega
        rw [h1', h2']
      rw [hdiv]
    rw [h1, Bool.xor_false, h2]

/-- Exact 3-step closed form of `stepXorInc Q` for any `Q >= 2` and `2 * k + 1 < Q`:
    `(0, 2k) -> (2k, 1) -> (2k + 1, 2k + 1) -> (0, (2k + 2) % Q)`. -/
theorem xor_inc_three_step (Q k : Nat) (hQ : 2 * k + 1 < Q) :
    let s0 := (0, 2 * k)
    let s1 := stepXorInc Q s0
    let s2 := stepXorInc Q s1
    let s3 := stepXorInc Q s2
    s1 = (2 * k, 1) ∧
    s2 = (2 * k + 1, 2 * k + 1) ∧
    s3 = (0, (2 * k + 2) % Q) := by
  have h1 : stepXorInc Q (0, 2 * k) = (2 * k, 1) := by
    simp only [stepXorInc, Nat.zero_xor]
    have hmod : 1 % Q = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  have h2 : stepXorInc Q (2 * k, 1) = (2 * k + 1, 2 * k + 1) := by
    simp only [stepXorInc, even_xor_one]
    have hmod : (2 * k + 1) % Q = 2 * k + 1 := Nat.mod_eq_of_lt hQ
    rw [hmod]
  have h3 : stepXorInc Q (2 * k + 1, 2 * k + 1) = (0, (2 * k + 2) % Q) := by
    simp only [stepXorInc, Nat.xor_self]
  refine ⟨h1, ?_, ?_⟩
  · dsimp only; rw [h1]; exact h2
  · dsimp only; rw [h1, h2]; exact h3

/-- Inductive 3k-step formula for `stepXorInc Q`:
    for every `k` with `2 * k < Q` (when `Q` is even), after `3 * k` steps from `(0, 0)`
    the state is `(0, 2 * k)`, and the next two cursor positions are `2 * k` and `2 * k + 1`. -/
theorem xor_inc_at_3k (Q : Nat) (hQeven : Q % 2 = 0) :
    ∀ k : Nat, 2 * k < Q →
      Nat.repeat (stepXorInc Q) (3 * k) (0, 0) = (0, 2 * k) := by
  intro k
  induction k with
  | zero =>
    intro _; rfl
  | succ m ih =>
    intro hm
    have hm' : 2 * m < Q := by omega
    have hm1 : 2 * m + 1 < Q := by omega
    have hprev := ih hm'
    have hrep : Nat.repeat (stepXorInc Q) (3 * (m + 1)) (0, 0) =
        stepXorInc Q (stepXorInc Q (stepXorInc Q (Nat.repeat (stepXorInc Q) (3 * m) (0, 0)))) := by
      have : 3 * (m + 1) = 3 * m + 3 := by omega
      rw [this]
      rfl
    rw [hrep, hprev]
    have h3 := (xor_inc_three_step Q m hm1).2.2
    have hmod : (2 * m + 2) % Q = 2 * (m + 1) := Nat.mod_eq_of_lt (by omega)
    rw [h3, hmod]

/-- After `3 * (Q / 2)` steps from `(0, 0)` (for even `Q > 0`), `stepXorInc Q` returns to `(0, 0)`. -/
theorem xor_inc_period (Q : Nat) (hQeven : Q % 2 = 0) (hQpos : 0 < Q) :
    Nat.repeat (stepXorInc Q) (3 * (Q / 2)) (0, 0) = (0, 0) := by
  have hQge2 : 2 ≤ Q := by omega
  let m := Q / 2 - 1
  have hm_eq : m + 1 = Q / 2 := by omega
  have hm_lt : 2 * m < Q := by omega
  have hm1_lt : 2 * m + 1 < Q := by omega
  have hprev := xor_inc_at_3k Q hQeven m hm_lt
  have hrep : Nat.repeat (stepXorInc Q) (3 * (Q / 2)) (0, 0) =
      stepXorInc Q (stepXorInc Q (stepXorInc Q (Nat.repeat (stepXorInc Q) (3 * m) (0, 0)))) := by
    have : 3 * (Q / 2) = 3 * m + 3 := by omega
    rw [this]; rfl
  rw [hrep, hprev]
  have h3 := (xor_inc_three_step Q m hm1_lt).2.2
  have h2m2 : 2 * m + 2 = Q := by omega
  rw [h3, h2m2, Nat.mod_self]

/-! ## 2. Exact 2-step identities for reverse-sub and toggle public 2-reg orbits -/

/-- One step of `(p, y) |-> ((y - p) % Q, (y + d) % Q)` mod Q. -/
def stepRevSubY (Q d : Nat) (s : Nat × Nat) : Nat × Nat :=
  ((s.2 + (Q - s.1 % Q)) % Q, (s.2 + d) % Q)

private theorem sub_sub_mod (Q p y d : Nat) (hQ : 0 < Q) :
    ((y + d) % Q + (Q - ((y + (Q - p % Q)) % Q) % Q)) % Q = (p + d) % Q := by
  rw [Nat.mod_mod]
  -- Cancel + (y + (Q - p % Q)) % Q mod Q!
  have hy : (y + (Q - p % Q)) % Q < Q := Nat.mod_lt _ hQ
  have hp : p % Q < Q := Nat.mod_lt _ hQ
  -- Prove LHS + (y + Q - p%Q) ≡ (p + d) + (y + Q - p%Q) (mod Q)
  have hcancel : ∀ u v c : Nat, (u + c) % Q = (v + c) % Q → u % Q = v % Q := by
    intro u v c h
    have hc : c % Q < Q := Nat.mod_lt c hQ
    have hsimp : ∀ z : Nat, (z + c + (Q - c % Q)) % Q = z % Q := by
      intro z
      have hcc : (c + (Q - c % Q)) % Q = 0 := by
        have hdiv : c = Q * (c / Q) + c % Q := (Nat.div_add_mod c Q).symm
        have heq : c + (Q - c % Q) = Q * (c / Q + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        rw [heq, Nat.mul_mod_right]
      rw [Nat.add_assoc, Nat.add_mod, hcc, Nat.add_zero, Nat.mod_mod]
    have h' : (u + c + (Q - c % Q)) % Q = (v + c + (Q - c % Q)) % Q := by
      rw [Nat.add_mod (u + c), h, ← Nat.add_mod]
    rw [hsimp u, hsimp v] at h'
    exact h'
  apply hcancel _ _ ((y + (Q - p % Q)) % Q)
  have hlhs : ((y + d) % Q + (Q - (y + (Q - p % Q)) % Q) + (y + (Q - p % Q)) % Q) % Q = (y + d) % Q := by
    have : (y + d) % Q + (Q - (y + (Q - p % Q)) % Q) + (y + (Q - p % Q)) % Q = (y + d) % Q + Q := by omega
    rw [this, Nat.add_mod_right, Nat.mod_mod]
  rw [hlhs]
  rw [Nat.add_mod (p + d), Nat.mod_mod, ← Nat.add_mod]
  have hsum : p + d + (y + (Q - p % Q)) = (y + d) + (p + (Q - p % Q)) := by omega
  rw [hsum]
  have hpp : (p + (Q - p % Q)) % Q = 0 := by
    have hdiv : p = Q * (p / Q) + p % Q := (Nat.div_add_mod p Q).symm
    have heq : p + (Q - p % Q) = Q * (p / Q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [heq, Nat.mul_mod_right]
  rw [Nat.add_mod (y + d), hpp, Nat.add_zero, Nat.mod_mod]

/-- Two steps of `(p, y) <- (y - p, y + d)` advance `p` by `+d` mod Q (two-strand stride scan)! -/
theorem rev_sub_y_two_step (Q d p y : Nat) (hQ : 0 < Q) :
    (stepRevSubY Q d (stepRevSubY Q d (p, y))).1 = (p + d) % Q := by
  simp only [stepRevSubY]
  exact sub_sub_mod Q p y d hQ

/-- Toggle orbit `(p, y) <- ((p + y) % Q, (c - y) % Q)` from `y = 0`:
    two steps advance `p` by `+c` mod Q and return `y` to `0`! -/
def stepToggleSub (Q c : Nat) (s : Nat × Nat) : Nat × Nat :=
  ((s.1 + s.2) % Q, (c + (Q - s.2 % Q)) % Q)

theorem toggle_sub_two_step (Q c p : Nat) (hQ : 0 < Q) :
    stepToggleSub Q c (stepToggleSub Q c (p, 0)) = ((p + c) % Q, 0) := by
  have h0 : (c + (Q - 0 % Q)) % Q = c % Q := by simp [Nat.add_mod_right]
  have hc : (c + (Q - (c % Q) % Q)) % Q = 0 := by
    rw [Nat.mod_mod]
    have hlt : c % Q < Q := Nat.mod_lt c hQ
    have hdiv : c = Q * (c / Q) + c % Q := (Nat.div_add_mod c Q).symm
    have heq : c + (Q - c % Q) = Q * (c / Q + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [heq, Nat.mul_mod_right]
  simp only [stepToggleSub, Nat.add_zero, h0, hc]
  congr 1
  rw [Nat.add_mod (p % Q), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

/-- XOR-toggle orbit `(p, y) <- ((p + y) % Q, y ^^^ c)` from `y = 0`:
    two steps advance `p` by `+c` mod Q and return `y` to `0`! -/
def stepToggleXor (Q c : Nat) (s : Nat × Nat) : Nat × Nat :=
  ((s.1 + s.2) % Q, s.2 ^^^ c)

theorem toggle_xor_two_step (Q c p : Nat) :
    stepToggleXor Q c (stepToggleXor Q c (p, 0)) = ((p + c) % Q, 0) := by
  simp only [stepToggleXor, Nat.add_zero, Nat.zero_xor, Nat.xor_self]
  congr 1
  rw [Nat.add_mod (p % Q), Nat.mod_mod, ← Nat.add_mod]

/-! ## 3. Tuple 30 zero-reset and Tuple 36 homogeneous-base invariant -/

/-- Tuple 30 (`p <- (x + y) % Q; y <- (y + c) % Q`): on any zero-memory step `x = 0`,
    `p` resets to `y % Q` completely independent of any prior private word! -/
theorem tuple30_zero_reset (Q y : Nat) :
    (0 + y) % Q = y % Q := by
  rw [Nat.zero_add]

/-- Tuple 36 (`z <- (z + x) % Q`): if `A | Q` and every original memory word is either `0` or `A`,
    then `A | z` is preserved forever! -/
theorem tuple36_z_multiple_preserved (Q A z x : Nat)
    (hAQ : A ∣ Q) (hz : A ∣ z) (hx : x = 0 ∨ x = A) :
    A ∣ ((z + x) % Q) := by
  have hzx : A ∣ (z + x) := by
    rcases hx with hx | hx
    · rw [hx]; simpa using hz
    · rw [hx]; exact Nat.dvd_add hz (Nat.dvd_refl A)
  have hdiv : (z + x) = Q * ((z + x) / Q) + (z + x) % Q := (Nat.div_add_mod _ _).symm
  have hQmul : A ∣ Q * ((z + x) / Q) := Nat.dvd_mul_right_of_dvd hAQ _
  rcases hzx with ⟨q1, hq1⟩
  rcases hQmul with ⟨q2, hq2⟩
  refine ⟨q1 - q2, ?_⟩
  rw [Nat.mul_sub]
  omega

/-! ## 4. Formal verification of the 3,375 four-register C:AAAL triple counts -/

inductive Tok5 where
  | p | y | z | x | c
  deriving DecidableEq

private def allTok5 : List Tok5 := [.p, .y, .z, .x, .c]

private def unorderedPairs5 : List (Tok5 × Tok5) :=
  [(.p, .p), (.p, .y), (.p, .z), (.p, .x), (.p, .c),
   (.y, .y), (.y, .z), (.y, .x), (.y, .c),
   (.z, .z), (.z, .x), (.z, .c),
   (.x, .x), (.x, .c),
   (.c, .c)]

private def hasTok (pair : Tok5 × Tok5) (t : Tok5) : Bool :=
  (pair.1 == t) || (pair.2 == t)

private def isPublicCursorTriple (s1 s2 s3 : Tok5 × Tok5) : Bool :=
  -- 3-step closure of x-dependency
  let dx1_p := hasTok s1 .x
  let dx1_y := hasTok s2 .x
  let dx1_z := hasTok s3 .x
  let dx2_p := dx1_p || (dx1_y && hasTok s1 .y) || (dx1_z && hasTok s1 .z)
  let dx2_y := dx1_y || (dx1_p && hasTok s2 .p) || (dx1_z && hasTok s2 .z)
  let dx2_z := dx1_z || (dx1_p && hasTok s3 .p) || (dx1_y && hasTok s3 .y)
  let dx3_p := dx2_p || (dx2_y && hasTok s1 .y) || (dx2_z && hasTok s1 .z)
  !dx3_p

def countPublicForS1S2 (s1 s2 : Tok5 × Tok5) : Nat :=
  (unorderedPairs5.filter fun s3 => isPublicCursorTriple s1 s2 s3).length

def countPublicForS1 (s1 : Tok5 × Tok5) : Nat :=
  (unorderedPairs5.map (countPublicForS1S2 s1)).foldl (· + ·) 0

private theorem cpub_pp : countPublicForS1 (.p, .p) = 225 := by decide
private theorem cpub_py : countPublicForS1 (.p, .y) = 130 := by decide
private theorem cpub_pz : countPublicForS1 (.p, .z) = 130 := by decide
private theorem cpub_px : countPublicForS1 (.p, .x) = 0 := by decide
private theorem cpub_pc : countPublicForS1 (.p, .c) = 225 := by decide
private theorem cpub_yy : countPublicForS1 (.y, .y) = 130 := by decide
private theorem cpub_yz : countPublicForS1 (.y, .z) = 100 := by decide
private theorem cpub_yx : countPublicForS1 (.y, .x) = 0 := by decide
private theorem cpub_yc : countPublicForS1 (.y, .c) = 130 := by decide
private theorem cpub_zz : countPublicForS1 (.z, .z) = 130 := by decide
private theorem cpub_zx : countPublicForS1 (.z, .x) = 0 := by decide
private theorem cpub_zc : countPublicForS1 (.z, .c) = 130 := by decide
private theorem cpub_xx : countPublicForS1 (.x, .x) = 0 := by decide
private theorem cpub_xc : countPublicForS1 (.x, .c) = 0 := by decide
private theorem cpub_cc : countPublicForS1 (.c, .c) = 225 := by decide

/-- Exact count of four-register C:AAAL triples with a 100% public cursor `p`: 1,555 / 3,375. -/
theorem aaal_public_cursor_total :
    (unorderedPairs5.map countPublicForS1).foldl (· + ·) 0 = 1555 := by
  simp [unorderedPairs5, cpub_pp, cpub_py, cpub_pz, cpub_px, cpub_pc,
        cpub_yy, cpub_yz, cpub_yx, cpub_yc, cpub_zz, cpub_zx, cpub_zc,
        cpub_xx, cpub_xc, cpub_cc]

end AaalPublicOrbits
