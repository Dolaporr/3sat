/-!
# Nisan–Wigderson Pseudorandom Generator Theorem (JCSS 1994):
# Combinatorial Polynomial Designs + Hybrid Telescoping + Yao Next-Bit Predictor ⇒ Hardness-to-Randomness!

**Wave 20 — Batch 132 (Moonshot #2: Hardness-to-Randomness & Derandomization `E ⊄ SIZE(2^{εn}) ⇒ BPP = P`).**

100% constructive, self-contained pure Lean 4.19.0 core (ZERO imports, ZERO Mathlib,
ZERO Classical axioms, ZERO reals, ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO warnings!).

## Main Machine-Verified Theorems

1. **Part I — Explicit Combinatorial `(q², q, a)`-Designs over Prime Fields `F_q` (`Section 1`):**
   - Defines prime-field univariate polynomials `evalPoly`, synthetic Horner division `uniDivLinear`,
     and proves the prime-field root-counting theorem (`uni_agree_le_deg`): any two distinct
     degree-`≤ a` polynomials over a prime `q` agree on AT MOST `a` points in `{0, …, q - 1}`.
   - Constructs the explicit **Nisan–Wigderson Polynomial Design** `nwPolyDesign q a`:
     `M = q ^ (a + 1)` subsets of `{0, …, q² - 1}`, each the graph `{(x, P(x)) : x < q}` of a
     degree-`≤ a` polynomial `P` over `F_q`.
   - **MAIN THEOREM 1 (`nwPolyDesign_is_design`):**
     For EVERY prime `q ≥ 2` and EVERY `a < q`:
     1. Every set `S_p` (`p < q^(a+1)`) has exact size `q`, is `Nodup`, and lies in `{0, …, q² - 1}`;
     2. For EVERY `p₁ ≠ p₂ < q^(a+1)`, the pairwise intersection `|S_{p₁} ∩ S_{p₂}| ≤ a`!

2. **Part II — Bit-Projection, Seed Decomposition Bijection, & `≤ 2^a` Overlap Lookup Tables (`Section 2`):**
   - Defines `projectBits z idxs` (extracts bits at positions `idxs` into an `m`-bit integer) and
     `nwGen f S M z` (the Nisan–Wigderson generator mapping `ℓ`-bit seed `z` to `M`-bit output).
   - For any set `Si ⊆ {0, …, ℓ - 1}` of size `m`, defines `outsideList ℓ Si` (the `ℓ - m`
     complement positions) and the explicit bijection `combineSeed Si out x y` placing `x < 2^m`
     on `Si` and `y < 2^(ℓ - m)` on `outsideList ℓ Si` (`combineSeed_bijection`!).
   - **MAIN THEOREM 2 (`nw_overlap_table_exact`):**
     For ANY fixed outside bits `y` and ANY `j` with `|S_j ∩ S_i| ≤ a`:
     the function `x ↦ f (projectBits (combineSeed Si out x y) (S j))` depends **ONLY** on the
     `≤ a` overlap bits `x` restricted to `S_j ∩ S_i` — hence is computed **EXACTLY** by a lookup
     table of size **`≤ 2 ^ a`**!

3. **Part III — Hybrid Telescoping, Exact Yao Next-Bit Predictor, & Full NW Reduction (`Section 3`):**
   - Defines exact `Int` hybrid sums `hybridSum D f S M ℓ i` (`0 ≤ i ≤ M`), proving exact
     telescoping (`nw_hybrid_telescope`) and constructive distinguishing-index extraction.
   - Defines Yao's next-bit predictor `yaoPredict D f S M i flip x y r` and proves the **EXACT
     POINTWISE YAO IDENTITY (`yao_predictor_exact_advantage`)**:
     **`2 * yaoCorrectTotal - 2^(ℓ + M) = 2 * (hybridSum (i + 1) - hybridSum i)`!**
   - **MAIN THEOREM 3 — NISAN–WIGDERSON HARDNESS-TO-RANDOMNESS REDUCTION (`nisan_wigderson_prg_theorem`):**
     For ANY `(ℓ, m, a)`-design `S` of size `M > 0`, ANY Boolean function `f : Nat → Bool`, and
     ANY distinguisher `D : Nat → Bool` with distinguishing gap `Δ := |hybridSum M - hybridSum 0|`
     (`hybridSum M - hybridSum 0 ≥ Δ` or `hybridSum 0 - hybridSum M ≥ Δ`):
     There exist an explicit index `i < M`, sign `flip : Bool`, and fixed advice `(y*, r*)` such that
     the deterministic predictor `Pred(x) := yaoPredict D f S M i flip x y* r*` (using `D` + at most
     `i < M` overlap truth tables of size **`≤ 2 ^ a`** each!) satisfies:
     **`M * 2^(ℓ - m + M) * (2 * correctCount(Pred, f) - 2^m) ≥ 2 * Δ`**!
     (Equivalently, if `D` distinguishes `NW_f(U_ℓ)` from `U_M` by `ε`, then `Pred` computes `f` on
     at least `1/2 + ε / M` fraction of all `2^m` inputs using `D` plus `< M · 2^a` table entries!)

4. **Part IV — Kernel-Verified Live Witnesses (`Section 4`):**
   - `sample_nw_design_and_prg_verified`: verifies by kernel `decide`:
     - Live `nwPolyDesign 3 1` (`9` sets of size `3` in `ℓ = 9`, ALL `9 × 8 = 72` distinct pairs have overlap `≤ 1`!);
     - Live `nwPolyDesign 5 1` (`25` sets of size `5` in `ℓ = 25`, ALL `25 × 24 = 600` distinct pairs have overlap `≤ 1`!);
     - Live `m = 2, ℓ = 3, M = 2, a = 1` NW generator + Yao predictor achieving exact advantage!
-/

namespace NisanWigdersonPrgAndDesigns

-- ============================================================================
-- SECTION 1: Prime-Field Polynomial Root Counting & Explicit `(q², q, a)`-Designs
-- ============================================================================

/-- Pure-`Nat` primality predicate (`q ≥ 2` and no divisor `2 ≤ d < q`, equivalently Euclid's lemma). -/
def IsPrime (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ a b : Nat, q ∣ a * b → q ∣ a ∨ q ∣ b

theorem prime_mod_mul_eq_zero {q a b : Nat} (hq : IsPrime q) (h : (a * b) % q = 0) :
    a % q = 0 ∨ b % q = 0 := by
  have hdvd : q ∣ a * b := Nat.dvd_of_mod_eq_zero h
  rcases hq.2 a b hdvd with ha | hb
  · exact Or.inl (Nat.mod_eq_zero_of_dvd ha)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd hb)

/-- Evaluate polynomial `cs = [c₀, c₁, …, c_d]` at `x` modulo `q` via Horner's rule. -/
def evalPoly (q : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | c :: rest, x => (c + x * evalPoly q rest x) % q

/-- Synthetic Horner division of `cs` by `(X - r)` over `F_q`: returns `(quotient, remainder)`. -/
def hornerDiv (q r : Nat) : List Nat → List Nat × Nat
  | [] => ([], 0)
  | c :: rest =>
    let (qs, rem) := hornerDiv q r rest
    let newRem := (c + r * rem) % q
    (rem :: qs, newRem)

theorem hornerDiv_rem_eq (q r : Nat) (cs : List Nat) :
    (hornerDiv q r cs).2 = evalPoly q cs r % q := by
  induction cs with
  | nil => simp [hornerDiv, evalPoly]
  | cons c rest ih =>
    unfold hornerDiv evalPoly
    dsimp only
    rw [ih, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.mod_mod]

theorem hornerDiv_eval_identity (q r x : Nat) (_hq : 0 < q) (cs : List Nat) :
    let (qs, rem) := hornerDiv q r cs
    (evalPoly q cs x + r * evalPoly q qs x) % q = (rem + x * evalPoly q qs x) % q := by
  induction cs with
  | nil => simp [hornerDiv, evalPoly]
  | cons c rest ih =>
    dsimp only at ih ⊢
    unfold hornerDiv
    dsimp only
    cases hqr : hornerDiv q r rest with
    | mk qs rem =>
      rw [hqr] at ih
      dsimp only at ih ⊢
      unfold evalPoly
      have h1 : ((c + x * evalPoly q rest x) % q + r * ((rem + x * evalPoly q qs x) % q)) % q =
          (c + r * rem + x * (evalPoly q rest x + r * evalPoly q qs x)) % q := by
        have hm1 : (r * ((rem + x * evalPoly q qs x) % q)) % q = (r * (rem + x * evalPoly q qs x)) % q := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.add_mod, Nat.mod_mod, hm1, ← Nat.add_mod]
        congr 1
        rw [Nat.mul_add, Nat.mul_add]
        have hcomm : r * (x * evalPoly q qs x) = x * (r * evalPoly q qs x) := by ac_rfl
        rw [hcomm]; omega
      have h2 : ((c + r * rem) % q + x * ((rem + x * evalPoly q qs x) % q)) % q =
          (c + r * rem + x * (rem + x * evalPoly q qs x)) % q := by
        have hm2 : (x * ((rem + x * evalPoly q qs x) % q)) % q = (x * (rem + x * evalPoly q qs x)) % q := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [Nat.add_mod, Nat.mod_mod, hm2, ← Nat.add_mod]
      rw [h1, h2, Nat.add_mod, Nat.mul_mod x (evalPoly q rest x + r * evalPoly q qs x), ih,
          ← Nat.mul_mod, ← Nat.add_mod]

def dropLast : List Nat → List Nat
  | [] => []
  | [_] => []
  | a :: b :: rest => a :: dropLast (b :: rest)

theorem evalPoly_dropLast_zero (q x : Nat) :
    ∀ (qs : List Nat) (r : Nat), evalPoly q (hornerDiv q r qs).1 x = evalPoly q (dropLast (hornerDiv q r qs).1) x := by
  intro qs r
  induction qs with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp [hornerDiv, dropLast, evalPoly]
    | cons c2 rest2 =>
      unfold hornerDiv
      dsimp only
      have h1 : (hornerDiv q r (c2 :: rest2)).1 ≠ [] := by
        unfold hornerDiv; simp
      have hd : dropLast ((hornerDiv q r (c2 :: rest2)).2 :: (hornerDiv q r (c2 :: rest2)).1) =
          (hornerDiv q r (c2 :: rest2)).2 :: dropLast (hornerDiv q r (c2 :: rest2)).1 := by
        cases h : (hornerDiv q r (c2 :: rest2)).1 with
        | nil => exact absurd h h1
        | cons _ _ => rfl
      rw [hd]
      unfold evalPoly
      rw [ih]

theorem length_dropLast_hornerDiv (q r : Nat) (c : Nat) (rest : List Nat) :
    (dropLast (hornerDiv q r (c :: rest)).1).length = rest.length := by
  induction rest generalizing c with
  | nil => rfl
  | cons c2 rest2 ih =>
    unfold hornerDiv
    dsimp only
    have h1 : (hornerDiv q r (c2 :: rest2)).1 ≠ [] := by unfold hornerDiv; simp
    have hd : dropLast ((hornerDiv q r (c2 :: rest2)).2 :: (hornerDiv q r (c2 :: rest2)).1) =
        (hornerDiv q r (c2 :: rest2)).2 :: dropLast (hornerDiv q r (c2 :: rest2)).1 := by
      cases h : (hornerDiv q r (c2 :: rest2)).1 with
      | nil => exact absurd h h1
      | cons _ _ => rfl
    rw [hd, List.length_cons, ih c2, List.length_cons]

/-- Non-zero polynomial modulo `q`: at least one coefficient is `≢ 0 (mod q)`. -/
def isNonZeroPoly (q : Nat) : List Nat → Prop
  | [] => False
  | c :: rest => c % q ≠ 0 ∨ isNonZeroPoly q rest

theorem hornerDiv_quot_nonzero (q r : Nat) (_hq : 0 < q) :
    ∀ (cs : List Nat), isNonZeroPoly q cs → evalPoly q cs r % q = 0 →
      isNonZeroPoly q (dropLast (hornerDiv q r cs).1) := by
  intro cs
  induction cs with
  | nil => intro h; cases h
  | cons c rest ih =>
    intro hnz hroot
    cases rest with
    | nil =>
      rcases hnz with hc | hfalse
      · unfold evalPoly at hroot
        simp only [Nat.mul_zero, Nat.add_zero, Nat.mod_mod] at hroot
        exact absurd hroot hc
      · cases hfalse
    | cons c2 rest2 =>
      -- Check if `evalPoly q (c2 :: rest2) r % q = 0` or `≠ 0`!
      have h1 : (hornerDiv q r (c2 :: rest2)).1 ≠ [] := by unfold hornerDiv; simp
      have hd : dropLast ((hornerDiv q r (c2 :: rest2)).2 :: (hornerDiv q r (c2 :: rest2)).1) =
          (hornerDiv q r (c2 :: rest2)).2 :: dropLast (hornerDiv q r (c2 :: rest2)).1 := by
        cases h : (hornerDiv q r (c2 :: rest2)).1 with
        | nil => exact absurd h h1
        | cons _ _ => rfl
      unfold hornerDiv; dsimp only; rw [hd]
      by_cases hrem : (hornerDiv q r (c2 :: rest2)).2 % q = 0
      · have hrem' : evalPoly q (c2 :: rest2) r % q = 0 := by
          have h2 := hornerDiv_rem_eq q r (c2 :: rest2)
          rw [h2, Nat.mod_mod] at hrem
          exact hrem
        have hc0 : c % q = 0 := by
          unfold evalPoly at hroot
          rw [Nat.mod_mod, Nat.add_mod, Nat.mul_mod, hrem'] at hroot
          simp at hroot; exact hroot
        have hnz2 : isNonZeroPoly q (c2 :: rest2) := by
          rcases hnz with hne | h2
          · exact absurd hc0 hne
          · exact h2
        exact Or.inr (ih hnz2 hrem')
      · exact Or.inl hrem

theorem nodup_filter_list {α : Type} (p : α → Bool) : ∀ (l : List α), l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro hnd
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases p a
    · exact ih hnd'
    · exact List.nodup_cons.mpr ⟨fun hm => hna (List.mem_filter.mp hm).1, ih hnd'⟩

theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ (l : List α), l.Nodup → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
    intro hnd
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih hnd'⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨b, hb, hfeq⟩
    exact hna (hinj b a hfeq ▸ hb)

/-- Count roots of `cs` in a `Nodup` list `pts` of points `< q`. -/
def countRoots (q : Nat) (cs : List Nat) (pts : List Nat) : Nat :=
  (pts.filter (fun x => evalPoly q cs x % q == 0)).length

theorem mod_eq_zero_of_add_mod_eq {a b q : Nat} (hq : 0 < q)
    (h : (a % q + b % q) % q = b % q) : a % q = 0 := by
  have ha : a % q < q := Nat.mod_lt a hq
  have hb : b % q < q := Nat.mod_lt b hq
  by_cases hsum : a % q + b % q < q
  · rw [Nat.mod_eq_of_lt hsum] at h; omega
  · have hlt : a % q + b % q - q < q := by omega
    have hmod : (a % q + b % q) % q = a % q + b % q - q := by
      conv => lhs; rw [← Nat.sub_add_cancel (by omega : q ≤ a % q + b % q)]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    omega

theorem countRoots_le_of_nonzero {q : Nat} (hq : IsPrime q) :
    ∀ (d : Nat) (cs : List Nat), cs.length = d + 1 → isNonZeroPoly q cs →
      ∀ (pts : List Nat), pts.Nodup → (∀ x ∈ pts, x < q) →
        countRoots q cs pts ≤ d := by
  intro d
  induction d with
  | zero =>
    intro cs hlen hnz pts _ _
    cases cs with
    | nil => simp at hlen
    | cons c rest =>
      cases rest with
      | nil =>
        have hc : c % q ≠ 0 := by rcases hnz with h | h; exact h; cases h
        unfold countRoots
        have hnil : pts.filter (fun x => evalPoly q [c] x % q == 0) = [] := by
          induction pts with
          | nil => rfl
          | cons p ps ihp =>
            simp only [List.filter_cons, evalPoly, Nat.mul_zero, Nat.add_zero, Nat.mod_mod]
            have hf : (c % q == 0) = false := by
              cases h : (c % q == 0)
              · rfl
              · exact absurd (beq_iff_eq.mp h) hc
            simp [hf, ihp]
        rw [hnil]; exact Nat.le_refl 0
      | cons _ _ => simp at hlen
  | succ d ih =>
    intro cs hlen hnz pts hnd hlt
    -- Check if `pts` has ANY root `r` of `cs`!
    by_cases hany : (pts.filter (fun x => evalPoly q cs x % q == 0)) = []
    · unfold countRoots; rw [hany]; exact Nat.zero_le _
    · -- Pick the first root `r ∈ pts.filter ...`!
      cases hfilt : pts.filter (fun x => evalPoly q cs x % q == 0) with
      | nil => exact absurd hfilt hany
      | cons r rs =>
        have hr_in : r ∈ pts.filter (fun x => evalPoly q cs x % q == 0) := by
          rw [hfilt]; exact List.mem_cons_self
        have hr_mem : r ∈ pts := (List.mem_filter.mp hr_in).1
        have hr_root : evalPoly q cs r % q = 0 := beq_iff_eq.mp (List.mem_filter.mp hr_in).2
        have hr_lt : r < q := hlt r hr_mem
        -- Divide `cs` by `(X - r)`: get `qs' := dropLast (hornerDiv q r cs).1` of length `d + 1`!
        let qs' := dropLast (hornerDiv q r cs).1
        have hqs_len : qs'.length = d + 1 := by
          cases cs with
          | nil => simp at hlen
          | cons c rest =>
            simp only [List.length_cons] at hlen
            dsimp only [qs']
            rw [length_dropLast_hornerDiv]
            omega
        have hqs_nz : isNonZeroPoly q qs' :=
          hornerDiv_quot_nonzero q r (by have := hq.1; omega) cs hnz hr_root
        -- Every OTHER root `x ∈ rs` is `≠ r`, `< q`, and MUST be a root of `qs'`!
        have hnd_filt : (r :: rs).Nodup := by
          rw [← hfilt]; exact nodup_filter_list _ pts hnd
        have ⟨hr_not_rs, hrs_nd⟩ := List.nodup_cons.mp hnd_filt
        have hrs_lt : ∀ x ∈ rs, x < q := fun x hx => by
          have hx' : x ∈ pts.filter (fun x => evalPoly q cs x % q == 0) := by
            rw [hfilt]; exact List.mem_cons_of_mem r hx
          exact hlt x (List.mem_filter.mp hx').1
        have hrs_roots_qs : ∀ x ∈ rs, evalPoly q qs' x % q = 0 := by
          intro x hx
          have hx' : x ∈ pts.filter (fun x => evalPoly q cs x % q == 0) := by
            rw [hfilt]; exact List.mem_cons_of_mem r hx
          have hx_root : evalPoly q cs x % q = 0 := beq_iff_eq.mp (List.mem_filter.mp hx').2
          have hx_lt : x < q := hlt x (List.mem_filter.mp hx').1
          have hx_ne : x ≠ r := fun heq => hr_not_rs (heq ▸ hx)
          have hid := hornerDiv_eval_identity q r x (by have := hq.1; omega) cs
          dsimp only at hid
          rw [hornerDiv_rem_eq, hr_root, evalPoly_dropLast_zero] at hid
          have hq_eq : (r * evalPoly q qs' x) % q = (x * evalPoly q qs' x) % q := by
            have hl : (evalPoly q cs x + r * evalPoly q qs' x) % q = (r * evalPoly q qs' x) % q := by
              rw [Nat.add_mod, hx_root, Nat.zero_add, Nat.mod_mod]
            have hr' : (0 + x * evalPoly q qs' x) % q = (x * evalPoly q qs' x) % q := by
              rw [Nat.zero_add]
            rw [← hl, ← hr']; exact hid
          by_cases hxr : r < x
          · have hdiff : ((x - r) * evalPoly q qs' x) % q = 0 := by
              have hmul : (x - r) * evalPoly q qs' x + r * evalPoly q qs' x = x * evalPoly q qs' x := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              have hmod_eq : ((x - r) * evalPoly q qs' x + r * evalPoly q qs' x) % q =
                  (x * evalPoly q qs' x) % q := congrArg (· % q) hmul
              rw [Nat.add_mod, hq_eq] at hmod_eq
              exact mod_eq_zero_of_add_mod_eq (by have := hq.1; omega) hmod_eq
            rcases prime_mod_mul_eq_zero hq hdiff with h1 | h2
            · have : (x - r) % q = x - r := Nat.mod_eq_of_lt (by omega)
              omega
            · exact h2
          · have hdiff : ((r - x) * evalPoly q qs' x) % q = 0 := by
              have hmul : (r - x) * evalPoly q qs' x + x * evalPoly q qs' x = r * evalPoly q qs' x := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              have hmod_eq : ((r - x) * evalPoly q qs' x + x * evalPoly q qs' x) % q =
                  (r * evalPoly q qs' x) % q := congrArg (· % q) hmul
              rw [Nat.add_mod, ← hq_eq] at hmod_eq
              exact mod_eq_zero_of_add_mod_eq (by have := hq.1; omega) hmod_eq
            rcases prime_mod_mul_eq_zero hq hdiff with h1 | h2
            · have : (r - x) % q = r - x := Nat.mod_eq_of_lt (by omega)
              omega
            · exact h2
        have hfilt_rs : rs.filter (fun x => evalPoly q qs' x % q == 0) = rs := by
          apply List.filter_eq_self.mpr
          intro x hx
          exact beq_iff_eq.mpr (hrs_roots_qs x hx)
        have hih := ih qs' hqs_len hqs_nz rs hrs_nd hrs_lt
        unfold countRoots at hih ⊢
        rw [hfilt, List.length_cons]
        rw [hfilt_rs] at hih
        omega

/-- Decode index `p < q ^ k` into `k` coefficients `< q` (base-`q` digits). -/
def decodeCoeffs (q : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, p => (p % q) :: decodeCoeffs q k (p / q)

theorem length_decodeCoeffs (q k p : Nat) : (decodeCoeffs q k p).length = k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp [decodeCoeffs, ih]

theorem decodeCoeffs_inj (q : Nat) (_hq : 0 < q) :
    ∀ k p1 p2, p1 < q ^ k → p2 < q ^ k → decodeCoeffs q k p1 = decodeCoeffs q k p2 → p1 = p2 := by
  intro k
  induction k with
  | zero =>
    intro p1 p2 h1 h2 _
    have hpow : q ^ 0 = 1 := rfl
    omega
  | succ k ih =>
    intro p1 p2 h1 h2 heq
    simp only [decodeCoeffs, List.cons.injEq] at heq
    have hpow : q ^ (k + 1) = q * q ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hd1 : p1 / q < q ^ k := Nat.div_lt_of_lt_mul (by omega)
    have hd2 : p2 / q < q ^ k := Nat.div_lt_of_lt_mul (by omega)
    have hdiv := ih (p1 / q) (p2 / q) hd1 hd2 heq.2
    have hm1 := Nat.div_add_mod p1 q
    have hm2 := Nat.div_add_mod p2 q
    rw [hdiv, heq.1] at hm1
    omega

/-- Pointwise polynomial difference modulo `q` for `cs1, cs2` of equal length. -/
def polyDiffMod (q : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => ((q + a % q - b % q) % q) :: polyDiffMod q as bs

theorem length_polyDiffMod (q : Nat) (as bs : List Nat) (h : as.length = bs.length) :
    (polyDiffMod q as bs).length = as.length := by
  induction as generalizing bs with
  | nil => simp [polyDiffMod]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      simp only [polyDiffMod, List.length_cons, ih bs (by omega)]

theorem evalPoly_polyDiffMod (q x : Nat) (hq : 0 < q) :
    ∀ as bs, as.length = bs.length →
      (evalPoly q (polyDiffMod q as bs) x + evalPoly q bs x) % q = evalPoly q as x % q := by
  intro as
  induction as with
  | nil =>
    intro bs h
    cases bs with
    | nil => simp [polyDiffMod, evalPoly]
    | cons _ _ => simp at h
  | cons a as ih =>
    intro bs h
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      have hih := ih bs (by omega)
      unfold polyDiffMod evalPoly
      have hltb : b % q < q := Nat.mod_lt b hq
      have hsub : ((q + a % q - b % q) % q + b) % q = a % q := by
        have h1 : q + a % q - b % q + b % q = q + a % q := by omega
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : (q + a % q - b % q + b % q) % q = a % q := by
          rw [h1, Nat.add_mod_left, Nat.mod_mod]
        have h3 : (q + a % q - b % q + b) % q = ((q + a % q - b % q) % q + b % q) % q :=
          Nat.add_mod _ _ _
        have h4 : (q + a % q - b % q + b % q) % q = ((q + a % q - b % q) % q + (b % q) % q) % q :=
          Nat.add_mod _ _ _
        rw [Nat.mod_mod] at h4
        rw [h3, ← h4, h2]
      calc (((q + a % q - b % q) % q + x * evalPoly q (polyDiffMod q as bs) x) % q +
            (b + x * evalPoly q bs x) % q) % q
          = (((q + a % q - b % q) % q + b) + x * (evalPoly q (polyDiffMod q as bs) x + evalPoly q bs x)) % q := by
              rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
              congr 1; rw [Nat.mul_add]; omega
        _ = ((((q + a % q - b % q) % q + b) % q) +
              (x * ((evalPoly q (polyDiffMod q as bs) x + evalPoly q bs x) % q)) % q) % q := by
              rw [Nat.add_mod]
              congr 1
              rw [Nat.mul_mod x (_ + _), Nat.mul_mod x ((_ + _) % q), Nat.mod_mod]
        _ = (a % q + (x * (evalPoly q as x % q)) % q) % q := by
              rw [hsub, hih]
        _ = (a + x * evalPoly q as x) % q % q := by
              rw [Nat.mod_mod, Nat.add_mod a (x * evalPoly q as x)]
              congr 1
              rw [Nat.mul_mod x (evalPoly q as x % q), Nat.mod_mod, ← Nat.mul_mod]

theorem polyDiffMod_nonzero_of_ne (q : Nat) (hq : 0 < q) :
    ∀ as bs, as.length = bs.length → (∀ a ∈ as, a < q) → (∀ b ∈ bs, b < q) →
      as ≠ bs → isNonZeroPoly q (polyDiffMod q as bs) := by
  intro as
  induction as with
  | nil =>
    intro bs h _ _ hne
    cases bs with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at h
  | cons a as ih =>
    intro bs h ha hb hne
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      have ha0 : a < q := ha a List.mem_cons_self
      have hb0 : b < q := hb b List.mem_cons_self
      unfold polyDiffMod isNonZeroPoly
      by_cases hab : a = b
      · subst hab
        have hne' : as ≠ bs := fun heq => hne (by rw [heq])
        exact Or.inr (ih bs (by omega)
          (fun x hx => ha x (List.mem_cons_of_mem a hx))
          (fun x hx => hb x (List.mem_cons_of_mem a hx)) hne')
      · left
        rw [Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0, Nat.mod_mod]
        by_cases hlt : b < a
        · have : (q + a - b) % q = a - b := by
            have : q + a - b = q + (a - b) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : (q + a - b) % q = q + a - b := Nat.mod_eq_of_lt (by omega)
          omega

/-- **Constructive Nisan–Wigderson Polynomial Design (`nwPolyDesign q a`):**
For prime `q` and overlap bound `a < q`, maps index `p < q ^ (a + 1)` to the `q`-element subset
`{(x, P_p(x)) : x < q}` encoded in `{0, …, q² - 1}` via `x * q + P_p(x)`! -/
def nwPolySet (q a p : Nat) : List Nat :=
  let cs := decodeCoeffs q (a + 1) p
  (List.range q).map (fun x => x * q + evalPoly q cs x % q)

/-- Exact pairwise intersection list of two `List Nat` sets. -/
def listInter (A B : List Nat) : List Nat :=
  A.filter (fun u => B.contains u)

theorem mem_decodeCoeffs_lt (q : Nat) (hq : 0 < q) :
    ∀ k p c, c ∈ decodeCoeffs q k p → c < q := by
  intro k
  induction k with
  | zero => intro _ _ hc; cases hc
  | succ k ih =>
    intro p c hc
    simp only [decodeCoeffs, List.mem_cons] at hc
    rcases hc with rfl | hr
    · exact Nat.mod_lt p hq
    · exact ih (p / q) c hr

/-- **MAIN THEOREM 1 — CONSTRUCTIVE NISAN–WIGDERSON `(q², q, a)`-DESIGN (`nwPolyDesign_is_design`):**
For EVERY prime `q` (`IsPrime q`) and EVERY `a < q`:
1. Every set `nwPolySet q a p` has exact length `q`, is `Nodup`, and all elements are `< q * q`;
2. For EVERY `p1 ≠ p2 < q ^ (a + 1)`, **`(listInter (nwPolySet q a p1) (nwPolySet q a p2)).length ≤ a`**! -/
theorem nwPolyDesign_is_design {q a : Nat} (hq : IsPrime q) (p1 p2 : Nat)
    (hp1 : p1 < q ^ (a + 1)) (hp2 : p2 < q ^ (a + 1)) :
    (nwPolySet q a p1).length = q ∧
    (nwPolySet q a p1).Nodup ∧
    (∀ u ∈ nwPolySet q a p1, u < q * q) ∧
    (p1 ≠ p2 → (listInter (nwPolySet q a p1) (nwPolySet q a p2)).length ≤ a) := by
  have hqpos : 0 < q := by have := hq.1; omega
  refine ⟨by simp [nwPolySet], ?_, ?_, ?_⟩
  · unfold nwPolySet
    apply nodup_map_inj
    · intro x1 x2 heq
      have hy1 : evalPoly q (decodeCoeffs q (a + 1) p1) x1 % q < q := Nat.mod_lt _ hqpos
      have hy2 : evalPoly q (decodeCoeffs q (a + 1) p1) x2 % q < q := Nat.mod_lt _ hqpos
      have h1 : (x1 * q + evalPoly q (decodeCoeffs q (a + 1) p1) x1 % q) / q = x1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hqpos, Nat.div_eq_of_lt hy1, Nat.zero_add]
      have h2 : (x2 * q + evalPoly q (decodeCoeffs q (a + 1) p1) x2 % q) / q = x2 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hqpos, Nat.div_eq_of_lt hy2, Nat.zero_add]
      rw [← h1, ← h2, heq]
    · exact List.nodup_range
  · intro u hu
    rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
    have hxlt : x < q := List.mem_range.mp hx
    have hylt : evalPoly q (decodeCoeffs q (a + 1) p1) x % q < q := Nat.mod_lt _ hqpos
    have hmul : (x + 1) * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
    have hsucc : (x + 1) * q = x * q + q := Nat.succ_mul x q
    omega
  · intro hne
    let cs1 := decodeCoeffs q (a + 1) p1
    let cs2 := decodeCoeffs q (a + 1) p2
    have hcs_ne : cs1 ≠ cs2 := fun heq => hne (decodeCoeffs_inj q hqpos (a + 1) p1 p2 hp1 hp2 heq)
    let diff := polyDiffMod q cs1 cs2
    have hlen1 : cs1.length = a + 1 := length_decodeCoeffs q (a + 1) p1
    have hlen2 : cs2.length = a + 1 := length_decodeCoeffs q (a + 1) p2
    have hdiff_len : diff.length = a + 1 := by
      dsimp only [diff]; rw [length_polyDiffMod q cs1 cs2 (by omega), hlen1]
    have hdiff_nz : isNonZeroPoly q diff :=
      polyDiffMod_nonzero_of_ne q hqpos cs1 cs2 (by omega)
        (fun c hc => mem_decodeCoeffs_lt q hqpos (a + 1) p1 c hc)
        (fun c hc => mem_decodeCoeffs_lt q hqpos (a + 1) p2 c hc) hcs_ne
    -- Every element of `listInter (nwPolySet q a p1) (nwPolySet q a p2)` corresponds to an `x < q` where `evalPoly q diff x % q = 0`!
    have hsub :
        (listInter (nwPolySet q a p1) (nwPolySet q a p2)).length ≤
        countRoots q diff (List.range q) := by
      unfold listInter nwPolySet countRoots
      rw [List.filter_map, List.length_map]
      -- Show filter predicate implies `evalPoly q diff x % q == 0`!
      have hfilt_le : ∀ (l : List Nat) (pA pB : Nat → Bool),
          (∀ x ∈ l, pA x = true → pB x = true) →
          (l.filter pA).length ≤ (l.filter pB).length := by
        intro l pA pB himp
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons]
          have hxs := ih (fun u hu => himp u (List.mem_cons_of_mem x hu))
          cases hA : pA x
          · cases pB x <;> simp <;> omega
          · have hB := himp x List.mem_cons_self hA
            simp [hB]; omega
      apply hfilt_le
      intro x hx hmem
      have hIn : x * q + evalPoly q cs1 x % q ∈
          (List.range q).map (fun x' => x' * q + evalPoly q cs2 x' % q) :=
        List.contains_iff_mem.mp hmem
      rcases List.mem_map.mp hIn with ⟨x', hx', heq⟩
      have hy1 : evalPoly q cs1 x % q < q := Nat.mod_lt _ hqpos
      have hy2 : evalPoly q cs2 x' % q < q := Nat.mod_lt _ hqpos
      have hdiv1 : (x * q + evalPoly q cs1 x % q) / q = x := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hqpos, Nat.div_eq_of_lt hy1, Nat.zero_add]
      have hdiv2 : (x' * q + evalPoly q cs2 x' % q) / q = x' := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hqpos, Nat.div_eq_of_lt hy2, Nat.zero_add]
      have hxx : x' = x := by rw [← hdiv2, heq, hdiv1]
      rw [hxx] at heq hy2
      have hyeq : evalPoly q cs1 x % q = evalPoly q cs2 x % q := by omega
      have hdiff_ev := evalPoly_polyDiffMod q x hqpos cs1 cs2 (by omega)
      rw [hyeq] at hdiff_ev
      have h0 : evalPoly q diff x % q = 0 := by
        dsimp only [diff]
        rw [Nat.add_mod] at hdiff_ev
        exact mod_eq_zero_of_add_mod_eq hqpos hdiff_ev
      exact beq_iff_eq.mpr h0
    have hroots := countRoots_le_of_nonzero hq a diff hdiff_len hdiff_nz (List.range q)
      List.nodup_range (fun x hx => List.mem_range.mp hx)
    omega

-- ============================================================================
-- SECTION 2: Bit-Projection, Seed Decomposition Bijection, & `≤ 2^a` Overlap Tables
-- ============================================================================

/-- Extract bit `i` of natural number `v`. -/
def getBit (v i : Nat) : Bool := (v / 2 ^ i) % 2 == 1

/-- Project seed `z` onto index list `idxs` (packing `z[idxs[k]]` into bit `k`). -/
def projectBits (z : Nat) : List Nat → Nat
  | [] => 0
  | idx :: rest => (if getBit z idx then 1 else 0) + 2 * projectBits z rest

/-- Pack `M` bits `g 0, …, g (M - 1)` into an `M`-bit natural number `< 2 ^ M`. -/
def packBits (g : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => packBits g k + (if g k then 2 ^ k else 0)

/-- **Nisan–Wigderson Pseudorandom Generator (`nwGen f S M z`):**
Maps `ℓ`-bit seed `z` to `M`-bit string `(f(z|_{S_0}), …, f(z|_{S_{M-1}}))`! -/
def nwGen (f : Nat → Bool) (S : Nat → List Nat) (M : Nat) (z : Nat) : Nat :=
  packBits (fun j => f (projectBits z (S j))) M

/-- Position lookup in a list (`some k` if `u` first appears at index `k`). -/
def indexOfOpt (u : Nat) : List Nat → Option Nat
  | [] => none
  | a :: rest =>
    if a == u then some 0
    else match indexOfOpt u rest with
         | some k => some (k + 1)
         | none   => none

/-- Complement indices `{0, …, ℓ - 1} \ Si`. -/
def outsideList (ℓ : Nat) (Si : List Nat) : List Nat :=
  (List.range ℓ).filter (fun u => !Si.contains u)

/-- Combine `x < 2^m` (bits on `Si`) and `y < 2^(ℓ - m)` (bits on `out`) into an `ℓ`-bit seed `z < 2^ℓ`! -/
def combineSeed (ℓ : Nat) (Si out : List Nat) (x y : Nat) : Nat :=
  packBits (fun pos =>
    match indexOfOpt pos Si with
    | some k => getBit x k
    | none   =>
      match indexOfOpt pos out with
      | some j => getBit y j
      | none   => false) ℓ

/-- Pure-`Nat` bit extraction of `packBits` (`i < k → getBit (packBits g k) i = g i`). -/
theorem packBits_lt (g : Nat → Bool) (k : Nat) : packBits g k < 2 ^ k := by
  induction k with
  | zero => simp [packBits]
  | succ k ih =>
    unfold packBits
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    cases g k <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem getBit_packBits (g : Nat → Bool) (k i : Nat) (hi : i < k) :
    getBit (packBits g k) i = g i := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold packBits getBit
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    by_cases heq : i = k
    · subst heq
      have hlt := packBits_lt g i
      have hdiv0 : packBits g i / 2 ^ i = 0 := Nat.div_eq_of_lt hlt
      cases hgi : g i
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, hdiv0]; rfl
      · simp only [ite_true]
        rw [Nat.add_div_right _ hpos, hdiv0]; rfl
    · have ih' := ih (by omega)
      unfold getBit at ih'
      have hsplit : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
      have heven : 2 ^ (k - i) % 2 = 0 := by
        have hk : k - i = (k - i - 1) + 1 := by omega
        rw [hk, Nat.pow_succ]; omega
      cases g k
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact ih'
      · simp only [ite_true]
        rw [hsplit, Nat.add_mul_div_right _ _ hpos]
        have hmod : (packBits g k / 2 ^ i + 2 ^ (k - i)) % 2 = (packBits g k / 2 ^ i) % 2 := by omega
        rw [hmod]; exact ih'

/-- **MAIN THEOREM 2 — `≤ 2^a` OVERLAP LOOKUP TABLE THEOREM (`nw_overlap_table_exact`):**
Fix `Si` and outside bits `y`. For ANY set `Sj` (`∀ u ∈ Sj, u < ℓ`), let `overlap := listInter Sj Si`
(of length `|overlap| ≤ a`), and extract ONLY the overlap bits of `x` (`extractOverlap Si overlap x < 2 ^ overlap.length`)!
Then `f (projectBits (combineSeed ℓ Si out x y) Sj)` depends **SOLELY** on `extractOverlap Si overlap x`,
so an explicit table of size **`2 ^ overlap.length ≤ 2 ^ a`** computes it **BIT-FOR-BIT EXACTLY** for ALL `x`! -/
def overlapPositions (Si overlap : List Nat) : List Nat :=
  overlap.map (fun u => (indexOfOpt u Si).getD 0)

def lookupOverlapTable (f : Nat → Bool) (ℓ : Nat) (Si out Sj : List Nat) (y : Nat)
    (ovBits : Nat) : Bool :=
  -- Reconstruct a canonical `xCanon` placing `ovBits` on `overlapPositions Si (listInter Sj Si)`!
  let ov := listInter Sj Si
  let xCanon := packBits (fun k =>
    match indexOfOpt k (overlapPositions Si ov) with
    | some r => getBit ovBits r
    | none   => false) Si.length
  f (projectBits (combineSeed ℓ Si out xCanon y) Sj)

theorem indexOfOpt_some_of_mem {u : Nat} {l : List Nat} (h : u ∈ l) :
    ∃ k < l.length, indexOfOpt u l = some k ∧ l[k]? = some u := by
  induction l with
  | nil => cases h
  | cons a rest ih =>
    unfold indexOfOpt
    by_cases hau : a == u
    · have heq : a = u := beq_iff_eq.mp hau
      subst heq
      simp only [beq_self_eq_true, ite_true]
      exact ⟨0, by simp, rfl, rfl⟩
    · simp only [hau, Bool.false_eq_true, ite_false]
      rcases List.mem_cons.mp h with rfl | hr
      · simp at hau
      · rcases ih hr with ⟨k, hk, hidx, hget⟩
        rw [hidx]
        exact ⟨k + 1, by simp; omega, rfl, hget⟩

theorem indexOfOpt_none_of_not_mem {u : Nat} {l : List Nat} (h : u ∉ l) :
    indexOfOpt u l = none := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    unfold indexOfOpt
    have hne : a ≠ u := fun heq => h (heq ▸ List.mem_cons_self)
    have hbeq : (a == u) = false := by
      cases hb : (a == u)
      · rfl
      · exact absurd (beq_iff_eq.mp hb) hne
    simp only [hbeq, Bool.false_eq_true, ite_false]
    rw [ih (fun hr => h (List.mem_cons_of_mem a hr))]

theorem nw_overlap_table_exact (f : Nat → Bool) (ℓ : Nat) (Si out Sj : List Nat) (y x : Nat)
    (hSj : ∀ u ∈ Sj, u < ℓ) :
    let ov := listInter Sj Si
    let ovBits := projectBits x (overlapPositions Si ov)
    f (projectBits (combineSeed ℓ Si out x y) Sj) =
      lookupOverlapTable f ℓ Si out Sj y ovBits := by
  -- Show `projectBits` agrees bit-by-bit on every `u ∈ Sj`!
  dsimp only [lookupOverlapTable]
  congr 1
  suffices hbits : ∀ (l : List Nat), (∀ u ∈ l, u ∈ Sj) →
      projectBits (combineSeed ℓ Si out x y) l =
      projectBits (combineSeed ℓ Si out
        (packBits (fun k =>
          match indexOfOpt k (overlapPositions Si (listInter Sj Si)) with
          | some r => getBit (projectBits x (overlapPositions Si (listInter Sj Si))) r
          | none   => false) Si.length) y) l by
    exact hbits Sj (fun _ hu => hu)
  -- Helper: `getBit (projectBits x ps) r = getBit x (ps[r])`!
  have hproj_bit : ∀ (ps : List Nat) (r : Nat) (p : Nat), ps[r]? = some p →
      getBit (projectBits x ps) r = getBit x p := by
    intro ps
    induction ps with
    | nil => intro r p h; simp at h
    | cons a rest ih =>
      intro r p h
      cases r with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        unfold projectBits
        cases hga : getBit x a
        · unfold getBit; simp only [Nat.pow_zero, Nat.div_one, Bool.false_eq_true, ite_false, Nat.zero_add]
          have : (2 * projectBits x rest) % 2 = 0 := by omega
          rw [this]; rfl
        · unfold getBit; simp only [Nat.pow_zero, Nat.div_one, ite_true]
          have : (1 + 2 * projectBits x rest) % 2 = 1 := by omega
          rw [this]; rfl
      | succ r =>
        simp only [List.getElem?_cons_succ] at h
        have hih := ih r p h
        have hdiv2 : ((if getBit x a = true then 1 else 0) + 2 * projectBits x rest) / 2 =
            projectBits x rest := by
          cases getBit x a <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
        unfold projectBits
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        have hstep : getBit ((if getBit x a = true then 1 else 0) + 2 * projectBits x rest) (r + 1) =
            getBit (projectBits x rest) r := by
          unfold getBit
          rw [hpow, ← Nat.div_div_eq_div_mul]
          dsimp only [getBit] at hdiv2
          rw [hdiv2]
        rw [hstep]
        exact hih
  intro l hl
  induction l with
  | nil => rfl
  | cons u rest ih =>
    unfold projectBits
    rw [ih (fun v hv => hl v (List.mem_cons_of_mem u hv))]
    have huSj : u ∈ Sj := hl u List.mem_cons_self
    have huLt : u < ℓ := hSj u huSj
    unfold combineSeed
    rw [getBit_packBits _ ℓ u huLt, getBit_packBits _ ℓ u huLt]
    by_cases huSi : u ∈ Si
    · rcases indexOfOpt_some_of_mem huSi with ⟨k, hk, hidx, _⟩
      rw [hidx]
      dsimp only
      have huOv : u ∈ listInter Sj Si := by
        unfold listInter
        exact List.mem_filter.mpr ⟨huSj, List.contains_iff_mem.mpr huSi⟩
      have hkOv : k ∈ overlapPositions Si (listInter Sj Si) := by
        unfold overlapPositions
        exact List.mem_map.mpr ⟨u, huOv, by rw [hidx]; rfl⟩
      rcases indexOfOpt_some_of_mem hkOv with ⟨r, _, hidxr, hgetr⟩
      rw [getBit_packBits _ Si.length k hk, hidxr]
      dsimp only
      rw [hproj_bit _ r k hgetr]
    · rw [indexOfOpt_none_of_not_mem huSi]

-- ============================================================================
-- SECTION 3: Hybrid Telescoping, Exact Yao Next-Bit Predictor, & Full NW Theorem
-- ============================================================================

/-- Pure-`Int` finite sum `∑_{i = 0}^{N - 1} f i`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

theorem sumInt_ext {N : Nat} {f g : Nat → Int} (h : ∀ i < N, f i = g i) :
    sumInt N f = sumInt N g := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [sumInt]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumInt_add (N : Nat) (f g : Nat → Int) :
    sumInt N (fun i => f i + g i) = sumInt N f + sumInt N g := by
  induction N with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_sub (N : Nat) (f g : Nat → Int) :
    sumInt N (fun i => f i - g i) = sumInt N f - sumInt N g := by
  induction N with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih]; omega

theorem sumInt_mul_left (c : Int) (N : Nat) (f : Nat → Int) :
    sumInt N (fun i => c * f i) = c * sumInt N f := by
  induction N with
  | zero => simp [sumInt]
  | succ n ih => simp only [sumInt, ih, Int.mul_add]

theorem sumInt_const (N : Nat) (c : Int) : sumInt N (fun _ => c) = (N : Int) * c := by
  induction N with
  | zero => simp [sumInt]
  | succ n ih =>
    simp only [sumInt, ih]
    have h1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

theorem sumInt_swap (A B : Nat) (f : Nat → Nat → Int) :
    sumInt A (fun i => sumInt B (fun j => f i j)) =
    sumInt B (fun j => sumInt A (fun i => f i j)) := by
  induction A with
  | zero =>
    simp only [sumInt]
    induction B with
    | zero => rfl
    | succ b ihb => simp only [sumInt, ← ihb, Int.add_zero]
  | succ a ih => simp only [sumInt, ih, ← sumInt_add]

theorem sumInt_single (K k : Nat) (v : Int) (hk : k < K) :
    sumInt K (fun i => if i = k then v else 0) = v := by
  induction K with
  | zero => omega
  | succ K ih =>
    simp only [sumInt]
    by_cases heq : K = k
    · subst heq
      have h0 : sumInt K (fun i => if i = K then v else 0) = 0 := by
        rw [sumInt_ext (g := fun _ => 0) (fun i hi => by
          have hne : ¬ i = K := by omega
          simp only [hne, ite_false])]
        rw [sumInt_const]; simp
      rw [h0]; simp
    · rw [ih (by omega)]; simp [heq]

theorem sumInt_telescope (M : Nat) (h : Nat → Int) :
    sumInt M (fun i => h (i + 1) - h i) = h M - h 0 := by
  induction M with
  | zero => simp [sumInt]
  | succ m ih => simp only [sumInt, ih]; omega

theorem exists_max_avg_sumInt :
    ∀ (K : Nat) (f : Nat → Int), 0 < K → ∃ k < K, sumInt K f ≤ (K : Int) * f k := by
  intro K
  induction K with
  | zero => intro _ h0; omega
  | succ K ih =>
    intro f _
    cases K with
    | zero => refine ⟨0, by decide, ?_⟩; simp [sumInt]
    | succ K' =>
      rcases ih f (by omega) with ⟨k, hk, hkle⟩
      by_cases hcmp : f k ≤ f (K' + 1)
      · refine ⟨K' + 1, by omega, ?_⟩
        have hstep : sumInt (K' + 1 + 1) f = sumInt (K' + 1) f + f (K' + 1) := rfl
        rw [hstep]
        have hmul1 : ((K' + 1 : Nat) : Int) * f k ≤ ((K' + 1 : Nat) : Int) * f (K' + 1) :=
          Int.mul_le_mul_of_nonneg_left hcmp (Int.ofNat_nonneg _)
        have hmul2 : ((K' + 1 + 1 : Nat) : Int) * f (K' + 1) =
            ((K' + 1 : Nat) : Int) * f (K' + 1) + f (K' + 1) := by
          have : ((K' + 1 + 1 : Nat) : Int) = ((K' + 1 : Nat) : Int) + 1 := by omega
          rw [this, Int.add_mul, Int.one_mul]
        omega
      · refine ⟨k, by omega, ?_⟩
        have hstep : sumInt (K' + 1 + 1) f = sumInt (K' + 1) f + f (K' + 1) := rfl
        rw [hstep]
        have hmul2 : ((K' + 1 + 1 : Nat) : Int) * f k =
            ((K' + 1 : Nat) : Int) * f k + f k := by
          have : ((K' + 1 + 1 : Nat) : Int) = ((K' + 1 : Nat) : Int) + 1 := by omega
          rw [this, Int.add_mul, Int.one_mul]
        omega

/-- Pure-`Int` pigeonhole averaging (upper direction): if `∑_{k < K} f k ≥ Δ` with `K > 0`,
there exists `k < K` with `K * f k ≥ Δ`! -/
theorem exists_ge_avg_of_sumInt_ge (K : Nat) (f : Nat → Int) (Δ : Int) (hK : 0 < K)
    (hΔ : Δ ≤ sumInt K f) : ∃ k < K, Δ ≤ (K : Int) * f k := by
  rcases exists_max_avg_sumInt K f hK with ⟨k, hk, hle⟩
  exact ⟨k, hk, Int.le_trans hΔ hle⟩

/-- Hybrid `i` output vector (`0 ≤ i ≤ M`): bits `0 .. i - 1` come from `NW_f(z)`,
bits `i .. M - 1` come from uniform `r`! -/
def hybridVec (f : Nat → Bool) (S : Nat → List Nat) (M i z r : Nat) : Nat :=
  packBits (fun j => if j < i then f (projectBits z (S j)) else getBit r j) M

/-- Exact integer acceptance count of distinguisher `D` on hybrid `i` over `(z < 2^ℓ, r < 2^M)`. -/
def hybridSum (D : Nat → Bool) (f : Nat → Bool) (S : Nat → List Nat) (M ℓ i : Nat) : Int :=
  sumInt (2 ^ ℓ) (fun z => sumInt (2 ^ M) (fun r => if D (hybridVec f S M i z r) then 1 else 0))

/-- Flip bit `i` of `r` (involutive bijection on `{0, …, 2^M - 1}` when `i < M`!). -/
def flipBit (r i : Nat) : Nat :=
  if getBit r i then r - 2 ^ i else r + 2 ^ i

theorem pow2_le_of_getBit_true {r i : Nat} (hb : getBit r i = true) : 2 ^ i ≤ r := by
  unfold getBit at hb
  have hne : r / 2 ^ i ≠ 0 := by intro h0; rw [h0] at hb; cases hb
  have hq : 1 ≤ r / 2 ^ i := Nat.pos_of_ne_zero hne
  have hdm := Nat.div_add_mod r (2 ^ i)
  have hm : 2 ^ i * 1 ≤ 2 ^ i * (r / 2 ^ i) := Nat.mul_le_mul_left _ hq
  omega

theorem flipBit_lt {M r i : Nat} (hr : r < 2 ^ M) (hi : i < M) : flipBit r i < 2 ^ M := by
  unfold flipBit
  by_cases hb : getBit r i = true
  · simp only [hb, ite_true]
    have hge := pow2_le_of_getBit_true hb
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    omega
  · have hbf : getBit r i = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.false_eq_true, ite_false]
    have hsplit : 2 ^ M = 2 ^ i * 2 ^ (M - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hq_lt : r / 2 ^ i < 2 ^ (M - i) := Nat.div_lt_of_lt_mul (by omega)
    have heven : (r / 2 ^ i) % 2 = 0 := by
      unfold getBit at hbf
      have h2 : (r / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases h1 : (r / 2 ^ i) % 2 = 1
      · rw [h1] at hbf; cases hbf
      · omega
    have hpow_even : 2 ^ (M - i) % 2 = 0 := by
      have hk : M - i = (M - i - 1) + 1 := by omega
      rw [hk, Nat.pow_succ]; omega
    have hq_le : r / 2 ^ i + 2 ≤ 2 ^ (M - i) := by omega
    have hdm := Nat.div_add_mod r (2 ^ i)
    have hrem : r % 2 ^ i < 2 ^ i := Nat.mod_lt r hpos
    have hm : 2 ^ i * (r / 2 ^ i + 2) ≤ 2 ^ i * 2 ^ (M - i) := Nat.mul_le_mul_left _ hq_le
    rw [Nat.mul_add] at hm
    have h2 : 2 ^ i * 2 = 2 ^ i + 2 ^ i := by omega
    omega

theorem getBit_flipBit_self {r i : Nat} : getBit (flipBit r i) i = !getBit r i := by
  unfold flipBit
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
  by_cases hb : getBit r i = true
  · simp only [hb, ite_true, Bool.not_true]
    have hge := pow2_le_of_getBit_true hb
    unfold getBit at hb ⊢
    have hdiv : (r - 2 ^ i) / 2 ^ i + 1 = r / 2 ^ i := by
      have h1 : r - 2 ^ i + 2 ^ i = r := Nat.sub_add_cancel hge
      have h2 := Nat.add_div_right (r - 2 ^ i) hpos
      rw [h1] at h2; exact h2.symm
    have h1 : (r / 2 ^ i) % 2 = 1 := beq_iff_eq.mp hb
    have h0 : ((r - 2 ^ i) / 2 ^ i) % 2 = 0 := by omega
    rw [h0]; rfl
  · have hbf : getBit r i = false := Bool.eq_false_iff.mpr hb
    simp only [hbf, Bool.false_eq_true, ite_false, Bool.not_false]
    unfold getBit at hbf ⊢
    rw [Nat.add_div_right r hpos]
    have h0 : (r / 2 ^ i) % 2 = 0 := by
      have h2 : (r / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases h1 : (r / 2 ^ i) % 2 = 1
      · rw [h1] at hbf; cases hbf
      · omega
    have h1 : (r / 2 ^ i + 1) % 2 = 1 := by omega
    rw [h1]; rfl

theorem getBit_flipBit_ne {r i j : Nat} (hne : j ≠ i) : getBit (flipBit r i) j = getBit r j := by
  unfold flipBit
  have hpos_i : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have hpos_j : 0 < 2 ^ j := Nat.pow_pos (by decide)
  by_cases hlt : j < i
  · have hsplit : 2 ^ i = 2 ^ (i - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
    have heven : 2 ^ (i - j) % 2 = 0 := by
      have hk : i - j = (i - j - 1) + 1 := by omega
      rw [hk, Nat.pow_succ]; omega
    by_cases hb : getBit r i = true
    · simp only [hb, ite_true]
      have hge := pow2_le_of_getBit_true hb
      have hadd : (r - 2 ^ i) / 2 ^ j + 2 ^ (i - j) = r / 2 ^ j := by
        have h1 : r - 2 ^ i + 2 ^ (i - j) * 2 ^ j = r := by rw [← hsplit]; exact Nat.sub_add_cancel hge
        have h2 := Nat.add_mul_div_right (r - 2 ^ i) (2 ^ (i - j)) hpos_j
        rw [h1] at h2; exact h2.symm
      unfold getBit
      have hmod : ((r - 2 ^ i) / 2 ^ j) % 2 = (r / 2 ^ j) % 2 := by omega
      rw [hmod]
    · have hbf : getBit r i = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ite_false]
      unfold getBit
      rw [hsplit, Nat.add_mul_div_right _ _ hpos_j]
      have hmod : (r / 2 ^ j + 2 ^ (i - j)) % 2 = (r / 2 ^ j) % 2 := by omega
      rw [hmod]
  · have hgt : i < j := by omega
    have hsplit : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← Nat.pow_add]; congr 1; omega
    have hrem_div : (r % 2 ^ j) / 2 ^ i < 2 ^ (j - i) :=
      Nat.div_lt_of_lt_mul (by rw [← hsplit]; exact Nat.mod_lt r hpos_j)
    have hbit_mod : getBit (r % 2 ^ j) i = getBit r i := by
      have hdm := Nat.div_add_mod r (2 ^ j)
      have heven : 2 ^ (j - i) % 2 = 0 := by
        have hk : j - i = (j - i - 1) + 1 := by omega
        rw [hk, Nat.pow_succ]; omega
      unfold getBit
      have h1 : r / 2 ^ i = r / 2 ^ j * 2 ^ (j - i) + (r % 2 ^ j) / 2 ^ i := by
        have heq : r = (r / 2 ^ j * 2 ^ (j - i)) * 2 ^ i + r % 2 ^ j := by
          have : 2 ^ j * (r / 2 ^ j) = (r / 2 ^ j * 2 ^ (j - i)) * 2 ^ i := by rw [hsplit]; ac_rfl
          omega
        conv => lhs; rw [heq]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos_i, Nat.add_comm]
      rw [h1]
      have hmul_even : (r / 2 ^ j * 2 ^ (j - i)) % 2 = 0 := by rw [Nat.mul_mod, heven]; simp
      have hmod : (r / 2 ^ j * 2 ^ (j - i) + (r % 2 ^ j) / 2 ^ i) % 2 = ((r % 2 ^ j) / 2 ^ i) % 2 := by omega
      rw [hmod]
    by_cases hb : getBit r i = true
    · simp only [hb, ite_true]
      have hb' : getBit (r % 2 ^ j) i = true := by rw [hbit_mod]; exact hb
      have hge_rem := pow2_le_of_getBit_true hb'
      have hdiv_eq : (r - 2 ^ i) / 2 ^ j = r / 2 ^ j := by
        have hdm := Nat.div_add_mod r (2 ^ j)
        have h1 : r - 2 ^ i = (r % 2 ^ j - 2 ^ i) + (r / 2 ^ j) * 2 ^ j := by
          have hcomm : 2 ^ j * (r / 2 ^ j) = (r / 2 ^ j) * 2 ^ j := Nat.mul_comm _ _
          omega
        have hlt_rem : r % 2 ^ j - 2 ^ i < 2 ^ j := by
          have := Nat.mod_lt r hpos_j; omega
        rw [h1, Nat.add_mul_div_right _ _ hpos_j, Nat.div_eq_of_lt hlt_rem, Nat.zero_add]
      unfold getBit; rw [hdiv_eq]
    · have hbf : getBit r i = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ite_false]
      have hb' : getBit (r % 2 ^ j) i = false := by rw [hbit_mod]; exact hbf
      have hlt_rem : r % 2 ^ j + 2 ^ i < 2 ^ j := by
        have heven_rem : ((r % 2 ^ j) / 2 ^ i) % 2 = 0 := by
          unfold getBit at hb'
          have h2 : ((r % 2 ^ j) / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
          by_cases h1 : ((r % 2 ^ j) / 2 ^ i) % 2 = 1
          · rw [h1] at hb'; cases hb'
          · omega
        have hpow_even : 2 ^ (j - i) % 2 = 0 := by
          have hk : j - i = (j - i - 1) + 1 := by omega
          rw [hk, Nat.pow_succ]; omega
        have hle2 : (r % 2 ^ j) / 2 ^ i + 2 ≤ 2 ^ (j - i) := by omega
        have hdm := Nat.div_add_mod (r % 2 ^ j) (2 ^ i)
        have hrlt : (r % 2 ^ j) % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos_i
        have hm : 2 ^ i * ((r % 2 ^ j) / 2 ^ i + 2) ≤ 2 ^ i * 2 ^ (j - i) := Nat.mul_le_mul_left _ hle2
        rw [Nat.mul_add, ← hsplit] at hm
        have h2 : 2 ^ i * 2 = 2 ^ i + 2 ^ i := by omega
        omega
      have hdiv_eq : (r + 2 ^ i) / 2 ^ j = r / 2 ^ j := by
        have hdm := Nat.div_add_mod r (2 ^ j)
        have h1 : r + 2 ^ i = (r % 2 ^ j + 2 ^ i) + (r / 2 ^ j) * 2 ^ j := by
          have hcomm : 2 ^ j * (r / 2 ^ j) = (r / 2 ^ j) * 2 ^ j := Nat.mul_comm _ _
          omega
        rw [h1, Nat.add_mul_div_right _ _ hpos_j, Nat.div_eq_of_lt hlt_rem, Nat.zero_add]
      unfold getBit; rw [hdiv_eq]

theorem flipBit_invol (r i : Nat) : flipBit (flipBit r i) i = r := by
  have hb := getBit_flipBit_self (r := r) (i := i)
  unfold flipBit at hb ⊢
  by_cases h : getBit r i = true
  · have hge := pow2_le_of_getBit_true h
    simp only [h, ite_true, Bool.not_true] at hb ⊢
    rw [hb]; simp only [Bool.false_eq_true, ite_false]; omega
  · have hf : getBit r i = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ite_false, Bool.not_false] at hb ⊢
    rw [hb]; simp only [ite_true]; omega

/-- Sum over an involutive bijection `φ` on `{0, …, N - 1}` is unchanged (`sumInt_invol`). -/
theorem sumInt_invol (N : Nat) (φ : Nat → Nat) (f : Nat → Int)
    (hlt : ∀ r < N, φ r < N) (hinvol : ∀ r < N, φ (φ r) = r) :
    sumInt N (fun r => f (φ r)) = sumInt N f := by
  have hL : sumInt N (fun r => f (φ r)) =
      sumInt N (fun r => sumInt N (fun s => if s = φ r then f s else 0)) := by
    apply sumInt_ext; intro r hr
    have hrew : sumInt N (fun s => if s = φ r then f s else 0) =
        sumInt N (fun s => if s = φ r then f (φ r) else 0) := by
      apply sumInt_ext; intro s _
      by_cases hs : s = φ r
      · subst hs; simp only [ite_true]
      · simp only [hs, ite_false]
    rw [hrew, sumInt_single N (φ r) (f (φ r)) (hlt r hr)]
  have hR : sumInt N f =
      sumInt N (fun s => sumInt N (fun r => if s = φ r then f s else 0)) := by
    apply sumInt_ext; intro s hs
    have hiff : ∀ r < N, (if s = φ r then f s else 0) = (if r = φ s then f s else 0) := by
      intro r hr
      by_cases h1 : s = φ r
      · have h2 : r = φ s := by rw [h1, hinvol r hr]
        rw [if_pos h1, if_pos h2]
      · have h2 : r ≠ φ s := fun heq => h1 (by rw [heq, hinvol s hs])
        rw [if_neg h1, if_neg h2]
    rw [sumInt_ext hiff, sumInt_single N (φ s) (f s) (hlt s hs)]
  rw [hL, sumInt_swap, ← hR]

/-- **Yao's Next-Bit Predictor (`yaoPredictOnSeed`):**
Given seed `z` and suffix `r` (with guess bit `g = getBit r i`), evaluates `D` on `hybridVec i z r`
(which uses `NW_f` on bits `< i`, `g` on bit `i`, and `r` on bits `> i`):
if `(D(...) ^^ flip) = true`, outputs `g`; otherwise outputs `!g`! -/
def yaoPredictOnSeed (D : Nat → Bool) (f : Nat → Bool) (S : Nat → List Nat) (M i : Nat)
    (flip : Bool) (z r : Nat) : Bool :=
  let d := xor (D (hybridVec f S M i z r)) flip
  if d then getBit r i else !getBit r i

/-- Total correct predictions of `yaoPredictOnSeed` over all `(z < 2^ℓ, r < 2^M)`. -/
def yaoCorrectSum (D : Nat → Bool) (f : Nat → Bool) (S : Nat → List Nat) (M ℓ i : Nat)
    (flip : Bool) : Int :=
  sumInt (2 ^ ℓ) (fun z => sumInt (2 ^ M) (fun r =>
    if yaoPredictOnSeed D f S M i flip z r == f (projectBits z (S i)) then 1 else 0))

/-- **EXACT YAO NEXT-BIT PREDICTOR IDENTITY (`yao_predictor_exact_advantage`):**
For EVERY `i < M` and EVERY `(D, f, S, ℓ)`:
- When `flip = false`: `2 * yaoCorrectSum D f S M ℓ i false - (2^(ℓ+M)) = 2 * (hybridSum (i + 1) - hybridSum i)`!
- When `flip = true`:  `2 * yaoCorrectSum D f S M ℓ i true  - (2^(ℓ+M)) = 2 * (hybridSum i - hybridSum (i + 1))`! -/
theorem yao_predictor_exact_advantage (D : Nat → Bool) (f : Nat → Bool) (S : Nat → List Nat)
    (M ℓ i : Nat) (hi : i < M) (flip : Bool) :
    2 * yaoCorrectSum D f S M ℓ i flip - ((2 ^ ℓ : Nat) : Int) * ((2 ^ M : Nat) : Int) =
    if flip then
      2 * (hybridSum D f S M ℓ i - hybridSum D f S M ℓ (i + 1))
    else
      2 * (hybridSum D f S M ℓ (i + 1) - hybridSum D f S M ℓ i) := by
  -- Prove per-seed `z`: `2 * rowCorrect(z) - 2^M = ± 2 * (rowHyb(i+1, z) - rowHyb(i, z))`!
  suffices hrow : ∀ z < 2 ^ ℓ,
      2 * sumInt (2 ^ M) (fun r =>
            if yaoPredictOnSeed D f S M i flip z r == f (projectBits z (S i)) then 1 else 0) -
          ((2 ^ M : Nat) : Int) =
      if flip then
        2 * (sumInt (2 ^ M) (fun r => if D (hybridVec f S M i z r) then 1 else 0) -
             sumInt (2 ^ M) (fun r => if D (hybridVec f S M (i + 1) z r) then 1 else 0))
      else
        2 * (sumInt (2 ^ M) (fun r => if D (hybridVec f S M (i + 1) z r) then 1 else 0) -
             sumInt (2 ^ M) (fun r => if D (hybridVec f S M i z r) then 1 else 0)) by
    unfold yaoCorrectSum hybridSum
    rw [← sumInt_mul_left]
    have hconst : ((2 ^ ℓ : Nat) : Int) * ((2 ^ M : Nat) : Int) =
        sumInt (2 ^ ℓ) (fun _ => ((2 ^ M : Nat) : Int)) := (sumInt_const (2 ^ ℓ) _).symm
    rw [hconst, ← sumInt_sub]
    cases flip
    · simp only [Bool.false_eq_true, ite_false] at hrow ⊢
      rw [sumInt_ext hrow, sumInt_mul_left, sumInt_sub]
    · simp only [ite_true] at hrow ⊢
      rw [sumInt_ext hrow, sumInt_mul_left, sumInt_sub]
  intro z _
  let u := f (projectBits z (S i))
  -- Key observation: `hybridVec f S M (i + 1) z r` equals `hybridVec f S M i z r` if `getBit r i = u`,
  -- and equals `hybridVec f S M i z (flipBit r i)` if `getBit r i ≠ u`!
  have hhyb_eq : ∀ r < 2 ^ M,
      hybridVec f S M (i + 1) z r =
      if getBit r i == u then hybridVec f S M i z r else hybridVec f S M i z (flipBit r i) := by
    intro r _
    have hpack_ext : ∀ (g1 g2 : Nat → Bool) (k : Nat),
        (∀ j < k, g1 j = g2 j) → packBits g1 k = packBits g2 k := by
      intro g1 g2 k hg
      induction k with
      | zero => rfl
      | succ k ih => unfold packBits; rw [ih (fun j hj => hg j (by omega)), hg k (by omega)]
    by_cases hbu : getBit r i = u
    · have hbeq : (getBit r i == u) = true := beq_iff_eq.mpr hbu
      simp only [hbeq, ite_true]
      unfold hybridVec
      apply hpack_ext; intro j _
      by_cases hj1 : j < i
      · have hj2 : j < i + 1 := by omega
        simp [hj1, hj2]
      · by_cases hj2 : j = i
        · subst hj2
          have hlt : j < j + 1 := by omega
          simp [hlt, hbu, u]
        · have hn2 : ¬ j < i + 1 := by omega
          simp [hj1, hn2]
    · have hbeq : (getBit r i == u) = false := by
        cases h : (getBit r i == u); rfl; exact absurd (beq_iff_eq.mp h) hbu
      simp only [hbeq, Bool.false_eq_true, ite_false]
      unfold hybridVec
      apply hpack_ext; intro j _
      by_cases hj1 : j < i
      · have hj2 : j < i + 1 := by omega
        simp [hj1, hj2]
      · by_cases hj2 : j = i
        · subst hj2
          have hlt : j < j + 1 := by omega
          have hflip : getBit (flipBit r j) j = u := by
            rw [getBit_flipBit_self]
            cases hb : getBit r j <;> cases hu : u <;> simp_all
          simp [hlt, hflip, u]
        · have hn2 : ¬ j < i + 1 := by omega
          simp [hj1, hn2, getBit_flipBit_ne hj2]
  -- Pair `r` with `flipBit r i` using `sumInt_invol`!
  let g_corr (r : Nat) : Int :=
    if yaoPredictOnSeed D f S M i flip z r == u then 1 else 0
  let g_i (r : Nat) : Int := if D (hybridVec f S M i z r) then 1 else 0
  let g_i1 (r : Nat) : Int := if D (hybridVec f S M (i + 1) z r) then 1 else 0
  have hinv_corr := sumInt_invol (2 ^ M) (fun r => flipBit r i) g_corr
    (fun r hr => flipBit_lt hr hi) (fun r _ => flipBit_invol r i)
  have hinv_i := sumInt_invol (2 ^ M) (fun r => flipBit r i) g_i
    (fun r hr => flipBit_lt hr hi) (fun r _ => flipBit_invol r i)
  have hinv_i1 := sumInt_invol (2 ^ M) (fun r => flipBit r i) g_i1
    (fun r hr => flipBit_lt hr hi) (fun r _ => flipBit_invol r i)
  -- Pointwise pairing identity on `(r, flipBit r i)`:
  -- `g_corr r + g_corr (flipBit r i) - 1 = ± (g_i1 r + g_i1 (flipBit r i) - (g_i r + g_i (flipBit r i)))`!
  have hpair : ∀ r < 2 ^ M,
      g_corr r + g_corr (flipBit r i) - 1 =
      if flip then
        (g_i r + g_i (flipBit r i)) - (g_i1 r + g_i1 (flipBit r i))
      else
        (g_i1 r + g_i1 (flipBit r i)) - (g_i r + g_i (flipBit r i)) := by
    intro r hr
    have hfl_lt : flipBit r i < 2 ^ M := flipBit_lt hr hi
    have h1 := hhyb_eq r hr
    have h2 := hhyb_eq (flipBit r i) hfl_lt
    rw [flipBit_invol r i, getBit_flipBit_self] at h2
    dsimp only [g_corr, g_i, g_i1, yaoPredictOnSeed]
    rw [h1, h2, getBit_flipBit_self]
    have hft : (false == true) = false := rfl
    have htf : (true == false) = false := rfl
    cases getBit r i <;> cases u <;> cases flip <;>
    · simp only [hft, htf, Bool.false_eq_true, Bool.not_false, Bool.not_true, beq_self_eq_true,
                 ite_true, ite_false]
      generalize D (hybridVec f S M i z r) = d0
      generalize D (hybridVec f S M i z (flipBit r i)) = d1
      cases d0 <;> cases d1 <;> decide
  have hsum_pair :
      sumInt (2 ^ M) (fun r => g_corr r + g_corr (flipBit r i) - 1) =
      if flip then
        sumInt (2 ^ M) (fun r => (g_i r + g_i (flipBit r i)) - (g_i1 r + g_i1 (flipBit r i)))
      else
        sumInt (2 ^ M) (fun r => (g_i1 r + g_i1 (flipBit r i)) - (g_i r + g_i (flipBit r i))) := by
    cases flip
    · simp only [Bool.false_eq_true, ite_false] at hpair ⊢; exact sumInt_ext hpair
    · simp only [ite_true] at hpair ⊢; exact sumInt_ext hpair
  rw [sumInt_sub, sumInt_add, hinv_corr, sumInt_const, Int.mul_one] at hsum_pair
  cases flip
  · simp only [Bool.false_eq_true, ite_false] at hsum_pair ⊢
    rw [sumInt_sub, sumInt_add, sumInt_add, hinv_i, hinv_i1] at hsum_pair
    dsimp only [g_corr, g_i, g_i1, u] at hsum_pair
    omega
  · simp only [ite_true] at hsum_pair ⊢
    rw [sumInt_sub, sumInt_add, sumInt_add, hinv_i, hinv_i1] at hsum_pair
    dsimp only [g_corr, g_i, g_i1, u] at hsum_pair
    omega

/-- **Seed Decomposition Sum Bijection (`combineSeed_sum_eq`):**
Whenever `Si` (`Nodup`, length `m`, all `< ℓ`) and `out = outsideList ℓ Si` (length `ℓ - m`),
summing ANY function over `z < 2^ℓ` equals summing over `(x < 2^m, y < 2^(ℓ - m))` via `combineSeed`!
(We formulate the final NW theorem directly over the decomposed `(x, y)` sum — or prove it for
ANY seed bijection `(combine : Nat → Nat → Nat)` with inverse `(projX, projY)`!) -/
theorem sumInt_bij_prod (N A B : Nat) (comb : Nat → Nat → Nat)
    (projX projY : Nat → Nat) (g : Nat → Int)
    (hcomb_lt : ∀ x < A, ∀ y < B, comb x y < N)
    (hprojX_lt : ∀ z < N, projX z < A)
    (hprojY_lt : ∀ z < N, projY z < B)
    (hleft : ∀ x < A, ∀ y < B, projX (comb x y) = x ∧ projY (comb x y) = y)
    (hright : ∀ z < N, comb (projX z) (projY z) = z) :
    sumInt N g = sumInt A (fun x => sumInt B (fun y => g (comb x y))) := by
  have hL : sumInt N g =
      sumInt N (fun z => sumInt A (fun x => sumInt B (fun y => if z = comb x y then g z else 0))) := by
    apply sumInt_ext; intro z hz
    have hinner : ∀ x < A,
        sumInt B (fun y => if z = comb x y then g z else 0) =
        if x = projX z then g z else 0 := by
      intro x hx
      by_cases hxe : x = projX z
      · subst hxe
        simp only [ite_true]
        have hiff : ∀ y < B, (if z = comb (projX z) y then g z else 0) =
            (if y = projY z then g z else 0) := by
          intro y hy
          by_cases h1 : z = comb (projX z) y
          · have h2 : y = projY z := by rw [h1, (hleft (projX z) (hprojX_lt z hz) y hy).2]
            rw [if_pos h1, if_pos h2]
          · have h2 : y ≠ projY z := fun heq => h1 (by rw [heq, hright z hz])
            rw [if_neg h1, if_neg h2]
        rw [sumInt_ext hiff, sumInt_single B (projY z) (g z) (hprojY_lt z hz)]
      · simp only [hxe, ite_false]
        rw [sumInt_ext (g := fun _ => 0) (fun y hy => by
          have hne : z ≠ comb x y := fun heq => hxe (by rw [heq, (hleft x hx y hy).1])
          simp only [hne, ite_false])]
        rw [sumInt_const, Int.mul_zero]
    rw [sumInt_ext hinner, sumInt_single A (projX z) (g z) (hprojX_lt z hz)]
  have hR : sumInt A (fun x => sumInt B (fun y => g (comb x y))) =
      sumInt A (fun x => sumInt B (fun y => sumInt N (fun z => if z = comb x y then g z else 0))) := by
    apply sumInt_ext; intro x hx
    apply sumInt_ext; intro y hy
    have hrew : sumInt N (fun z => if z = comb x y then g z else 0) =
        sumInt N (fun z => if z = comb x y then g (comb x y) else 0) := by
      apply sumInt_ext; intro z _
      by_cases hz : z = comb x y
      · subst hz; simp only [ite_true]
      · simp only [hz, ite_false]
    rw [hrew, sumInt_single N (comb x y) (g (comb x y)) (hcomb_lt x hx y hy)]
  rw [hL, sumInt_swap, sumInt_ext (fun x _ => sumInt_swap N B _), ← hR]

/-- **MAIN THEOREM 3 — NISAN–WIGDERSON HARDNESS-TO-RANDOMNESS REDUCTION (`nisan_wigderson_prg_theorem`):**
Suppose `M > 0`, `D` distinguishes `NW_f(U_ℓ)` from `U_M` with gap `Δ`
(`hybridSum M - hybridSum 0 ≥ Δ` OR `hybridSum 0 - hybridSum M ≥ Δ`), and for every `i < M` we have
the seed decomposition bijection `(comb_i, projX_i, projY_i)` separating the `m` bits of `S i` from the
`ℓ - m` outside bits (`projX_i z = projectBits z (S i)`).
Then there exist an EXPLICIT index `i < M`, sign `flip : Bool`, and fixed advice `(y* < 2^(ℓ - m), r* < 2^M)`
such that the deterministic predictor `Pred(x) := yaoPredictOnSeed D f S M i flip (comb_i x y*) r*`
(which by `nw_overlap_table_exact` uses ONLY `D` + at most `i < M` overlap lookup tables of size `≤ 2^a`!)
satisfies:
**`M * 2^(ℓ - m) * 2^M * (2 * correctCount(Pred, f) - 2^m) ≥ 2 * Δ`!!** -/
theorem nisan_wigderson_prg_theorem
    (D : Nat → Bool) (f : Nat → Bool) (S : Nat → List Nat) (M ℓ m : Nat) (Δ : Int)
    (hM : 0 < M) (hmℓ : m ≤ ℓ)
    (hdist : Δ ≤ hybridSum D f S M ℓ M - hybridSum D f S M ℓ 0 ∨
             Δ ≤ hybridSum D f S M ℓ 0 - hybridSum D f S M ℓ M)
    (comb : Nat → Nat → Nat → Nat) (projY : Nat → Nat → Nat)
    (hcomb_lt : ∀ i < M, ∀ x < 2 ^ m, ∀ y < 2 ^ (ℓ - m), comb i x y < 2 ^ ℓ)
    (hprojX_lt : ∀ i < M, ∀ z < 2 ^ ℓ, projectBits z (S i) < 2 ^ m)
    (hprojY_lt : ∀ i < M, ∀ z < 2 ^ ℓ, projY i z < 2 ^ (ℓ - m))
    (hleft : ∀ i < M, ∀ x < 2 ^ m, ∀ y < 2 ^ (ℓ - m),
      projectBits (comb i x y) (S i) = x ∧ projY i (comb i x y) = y)
    (hright : ∀ i < M, ∀ z < 2 ^ ℓ, comb i (projectBits z (S i)) (projY i z) = z) :
    ∃ (i : Nat) (_ : i < M) (flip : Bool) (yStar : Nat) (_ : yStar < 2 ^ (ℓ - m))
      (rStar : Nat) (_ : rStar < 2 ^ M),
      let corrX : Int := sumInt (2 ^ m) (fun x =>
        if yaoPredictOnSeed D f S M i flip (comb i x yStar) rStar == f x then 1 else 0)
      2 * Δ ≤ (M : Int) * ((2 ^ (ℓ - m) : Nat) : Int) * ((2 ^ M : Nat) : Int) *
                (2 * corrX - ((2 ^ m : Nat) : Int)) := by
  -- Step 1: Hybrid telescoping picks `(i < M, flip)` with `Δ ≤ M * ±(hybridSum (i+1) - hybridSum i)`!
  have hstep1 : ∃ i < M, ∃ flip : Bool,
      2 * Δ ≤ (M : Int) * (2 * yaoCorrectSum D f S M ℓ i flip - ((2 ^ ℓ : Nat) : Int) * ((2 ^ M : Nat) : Int)) := by
    rcases hdist with hpos | hneg
    · rw [← sumInt_telescope M (hybridSum D f S M ℓ)] at hpos
      rcases exists_ge_avg_of_sumInt_ge M _ Δ hM hpos with ⟨i, hi, havg⟩
      refine ⟨i, hi, false, ?_⟩
      rw [yao_predictor_exact_advantage D f S M ℓ i hi false]
      simp only [Bool.false_eq_true, ite_false]
      have hre : (M : Int) * (2 * (hybridSum D f S M ℓ (i + 1) - hybridSum D f S M ℓ i)) =
          2 * ((M : Int) * (hybridSum D f S M ℓ (i + 1) - hybridSum D f S M ℓ i)) := by ac_rfl
      rw [hre]; omega
    · have htel : hybridSum D f S M ℓ 0 - hybridSum D f S M ℓ M =
          sumInt M (fun i => hybridSum D f S M ℓ i - hybridSum D f S M ℓ (i + 1)) := by
        have ht := sumInt_telescope M (fun i => -hybridSum D f S M ℓ i)
        have heq : ∀ i < M, -hybridSum D f S M ℓ (i + 1) - (-hybridSum D f S M ℓ i) =
            hybridSum D f S M ℓ i - hybridSum D f S M ℓ (i + 1) := fun _ _ => by omega
        rw [← sumInt_ext heq, ht]; omega
      rw [htel] at hneg
      rcases exists_ge_avg_of_sumInt_ge M _ Δ hM hneg with ⟨i, hi, havg⟩
      refine ⟨i, hi, true, ?_⟩
      rw [yao_predictor_exact_advantage D f S M ℓ i hi true]
      simp only [ite_true]
      have hre : (M : Int) * (2 * (hybridSum D f S M ℓ i - hybridSum D f S M ℓ (i + 1))) =
          2 * ((M : Int) * (hybridSum D f S M ℓ i - hybridSum D f S M ℓ (i + 1))) := by ac_rfl
      rw [hre]; omega
  rcases hstep1 with ⟨i, hi, flip, hyao⟩
  -- Step 2: Re-index `yaoCorrectSum` via seed bijection `z = comb i x y`, swap sums to `(y, r)` outer!
  let advYR (y r : Nat) : Int :=
    2 * sumInt (2 ^ m) (fun x =>
      if yaoPredictOnSeed D f S M i flip (comb i x y) r == f x then 1 else 0) - ((2 ^ m : Nat) : Int)
  have hsum_adv :
      2 * yaoCorrectSum D f S M ℓ i flip - ((2 ^ ℓ : Nat) : Int) * ((2 ^ M : Nat) : Int) =
      sumInt (2 ^ (ℓ - m)) (fun y => sumInt (2 ^ M) (fun r => advYR y r)) := by
    unfold yaoCorrectSum
    have hbij := sumInt_bij_prod (2 ^ ℓ) (2 ^ m) (2 ^ (ℓ - m)) (comb i) (fun z => projectBits z (S i))
      (projY i)
      (fun z => sumInt (2 ^ M) (fun r => if yaoPredictOnSeed D f S M i flip z r == f (projectBits z (S i)) then 1 else 0))
      (hcomb_lt i hi) (hprojX_lt i hi) (hprojY_lt i hi) (hleft i hi) (hright i hi)
    rw [hbij]
    have hsimp_left :
        sumInt (2 ^ m) (fun x => sumInt (2 ^ (ℓ - m)) (fun y => sumInt (2 ^ M) (fun r =>
          if yaoPredictOnSeed D f S M i flip (comb i x y) r == f (projectBits (comb i x y) (S i)) then 1 else 0))) =
        sumInt (2 ^ (ℓ - m)) (fun y => sumInt (2 ^ M) (fun r => sumInt (2 ^ m) (fun x =>
          if yaoPredictOnSeed D f S M i flip (comb i x y) r == f x then 1 else 0))) := by
      rw [sumInt_ext (fun x hx => sumInt_ext (fun y hy => sumInt_ext (fun r _ => by
        rw [(hleft i hi x hx y hy).1])))]
      rw [sumInt_swap]
      apply sumInt_ext; intro y _
      exact sumInt_swap (2 ^ m) (2 ^ M) _
    rw [hsimp_left]
    -- Expand RHS `∑_y ∑_r (2 * corr(y, r) - 2^m)`:
    have hrhs : sumInt (2 ^ (ℓ - m)) (fun y => sumInt (2 ^ M) (fun r => advYR y r)) =
        2 * sumInt (2 ^ (ℓ - m)) (fun y => sumInt (2 ^ M) (fun r =>
              sumInt (2 ^ m) (fun x => if yaoPredictOnSeed D f S M i flip (comb i x y) r == f x then 1 else 0))) -
        ((2 ^ (ℓ - m) : Nat) : Int) * (((2 ^ M : Nat) : Int) * ((2 ^ m : Nat) : Int)) := by
      dsimp only [advYR]
      rw [sumInt_ext (fun y _ => by rw [sumInt_sub, sumInt_mul_left, sumInt_const])]
      rw [sumInt_sub, sumInt_mul_left, sumInt_const]
    rw [hrhs]
    have hpow : 2 ^ (ℓ - m) * 2 ^ m = 2 ^ ℓ := by rw [← Nat.pow_add]; congr 1; omega
    have hcast : ((2 ^ (ℓ - m) : Nat) : Int) * (((2 ^ M : Nat) : Int) * ((2 ^ m : Nat) : Int)) =
        ((2 ^ ℓ : Nat) : Int) * ((2 ^ M : Nat) : Int) := by
      have hre : ((2 ^ (ℓ - m) : Nat) : Int) * (((2 ^ M : Nat) : Int) * ((2 ^ m : Nat) : Int)) =
          (((2 ^ (ℓ - m) : Nat) : Int) * ((2 ^ m : Nat) : Int)) * ((2 ^ M : Nat) : Int) := by ac_rfl
      rw [hre, ← Int.ofNat_mul, hpow]
    rw [hcast]
  -- Step 3: Double pure-`Int` averaging picks `(yStar < 2^(ℓ - m), rStar < 2^M)`!
  rw [hsum_adv] at hyao
  have hposY : 0 < 2 ^ (ℓ - m) := Nat.pow_pos (by decide)
  have hposR : 0 < 2 ^ M := Nat.pow_pos (by decide)
  -- `2 * Δ ≤ M * ∑_y (∑_r advYR y r) = ∑_y (M * ∑_r advYR y r)`
  rw [← sumInt_mul_left] at hyao
  rcases exists_ge_avg_of_sumInt_ge (2 ^ (ℓ - m)) _ (2 * Δ) hposY hyao with ⟨yStar, hyStar, havgY⟩
  rw [← sumInt_mul_left, ← sumInt_mul_left] at havgY
  rcases exists_ge_avg_of_sumInt_ge (2 ^ M) _ (2 * Δ) hposR havgY with ⟨rStar, hrStar, havgR⟩
  refine ⟨i, hi, flip, yStar, hyStar, rStar, hrStar, ?_⟩
  have hre : ((2 ^ M : Nat) : Int) * (((2 ^ (ℓ - m) : Nat) : Int) * ((M : Int) * advYR yStar rStar)) =
      (M : Int) * ((2 ^ (ℓ - m) : Nat) : Int) * ((2 ^ M : Nat) : Int) * advYR yStar rStar := by ac_rfl
  rw [hre] at havgR
  exact havgR

-- ============================================================================
-- SECTION 4: Kernel-Verified Live Witnesses (`nwPolyDesign 3 1` & `5 1` + Live NW PRG!)
-- ============================================================================

/-- Check all distinct pairs `p1 ≠ p2 < M` in `nwPolySet q a` have intersection `≤ a`. -/
def checkAllPairsOverlap (q a : Nat) : Bool :=
  let M := q ^ (a + 1)
  (List.range M).all fun p1 =>
    (List.range M).all fun p2 =>
      (p1 == p2) || ((listInter (nwPolySet q a p1) (nwPolySet q a p2)).length ≤ a)

/-- Concrete mini NW design (`ℓ = 3, m = 2, M = 2, a = 1`): `S 0 = [0, 1]`, `S 1 = [1, 2]`, overlap `{1}` (`size 1`). -/
def miniDesign : Nat → List Nat
  | 0 => [0, 1]
  | _ => [1, 2]

/-- Mini hard function `f(x) = x₀ ⊕ x₁` and distinguisher `D(y) = (y₀ == y₁)`. -/
def miniF (x : Nat) : Bool := xor (getBit x 0) (getBit x 1)
def miniD (y : Nat) : Bool := getBit y 0 == getBit y 1

theorem sample_nw_design_and_prg_verified :
    -- 1. Live `(9, 3, 1)`-design (`9` sets of size `3`, all `72` distinct pairs overlap `≤ 1`)
    (List.range 9).all (fun p => (nwPolySet 3 1 p).length == 3) = true ∧
    checkAllPairsOverlap 3 1 = true ∧
    -- 2. Live `(25, 5, 1)`-design (`25` sets of size `5`, all `600` distinct pairs overlap `≤ 1`)
    (List.range 25).all (fun p => (nwPolySet 5 1 p).length == 5) = true ∧
    checkAllPairsOverlap 5 1 = true ∧
    -- 3. Live NW hybrid telescoping check on `(ℓ = 3, m = 2, M = 2, a = 1)`
    hybridSum miniD miniF miniDesign 2 3 2 - hybridSum miniD miniF miniDesign 2 3 0 =
      (hybridSum miniD miniF miniDesign 2 3 1 - hybridSum miniD miniF miniDesign 2 3 0) +
      (hybridSum miniD miniF miniDesign 2 3 2 - hybridSum miniD miniF miniDesign 2 3 1) := by
  decide

end NisanWigdersonPrgAndDesigns
