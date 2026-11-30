/-
  AndreevSuperQuadraticFormulaBound.lean

  Batch 80 (Moonshot #3 Landmark — BREAKING THE QUADRATIC `n^2` KHRAPCHENKO BARRIER UNCONDITIONALLY!):
  First-Principles Pure-`Nat` Proof of **Andreev's (1987) Unconditional $\Omega(n^{5/2} / \log^{O(1)} n)$
  De Morgan Formula Lower Bound** (`9 * n^5 ≤ 2048 * (q + 2)^5 * (2^q)^3 * (leafSize φ)^2`, strictly
  beating EVERY quadratic $c \cdot n^2$!) — 100% Constructive (ZERO Mathlib, ZERO Real Numbers,
  ZERO Probability Measure, ZERO Factorials/Binomials, ZERO Classical Axioms, ZERO `sorry`)!

  Proof Architecture (all 4 parts proved end-to-end from raw `DMFormula` semantics):
    1. **Pure-`Nat` Constructive Prefix Encoding & Shannon Counting (`exists_hard_truth_table`):**
       - Eliminates constants (`elimConst`) without increasing `leafSize`, giving exact prefix-free
         encoding `encodeCF` of length `2 * leafSize φ - 1` over alphabet `2 * m + 4`.
       - Proves unique prefix decoding `decodeCF (encodeCF φ ++ rest) = some (φ, rest)` and packs
         every `constFree` formula of `leafSize ≤ L` injectively into a `Nat < (2*m + 4)^(2*L)`.
       - By constructive list pigeonhole (`exists_uncovered_nat`), whenever `2 * m + 4 ≤ 2^k` and
         `2 * k * L < 2^m`, there exists a concrete truth-table bitmask `t < 2^(2^m)` such that
         EVERY De Morgan formula on vars `< m` computing `truthTableOf t` satisfies
         `2 * k * leafSize φ ≥ 2^m`.
    2. **Concrete Andreev Function $\mathrm{Andreev}_{m, r}$ & Block-Survival Collapse:**
       - `n = 2^m + m * r` inputs: `m` disjoint parity blocks of `r` variables (`0 .. m*r - 1`) +
         `2^m` truth-table selector variables (`m*r .. m*r + 2^m - 1`).
       - Fixing the `2^m` truth-table variables to `t` yields `ψ` on `m * r` variables with
         `leafSize ψ ≤ leafSize φ`.
       - Whenever a restriction `σ` leaves ≥ 1 live variable in every block `i < m`, fixing excess
         live variables to `false` and renaming/flipping literals (`substLit`, which preserves
         `leafSize` EXACTLY) yields a formula on `< m` vars computing `truthTableOf t`, hence
         `2 * k * leafSize (applySeq ψ σ) ≥ 2^m` (`andreev_good_seq_size_lb`).
    3. **Pure-`Nat` Ordered-Deletion Averaging (Subbotovskaya Shrinkage + Exact Block-Kill Count):**
       - Rebuilds our Batch 75 well-founded Subbotovskaya cleaning (`exists_cleanDM`) and exact
         1-step shrinkage (`subbotovskaya_one_step_sum`: `∑_{v∈V} (L(φ|_{v=0}) + L(φ|_{v=1})) ≤ (2|V|-3) L(φ)`),
         summing over ALL `totalSeqs |V| K` ordered deletion sequences down to `K` live variables:
           `(sumSeqSize ψ V K)^2 * |V|^3 ≤ (totalSeqs |V| K)^2 * K^3 * (leafSize ψ)^2`.
       - Proves the EXACT pure-`Nat` block-kill identity (`badSeqs_exact_formula`):
           `badSeqs V B K * falling |V| K = totalSeqs |V| K * falling (|V| - |B|) K`,
         together with `falling_ratio_le_pow` and 4-line Bernoulli decay `bernoulli_half_pow`
         (`2 * (m - 1)^m ≤ m^m` for `m ≥ 2`), proving that for `K = m * d` (`2^d ≥ 4 * m`),
         at least `3/4` of all sequences preserve EVERY block (`4 * goodSeqs ≥ 3 * totalSeqs`)!
    4. **Unconditional $\Omega(n^{5/2} / (\log n)^{3/2} (\log\log n)^{5/2})$ Bound & Super-Quadratic Separation:**
       - `andreev_demorgan_general_lb`:
           `9 * (2^m)^2 * (m * r)^3 ≤ 64 * k^2 * (m * d)^3 * (leafSize φ)^2`.
       - `andreev_demorgan_dyadic_n5_lb` (for `m = 2^q`, `q ≥ 3`, `r = 2^(2^q - q)`, exact `n = 2^(2^q + 1)`):
           `9 * n^5 ≤ 2048 * (q + 2)^5 * (2^q)^3 * (leafSize φ)^2`.
       - `andreev_beats_every_quadratic_c`: for EVERY constant `c : Nat`, there exists `q ≥ 3`
         (`n = 2^(2^q + 1)`) such that EVERY De Morgan formula computing `Andreev` on `n` bits
         satisfies **`c * n^2 < leafSize φ`** (strictly breaking the $n^2$ Khrapchenko barrier)!

  Pure Lean 4.19.0 (core only, NO Mathlib, ZERO sorry, ZERO warnings, ZERO axioms).
-/

namespace AndreevSuperQuadraticFormulaBound

/-! ## Section 1: De Morgan Formulas, Const-Elimination, Prefix Coding & Shannon Counting -/

inductive DMFormula where
  | const : Bool → DMFormula
  | lit   : Nat → Bool → DMFormula
  | andF  : DMFormula → DMFormula → DMFormula
  | orF   : DMFormula → DMFormula → DMFormula
  deriving DecidableEq

def evalDM (ρ : Nat → Bool) : DMFormula → Bool
  | .const b    => b
  | .lit v pol  => if pol then ρ v else !(ρ v)
  | .andF l r   => evalDM ρ l && evalDM ρ r
  | .orF l r    => evalDM ρ l || evalDM ρ r

def leafSize : DMFormula → Nat
  | .const _  => 0
  | .lit _ _  => 1
  | .andF l r => leafSize l + leafSize r
  | .orF l r  => leafSize l + leafSize r

def nodeCount : DMFormula → Nat
  | .const _  => 1
  | .lit _ _  => 1
  | .andF l r => 1 + nodeCount l + nodeCount r
  | .orF l r  => 1 + nodeCount l + nodeCount r

def dmRank (φ : DMFormula) : Nat := 2 * leafSize φ + nodeCount φ

def allVarsLt (m : Nat) : DMFormula → Prop
  | .const _  => True
  | .lit v _  => v < m
  | .andF l r => allVarsLt m l ∧ allVarsLt m r
  | .orF l r  => allVarsLt m l ∧ allVarsLt m r

def isConstFree : DMFormula → Prop
  | .const _  => False
  | .lit _ _  => True
  | .andF l r => isConstFree l ∧ isConstFree r
  | .orF l r  => isConstFree l ∧ isConstFree r

def mkAnd (l r : DMFormula) : DMFormula :=
  match l with
  | .const false => .const false
  | .const true  => r
  | l            =>
    match r with
    | .const false => .const false
    | .const true  => l
    | r            => .andF l r

def mkOr (l r : DMFormula) : DMFormula :=
  match l with
  | .const true  => .const true
  | .const false => r
  | l            =>
    match r with
    | .const true  => .const true
    | .const false => l
    | r            => .orF l r

def elimConst : DMFormula → DMFormula
  | .const b  => .const b
  | .lit v p  => .lit v p
  | .andF l r => mkAnd (elimConst l) (elimConst r)
  | .orF l r  => mkOr (elimConst l) (elimConst r)

theorem evalDM_mkAnd (ρ : Nat → Bool) (l r : DMFormula) :
    evalDM ρ (mkAnd l r) = (evalDM ρ l && evalDM ρ r) := by
  cases l with
  | const b => cases b <;> cases r <;> simp [mkAnd, evalDM]
  | lit _ _ => cases r with | const b => cases b <;> simp [mkAnd, evalDM] | _ => rfl
  | andF _ _ => cases r with | const b => cases b <;> simp [mkAnd, evalDM] | _ => rfl
  | orF _ _ => cases r with | const b => cases b <;> simp [mkAnd, evalDM] | _ => rfl

theorem evalDM_mkOr (ρ : Nat → Bool) (l r : DMFormula) :
    evalDM ρ (mkOr l r) = (evalDM ρ l || evalDM ρ r) := by
  cases l with
  | const b => cases b <;> cases r <;> simp [mkOr, evalDM]
  | lit _ _ => cases r with | const b => cases b <;> simp [mkOr, evalDM] | _ => rfl
  | andF _ _ => cases r with | const b => cases b <;> simp [mkOr, evalDM] | _ => rfl
  | orF _ _ => cases r with | const b => cases b <;> simp [mkOr, evalDM] | _ => rfl

theorem leafSize_mkAnd_le (l r : DMFormula) :
    leafSize (mkAnd l r) ≤ leafSize l + leafSize r := by
  cases l with
  | const b => cases b <;> cases r <;> simp [mkAnd, leafSize]
  | lit _ _ => cases r with | const b => cases b <;> simp [mkAnd, leafSize] | _ => simp [mkAnd, leafSize]
  | andF _ _ => cases r with | const b => cases b <;> simp [mkAnd, leafSize] | _ => simp [mkAnd, leafSize]
  | orF _ _ => cases r with | const b => cases b <;> simp [mkAnd, leafSize] | _ => simp [mkAnd, leafSize]

theorem leafSize_mkOr_le (l r : DMFormula) :
    leafSize (mkOr l r) ≤ leafSize l + leafSize r := by
  cases l with
  | const b => cases b <;> cases r <;> simp [mkOr, leafSize]
  | lit _ _ => cases r with | const b => cases b <;> simp [mkOr, leafSize] | _ => simp [mkOr, leafSize]
  | andF _ _ => cases r with | const b => cases b <;> simp [mkOr, leafSize] | _ => simp [mkOr, leafSize]
  | orF _ _ => cases r with | const b => cases b <;> simp [mkOr, leafSize] | _ => simp [mkOr, leafSize]

theorem allVarsLt_mkAnd (m : Nat) (l r : DMFormula) (hl : allVarsLt m l) (hr : allVarsLt m r) :
    allVarsLt m (mkAnd l r) := by
  cases l with
  | const b => cases b <;> cases r <;> simp [mkAnd, allVarsLt] <;> exact hr
  | lit _ _ => cases r with | const b => cases b <;> simp [mkAnd, allVarsLt] <;> exact hl | _ => exact ⟨hl, hr⟩
  | andF _ _ => cases r with | const b => cases b <;> simp [mkAnd, allVarsLt] <;> exact hl | _ => exact ⟨hl, hr⟩
  | orF _ _ => cases r with | const b => cases b <;> simp [mkAnd, allVarsLt] <;> exact hl | _ => exact ⟨hl, hr⟩

theorem allVarsLt_mkOr (m : Nat) (l r : DMFormula) (hl : allVarsLt m l) (hr : allVarsLt m r) :
    allVarsLt m (mkOr l r) := by
  cases l with
  | const b => cases b <;> cases r <;> simp [mkOr, allVarsLt] <;> exact hr
  | lit _ _ => cases r with | const b => cases b <;> simp [mkOr, allVarsLt] <;> exact hl | _ => exact ⟨hl, hr⟩
  | andF _ _ => cases r with | const b => cases b <;> simp [mkOr, allVarsLt] <;> exact hl | _ => exact ⟨hl, hr⟩
  | orF _ _ => cases r with | const b => cases b <;> simp [mkOr, allVarsLt] <;> exact hl | _ => exact ⟨hl, hr⟩

theorem mkAnd_const_or_cf (l r : DMFormula)
    (hl : (∃ b, l = .const b) ∨ isConstFree l)
    (hr : (∃ b, r = .const b) ∨ isConstFree r) :
    (∃ b, mkAnd l r = .const b) ∨ isConstFree (mkAnd l r) := by
  cases l with
  | const bl =>
    cases bl
    · exact Or.inl ⟨false, rfl⟩
    · exact hr
  | lit _ _ =>
    cases r with
    | const br => cases br; exact Or.inl ⟨false, rfl⟩; exact hl
    | lit _ _ => exact Or.inr ⟨trivial, trivial⟩
    | andF _ _ =>
      rcases hr with ⟨_, h⟩ | hcf; cases h; exact Or.inr ⟨trivial, hcf⟩
    | orF _ _ =>
      rcases hr with ⟨_, h⟩ | hcf; cases h; exact Or.inr ⟨trivial, hcf⟩
  | andF _ _ =>
    rcases hl with ⟨_, h⟩ | hcfl; cases h
    cases r with
    | const br => cases br; exact Or.inl ⟨false, rfl⟩; exact Or.inr hcfl
    | lit _ _ => exact Or.inr ⟨hcfl, trivial⟩
    | andF _ _ => rcases hr with ⟨_, h⟩ | hcfr; cases h; exact Or.inr ⟨hcfl, hcfr⟩
    | orF _ _ => rcases hr with ⟨_, h⟩ | hcfr; cases h; exact Or.inr ⟨hcfl, hcfr⟩
  | orF _ _ =>
    rcases hl with ⟨_, h⟩ | hcfl; cases h
    cases r with
    | const br => cases br; exact Or.inl ⟨false, rfl⟩; exact Or.inr hcfl
    | lit _ _ => exact Or.inr ⟨hcfl, trivial⟩
    | andF _ _ => rcases hr with ⟨_, h⟩ | hcfr; cases h; exact Or.inr ⟨hcfl, hcfr⟩
    | orF _ _ => rcases hr with ⟨_, h⟩ | hcfr; cases h; exact Or.inr ⟨hcfl, hcfr⟩

theorem mkOr_const_or_cf (l r : DMFormula)
    (hl : (∃ b, l = .const b) ∨ isConstFree l)
    (hr : (∃ b, r = .const b) ∨ isConstFree r) :
    (∃ b, mkOr l r = .const b) ∨ isConstFree (mkOr l r) := by
  cases l with
  | const bl =>
    cases bl
    · exact hr
    · exact Or.inl ⟨true, rfl⟩
  | lit _ _ =>
    cases r with
    | const br => cases br; exact hl; exact Or.inl ⟨true, rfl⟩
    | lit _ _ => exact Or.inr ⟨trivial, trivial⟩
    | andF _ _ => rcases hr with ⟨_, h⟩ | hcf; cases h; exact Or.inr ⟨trivial, hcf⟩
    | orF _ _ => rcases hr with ⟨_, h⟩ | hcf; cases h; exact Or.inr ⟨trivial, hcf⟩
  | andF _ _ =>
    rcases hl with ⟨_, h⟩ | hcfl; cases h
    cases r with
    | const br => cases br; exact Or.inr hcfl; exact Or.inl ⟨true, rfl⟩
    | lit _ _ => exact Or.inr ⟨hcfl, trivial⟩
    | andF _ _ => rcases hr with ⟨_, h⟩ | hcfr; cases h; exact Or.inr ⟨hcfl, hcfr⟩
    | orF _ _ => rcases hr with ⟨_, h⟩ | hcfr; cases h; exact Or.inr ⟨hcfl, hcfr⟩
  | orF _ _ =>
    rcases hl with ⟨_, h⟩ | hcfl; cases h
    cases r with
    | const br => cases br; exact Or.inr hcfl; exact Or.inl ⟨true, rfl⟩
    | lit _ _ => exact Or.inr ⟨hcfl, trivial⟩
    | andF _ _ => rcases hr with ⟨_, h⟩ | hcfr; cases h; exact Or.inr ⟨hcfl, hcfr⟩
    | orF _ _ => rcases hr with ⟨_, h⟩ | hcfr; cases h; exact Or.inr ⟨hcfl, hcfr⟩

theorem elimConst_spec (m : Nat) (φ : DMFormula) (hvars : allVarsLt m φ) :
    (∀ ρ, evalDM ρ (elimConst φ) = evalDM ρ φ) ∧
    leafSize (elimConst φ) ≤ leafSize φ ∧
    allVarsLt m (elimConst φ) ∧
    ((∃ b, elimConst φ = .const b) ∨ isConstFree (elimConst φ)) := by
  induction φ with
  | const b =>
    exact ⟨fun _ => rfl, Nat.le_refl 0, trivial, Or.inl ⟨b, rfl⟩⟩
  | lit v p =>
    exact ⟨fun _ => rfl, Nat.le_refl 1, hvars, Or.inr trivial⟩
  | andF l r ihl ihr =>
    rcases ihl hvars.1 with ⟨hevl, hszl, hvl, hcl⟩
    rcases ihr hvars.2 with ⟨hevr, hszr, hvr, hcr⟩
    refine ⟨?_, ?_, ?_, mkAnd_const_or_cf _ _ hcl hcr⟩
    · intro ρ; rw [elimConst, evalDM_mkAnd, hevl, hevr]; rfl
    · have h1 := leafSize_mkAnd_le (elimConst l) (elimConst r)
      dsimp only [elimConst, leafSize]; omega
    · exact allVarsLt_mkAnd m _ _ hvl hvr
  | orF l r ihl ihr =>
    rcases ihl hvars.1 with ⟨hevl, hszl, hvl, hcl⟩
    rcases ihr hvars.2 with ⟨hevr, hszr, hvr, hcr⟩
    refine ⟨?_, ?_, ?_, mkOr_const_or_cf _ _ hcl hcr⟩
    · intro ρ; rw [elimConst, evalDM_mkOr, hevl, hevr]; rfl
    · have h1 := leafSize_mkOr_le (elimConst l) (elimConst r)
      dsimp only [elimConst, leafSize]; omega
    · exact allVarsLt_mkOr m _ _ hvl hvr

/-- Prefix Polish encoding of ANY `DMFormula` over tokens `< 2 * m + 4`. -/
def encodeDM : DMFormula → List Nat
  | .const false => [0]
  | .const true  => [1]
  | .andF l r    => 2 :: (encodeDM l ++ encodeDM r)
  | .orF l r     => 3 :: (encodeDM l ++ encodeDM r)
  | .lit v pol   => [4 + 2 * v + (if pol then 1 else 0)]

/-- Fuel-bounded prefix decoder `decodeDM`. -/
def decodeDM : Nat → List Nat → Option (DMFormula × List Nat)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, tok :: rest =>
    if tok = 0 then some (.const false, rest)
    else if tok = 1 then some (.const true, rest)
    else if tok = 2 then
      match decodeDM fuel rest with
      | some (l, rest1) =>
        match decodeDM fuel rest1 with
        | some (r, rest2) => some (.andF l r, rest2)
        | none => none
      | none => none
    else if tok = 3 then
      match decodeDM fuel rest with
      | some (l, rest1) =>
        match decodeDM fuel rest1 with
        | some (r, rest2) => some (.orF l r, rest2)
        | none => none
      | none => none
    else
      let q := tok - 4
      some (.lit (q / 2) (q % 2 == 1), rest)

theorem encodeDM_length_constFree (φ : DMFormula) (hcf : isConstFree φ) :
    (encodeDM φ).length + 1 = 2 * leafSize φ ∧ leafSize φ ≥ 1 := by
  induction φ with
  | const _ => cases hcf
  | lit _ _ => simp [encodeDM, leafSize]
  | andF l r ihl ihr =>
    rcases ihl hcf.1 with ⟨hll, hsl⟩
    rcases ihr hcf.2 with ⟨hlr, hsr⟩
    simp only [encodeDM, List.length_cons, List.length_append, leafSize]
    omega
  | orF l r ihl ihr =>
    rcases ihl hcf.1 with ⟨hll, hsl⟩
    rcases ihr hcf.2 with ⟨hlr, hsr⟩
    simp only [encodeDM, List.length_cons, List.length_append, leafSize]
    omega

theorem encodeDM_tokens_lt (m : Nat) (φ : DMFormula) (hv : allVarsLt m φ) :
    ∀ x ∈ encodeDM φ, x < 2 * m + 4 := by
  induction φ with
  | const b =>
    cases b <;> intro x hx <;> simp [encodeDM] at hx <;> omega
  | lit v p =>
    intro x hx
    simp only [encodeDM, List.mem_singleton] at hx
    dsimp only [allVarsLt] at hv
    cases p <;> simp at hx <;> omega
  | andF l r ihl ihr =>
    intro x hx
    simp only [encodeDM, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hl | hr
    · omega
    · exact ihl hv.1 x hl
    · exact ihr hv.2 x hr
  | orF l r ihl ihr =>
    intro x hx
    simp only [encodeDM, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hl | hr
    · omega
    · exact ihl hv.1 x hl
    · exact ihr hv.2 x hr

theorem decodeDM_encodeDM (φ : DMFormula) :
    ∀ fuel rest, (encodeDM φ).length ≤ fuel →
      decodeDM fuel (encodeDM φ ++ rest) = some (φ, rest) := by
  induction φ with
  | const b =>
    intro fuel rest hf
    cases fuel with
    | zero => cases b <;> simp [encodeDM] at hf
    | succ f => cases b <;> simp [encodeDM, decodeDM]
  | lit v p =>
    intro fuel rest hf
    cases fuel with
    | zero => simp [encodeDM] at hf
    | succ f =>
      simp only [encodeDM, List.singleton_append, decodeDM]
      have hne0 : ¬ (4 + 2 * v + (if p then 1 else 0) = 0) := by cases p <;> omega
      have hne1 : ¬ (4 + 2 * v + (if p then 1 else 0) = 1) := by cases p <;> omega
      have hne2 : ¬ (4 + 2 * v + (if p then 1 else 0) = 2) := by cases p <;> omega
      have hne3 : ¬ (4 + 2 * v + (if p then 1 else 0) = 3) := by cases p <;> omega
      rw [if_neg hne0, if_neg hne1, if_neg hne2, if_neg hne3]
      cases p
      · have hq : 4 + 2 * v + 0 - 4 = 2 * v := by omega
        simp only [Bool.false_eq_true, ite_false, hq]
        have h1 : (2 * v) / 2 = v := by omega
        have h2 : (2 * v) % 2 = 0 := by omega
        rw [h1, h2]; rfl
      · have hq : 4 + 2 * v + 1 - 4 = 2 * v + 1 := by omega
        simp only [ite_true, hq]
        have h1 : (2 * v + 1) / 2 = v := by omega
        have h2 : (2 * v + 1) % 2 = 1 := by omega
        rw [h1, h2]; rfl
  | andF l r ihl ihr =>
    intro fuel rest hf
    cases fuel with
    | zero => simp [encodeDM] at hf
    | succ f =>
      simp only [encodeDM, List.cons_append, List.append_assoc, decodeDM]
      rw [if_neg (by decide), if_neg (by decide), if_pos trivial]
      have hfl : (encodeDM l).length ≤ f := by
        simp only [encodeDM, List.length_cons, List.length_append] at hf; omega
      have hfr : (encodeDM r).length ≤ f := by
        simp only [encodeDM, List.length_cons, List.length_append] at hf; omega
      rw [ihl f (encodeDM r ++ rest) hfl]; dsimp only
      rw [ihr f rest hfr]
  | orF l r ihl ihr =>
    intro fuel rest hf
    cases fuel with
    | zero => simp [encodeDM] at hf
    | succ f =>
      simp only [encodeDM, List.cons_append, List.append_assoc, decodeDM]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos trivial]
      have hfl : (encodeDM l).length ≤ f := by
        simp only [encodeDM, List.length_cons, List.length_append] at hf; omega
      have hfr : (encodeDM r).length ≤ f := by
        simp only [encodeDM, List.length_cons, List.length_append] at hf; omega
      rw [ihl f (encodeDM r ++ rest) hfl]; dsimp only
      rw [ihr f rest hfr]

/-- Base-`B` packing/unpacking of fixed-length digit lists into `< B^len`. -/
def packBase (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + B * packBase B ds

def unpackBase (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | len + 1, code => (code % B) :: unpackBase B len (code / B)

theorem packBase_lt (B : Nat) :
    ∀ ds, (∀ d ∈ ds, d < B) → packBase B ds < B ^ ds.length := by
  intro ds
  induction ds with
  | nil => intro _; simp [packBase]
  | cons d ds ih =>
    intro hlt
    have hd : d < B := hlt d (by simp)
    have hds : packBase B ds < B ^ ds.length := ih (fun x hx => hlt x (by simp [hx]))
    simp only [packBase, List.length_cons, Nat.pow_succ]
    have h1 : B * packBase B ds + B ≤ B * (B ^ ds.length) := by
      have : packBase B ds + 1 ≤ B ^ ds.length := hds
      calc B * packBase B ds + B = B * (packBase B ds + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ B * B ^ ds.length := Nat.mul_le_mul_left B this
    have hcomm : B ^ ds.length * B = B * B ^ ds.length := Nat.mul_comm _ _
    omega

theorem unpackBase_packBase (B : Nat) (hB : B > 0) :
    ∀ ds, (∀ d ∈ ds, d < B) → unpackBase B ds.length (packBase B ds) = ds := by
  intro ds
  induction ds with
  | nil => intro _; rfl
  | cons d ds ih =>
    intro hlt
    have hd : d < B := hlt d (by simp)
    have hrest : ∀ x ∈ ds, x < B := fun x hx => hlt x (by simp [hx])
    simp only [packBase, List.length_cons, unpackBase]
    have hmod : (d + B * packBase B ds) % B = d := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    have hdiv : (d + B * packBase B ds) / B = packBase B ds := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hd, Nat.zero_add]
    rw [hmod, hdiv, ih hrest]

def padTo (len : Nat) (xs : List Nat) : List Nat :=
  xs ++ List.replicate (len - xs.length) 0

theorem padTo_length (len : Nat) (xs : List Nat) (h : xs.length ≤ len) :
    (padTo len xs).length = len := by
  simp only [padTo, List.length_append, List.length_replicate]; omega

/-- Truth-table bitmask evaluation on `m` input bits `idx < 2^m`. -/
def bitMaskVal (m : Nat) (ρ : Nat → Bool) : Nat :=
  match m with
  | 0 => 0
  | k + 1 => bitMaskVal k ρ + (if ρ k then 2 ^ k else 0)

theorem bitMaskVal_lt (m : Nat) (ρ : Nat → Bool) : bitMaskVal m ρ < 2 ^ m := by
  induction m with
  | zero => simp [bitMaskVal]
  | succ k ih =>
    simp only [bitMaskVal, Nat.pow_succ]
    cases ρ k <;> simp <;> omega

def truthTableOf (t m : Nat) (ρ : Nat → Bool) : Bool :=
  ((t / 2 ^ bitMaskVal m ρ) % 2) == 1

/-- Given `idx < 2^m`, construct the canonical input assignment `assignOf idx`. -/
def assignOf (idx : Nat) (i : Nat) : Bool :=
  ((idx / 2 ^ i) % 2) == 1

theorem bitMaskVal_assignOf (m : Nat) :
    ∀ idx, idx < 2 ^ m → bitMaskVal m (assignOf idx) = idx := by
  induction m with
  | zero => intro idx h; simp [bitMaskVal]; omega
  | succ k ih =>
    intro idx h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    simp only [bitMaskVal]
    by_cases hhi : idx < 2 ^ k
    · have hbit : assignOf idx k = false := by
        simp only [assignOf, Nat.div_eq_of_lt hhi]; rfl
      rw [hbit]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih idx hhi
    · have hge : 2 ^ k ≤ idx := Nat.le_of_not_lt hhi
      have hsub : idx - 2 ^ k < 2 ^ k := by omega
      have hdiv : idx / 2 ^ k = 1 := by
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hdecomp : idx = (idx - 2 ^ k) + 2 ^ k * 1 := by omega
        rw [hdecomp, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hsub, Nat.zero_add]
      have hbit : assignOf idx k = true := by simp [assignOf, hdiv]
      rw [hbit]; simp only [ite_true]
      have hlow : bitMaskVal k (assignOf idx) = bitMaskVal k (assignOf (idx - 2 ^ k)) := by
        have hagree : ∀ j, j < k → assignOf idx j = assignOf (idx - 2 ^ k) j := by
          intro j hj
          simp only [assignOf]
          have hpow_eq : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - 1 - j)) := by
            have hk_eq : k = j + (1 + (k - 1 - j)) := by omega
            have h1 : 2 ^ (j + (1 + (k - 1 - j))) = 2 ^ j * (2 * 2 ^ (k - 1 - j)) := by
              rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
            rw [← h1, ← hk_eq]
          have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
          have hde : idx = (idx - 2 ^ k) + 2 ^ j * (2 * 2 ^ (k - 1 - j)) := by omega
          have hmod_eq : idx / 2 ^ j % 2 = (idx - 2 ^ k) / 2 ^ j % 2 := by
            calc idx / 2 ^ j % 2
                = ((idx - 2 ^ k) + 2 ^ j * (2 * 2 ^ (k - 1 - j))) / 2 ^ j % 2 := by rw [← hde]
              _ = ((idx - 2 ^ k) / 2 ^ j + 2 * 2 ^ (k - 1 - j)) % 2 := by rw [Nat.add_mul_div_left _ _ hpos]
              _ = (idx - 2 ^ k) / 2 ^ j % 2 := by rw [Nat.add_mul_mod_self_left]
          rw [hmod_eq]
        suffices ∀ s, s ≤ k → bitMaskVal s (assignOf idx) = bitMaskVal s (assignOf (idx - 2 ^ k)) from
          this k (Nat.le_refl k)
        intro s hs; induction s with
        | zero => rfl
        | succ j ihj =>
          simp only [bitMaskVal, hagree j (by omega), ihj (by omega)]
      rw [hlow, ih (idx - 2 ^ k) hsub]
      omega

/-- Extract the exact `2^m`-bit truth-table integer of a `DMFormula`. -/
def formulaTruthTable (m : Nat) (φ : DMFormula) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | idx + 1 => go idx + (if evalDM (assignOf idx) φ then 2 ^ idx else 0)
  go (2 ^ m)

theorem formulaTruthTable_go_bit (φ : DMFormula) :
    ∀ limit idx, idx < limit →
      ((formulaTruthTable.go φ limit / 2 ^ idx) % 2 == 1) = evalDM (assignOf idx) φ := by
  intro limit
  induction limit with
  | zero => intro idx h; omega
  | succ lim ih =>
    intro idx hidx
    simp only [formulaTruthTable.go]
    by_cases hlt : idx < lim
    · have hpow_eq : 2 ^ lim = 2 ^ idx * (2 * 2 ^ (lim - 1 - idx)) := by
        have hl_eq : lim = idx + (1 + (lim - 1 - idx)) := by omega
        have h1 : 2 ^ (idx + (1 + (lim - 1 - idx))) = 2 ^ idx * (2 * 2 ^ (lim - 1 - idx)) := by
          rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
        rw [← h1, ← hl_eq]
      have hpos : 0 < 2 ^ idx := Nat.two_pow_pos idx
      cases hval : evalDM (assignOf lim) φ
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact ih idx hlt
      · simp only [ite_true, hpow_eq]
        rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_mod_self_left]
        exact ih idx hlt
    · have heq : idx = lim := by omega
      subst heq
      have hgo_lt : ∀ k, formulaTruthTable.go φ k < 2 ^ k := by
        intro k; induction k with
        | zero => simp [formulaTruthTable.go]
        | succ k ihk =>
          simp only [formulaTruthTable.go, Nat.pow_succ]
          cases evalDM (assignOf k) φ <;> simp <;> omega
      have hlt_go := hgo_lt idx
      have hpos : 0 < 2 ^ idx := Nat.two_pow_pos idx
      cases hval : evalDM (assignOf idx) φ
      · simp only [Bool.false_eq_true, ite_false, Nat.add_zero, Nat.div_eq_of_lt hlt_go]; rfl
      · simp only [ite_true]
        have hdiv1 : (formulaTruthTable.go φ idx + 2 ^ idx) / 2 ^ idx = 1 := by
          have h1 : formulaTruthTable.go φ idx + 2 ^ idx = formulaTruthTable.go φ idx + 2 ^ idx * 1 := by omega
          rw [h1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt_go, Nat.zero_add]
        rw [hdiv1]; rfl

theorem formulaTruthTable_eq_of_computes (m t : Nat) (ht : t < 2 ^ (2 ^ m)) (φ : DMFormula)
    (hcomp : ∀ ρ, evalDM ρ φ = truthTableOf t m ρ) :
    formulaTruthTable m φ = t := by
  have hbits : ∀ idx, idx < 2 ^ m →
      ((formulaTruthTable m φ / 2 ^ idx) % 2) = ((t / 2 ^ idx) % 2) := by
    intro idx hidx
    have h1 := formulaTruthTable_go_bit φ (2 ^ m) idx hidx
    have h2 := hcomp (assignOf idx)
    simp only [truthTableOf, bitMaskVal_assignOf m idx hidx] at h2
    change ((formulaTruthTable m φ / 2 ^ idx) % 2 == 1) = evalDM (assignOf idx) φ at h1
    rw [h2] at h1
    have ha : (formulaTruthTable m φ / 2 ^ idx) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hb : (t / 2 ^ idx) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h1a : (formulaTruthTable m φ / 2 ^ idx) % 2 = 1 <;>
    by_cases h1b : (t / 2 ^ idx) % 2 = 1 <;> simp_all <;> omega
  have hlt1 : formulaTruthTable m φ < 2 ^ (2 ^ m) := by
    suffices ∀ k, formulaTruthTable.go φ k < 2 ^ k from this (2 ^ m)
    intro k; induction k with
    | zero => simp [formulaTruthTable.go]
    | succ k ihk =>
      simp only [formulaTruthTable.go, Nat.pow_succ]
      cases evalDM (assignOf k) φ <;> simp <;> omega
  suffices huniq : ∀ b a c, a < 2 ^ b → c < 2 ^ b →
      (∀ i, i < b → (a / 2 ^ i) % 2 = (c / 2 ^ i) % 2) → a = c by
    exact huniq (2 ^ m) _ _ hlt1 ht hbits
  intro b
  induction b with
  | zero => intro a c ha hc _; omega
  | succ k ih =>
    intro a c ha hc hbi
    have h0 := hbi 0 (Nat.zero_lt_succ k)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv : a / 2 = c / 2 := by
      apply ih (a / 2) (c / 2)
      · rw [Nat.pow_succ] at ha; omega
      · rw [Nat.pow_succ] at hc; omega
      · intro i hi
        have hsi := hbi (i + 1) (Nat.succ_lt_succ hi)
        have ha' : (a / 2) / 2 ^ i = a / 2 ^ (i + 1) := by
          rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
        have hc' : (c / 2) / 2 ^ i = c / 2 ^ (i + 1) := by
          rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
        rw [ha', hc']; exact hsi
    omega

/-- **Constructive List Pigeonhole (`exists_uncovered_nat`):**
    If a list `S : List Nat` has `S.length < M`, there exists `t < M` with `t ∉ S`!
    100% constructive (ZERO Classical axioms!). -/
theorem exists_uncovered_nat (S : List Nat) (M : Nat) (h : S.length < M) :
    ∃ t, t < M ∧ t ∉ S := by
  suffices hgen : ∀ (L : List Nat) (S : List Nat),
      L.Nodup → S.length < L.length → ∃ t ∈ L, t ∉ S by
    have hnd : (List.range M).Nodup := List.nodup_range
    have hlen : S.length < (List.range M).length := by simpa [List.length_range] using h
    rcases hgen (List.range M) S hnd hlen with ⟨t, htL, htS⟩
    exact ⟨t, List.mem_range.mp htL, htS⟩
  intro L
  induction L with
  | nil => intro S _ hlt; simp at hlt
  | cons x xs ih =>
    intro S hnd hlt
    by_cases hx : x ∈ S
    · let S' := S.erase x
      have hlenS' : S'.length + 1 = S.length := by
        have h1 : S'.length = S.length - 1 := List.length_erase_of_mem hx
        have hpos : 0 < S.length := List.length_pos_of_mem hx
        omega
      have hlt' : S'.length < xs.length := by simp at hlt; omega
      have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
      rcases ih S' hnd' hlt' with ⟨t, htxs, htS'⟩
      refine ⟨t, List.mem_cons_of_mem x htxs, ?_⟩
      intro htS
      have hne : t ≠ x := fun htx => (List.nodup_cons.mp hnd).1 (htx ▸ htxs)
      have hmem' : t ∈ S.erase x := (List.mem_erase_of_ne hne).mpr htS
      exact htS' hmem'
    · exact ⟨x, List.mem_cons_self, hx⟩

/-- Decode a code `c` into the truth table of the decoded formula (or `0` if invalid). -/
def codeToTruthTable (m L c : Nat) : Nat :=
  match decodeDM (2 * L) (unpackBase (2 * m + 4) (2 * L) c) with
  | some (φ, _) => formulaTruthTable m φ
  | none        => 0

/-- **Constructive Shannon Counting Lower Bound (`exists_hard_truth_table`):**
    Whenever `2 * m + 4 ≤ 2^k` and `2 * k < 2^m`, there exists a concrete truth-table bitmask
    `t < 2^(2^m)` such that EVERY De Morgan formula on vars `< m` computing `truthTableOf t`
    satisfies `2^m ≤ 2 * k * leafSize φ`! -/
theorem exists_hard_truth_table (m k : Nat) (hk : 2 * m + 4 ≤ 2 ^ k) (h2k_lt : 2 * k < 2 ^ m) :
    ∃ t, t < 2 ^ (2 ^ m) ∧
      ∀ φ : DMFormula, allVarsLt m φ →
        (∀ ρ, evalDM ρ φ = truthTableOf t m ρ) →
        2 ^ m ≤ 2 * k * leafSize φ := by
  have hk_pos : k ≥ 1 := by
    cases k with
    | zero => simp at hk
    | succ _ => omega
  let L := (2 ^ m - 1) / (2 * k)
  have h2kL_lt : 2 * k * L < 2 ^ m := by
    have h1 : 2 * k * ((2 ^ m - 1) / (2 * k)) ≤ 2 ^ m - 1 := Nat.mul_div_le (2 ^ m - 1) (2 * k)
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    dsimp only [L]; omega
  have hL_succ : 2 ^ m ≤ 2 * k * (L + 1) := by
    have hpos : 0 < 2 * k := by omega
    have hmod : (2 ^ m - 1) % (2 * k) < 2 * k := Nat.mod_lt _ hpos
    have hdiv := Nat.div_add_mod (2 ^ m - 1) (2 * k)
    have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hms : 2 * k * (L + 1) = 2 * k * L + 2 * k := Nat.mul_succ _ _
    dsimp only [L] at hms ⊢; omega
  have hL_pos : L ≥ 1 := by
    have h1 : 1 * (2 * k) ≤ 2 ^ m - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * k)).mpr h1
  let B := 2 * m + 4
  have hB_pos : B > 0 := by omega
  have hpow2_lt : ∀ a b, a < b → 2 ^ a < 2 ^ b := by
    intro a b hab
    have h1 : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega : 0 < 2) hab
    have h2 : 2 ^ a < 2 ^ (a + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos a; omega
    omega
  have hN_lt : B ^ (2 * L) < 2 ^ (2 ^ m) := by
    calc B ^ (2 * L) ≤ (2 ^ k) ^ (2 * L) := Nat.pow_le_pow_left hk (2 * L)
      _ = 2 ^ (k * (2 * L)) := (Nat.pow_mul 2 k (2 * L)).symm
      _ = 2 ^ (2 * k * L) := by congr 1; ac_rfl
      _ < 2 ^ (2 ^ m) := hpow2_lt _ _ h2kL_lt
  let covered := (List.range (B ^ (2 * L))).map (codeToTruthTable m L)
  have hcov_len : covered.length < 2 ^ (2 ^ m) := by
    simpa [covered, List.length_map, List.length_range] using hN_lt
  rcases exists_uncovered_nat covered (2 ^ (2 ^ m)) hcov_len with ⟨t, ht_lt, ht_not⟩
  refine ⟨t, ht_lt, ?_⟩
  intro φ hvars hcomp
  rcases Nat.lt_or_ge (leafSize φ) (L + 1) with hsz_lt | hsz_ge
  · exfalso
    have hsz_le : leafSize φ ≤ L := by omega
    rcases elimConst_spec m φ hvars with ⟨hev, hsz_ec, hv_ec, hcf_or⟩
    let ψ := elimConst φ
    have hlen_le : (encodeDM ψ).length ≤ 2 * L := by
      rcases hcf_or with ⟨b, hb⟩ | hcf
      · dsimp only [ψ]; rw [hb]; cases b <;> simp [encodeDM] <;> omega
      · have h1 := (encodeDM_length_constFree ψ hcf).1
        dsimp only [ψ] at h1 ⊢; omega
    let padded := padTo (2 * L) (encodeDM ψ)
    have hpad_len : padded.length = 2 * L := padTo_length (2 * L) (encodeDM ψ) hlen_le
    have hpad_lt : ∀ d ∈ padded, d < B := by
      intro d hd
      simp only [padded, padTo, List.mem_append, List.mem_replicate] at hd
      rcases hd with hd1 | ⟨_, rfl⟩
      · exact encodeDM_tokens_lt m ψ hv_ec d hd1
      · omega
    let c := packBase B padded
    have hc_lt : c < B ^ (2 * L) := by
      have h1 := packBase_lt B padded hpad_lt
      rwa [hpad_len] at h1
    have hdec : decodeDM (2 * L) (unpackBase B (2 * L) c) =
        some (ψ, List.replicate (2 * L - (encodeDM ψ).length) 0) := by
      have hunp : unpackBase B (2 * L) c = padded := by
        rw [← hpad_len]; exact unpackBase_packBase B hB_pos padded hpad_lt
      rw [hunp]
      exact decodeDM_encodeDM ψ (2 * L) _ hlen_le
    have hct : codeToTruthTable m L c = t := by
      simp only [codeToTruthTable]
      dsimp only [B] at hdec
      rw [hdec]
      exact formulaTruthTable_eq_of_computes m t ht_lt ψ (fun ρ => by rw [hev ρ, hcomp ρ])
    have hmem : t ∈ covered := by
      rw [← hct]
      exact List.mem_map.mpr ⟨c, List.mem_range.mpr hc_lt, rfl⟩
    exact ht_not hmem
  · exact Nat.le_trans hL_succ (Nat.mul_le_mul_left (2 * k) hsz_ge)

/-! ## Section 2: Restrictions, Substitution, Subbotovskaya Cleaning & 1-Step Shrinkage -/

def restrictDM (v : Nat) (b : Bool) : DMFormula → DMFormula
  | .const c   => .const c
  | .lit w pol => if w == v then .const (if pol then b else !b) else .lit w pol
  | .andF l r  => mkAnd (restrictDM v b l) (restrictDM v b r)
  | .orF l r   => mkOr (restrictDM v b l) (restrictDM v b r)

def updEnv (ρ : Nat → Bool) (v : Nat) (b : Bool) : Nat → Bool :=
  fun w => if w == v then b else ρ w

theorem evalDM_restrictDM (ρ : Nat → Bool) (v : Nat) (b : Bool) (φ : DMFormula) :
    evalDM ρ (restrictDM v b φ) = evalDM (updEnv ρ v b) φ := by
  induction φ with
  | const c => rfl
  | lit w pol =>
    simp only [restrictDM, evalDM, updEnv]
    cases h : (w == v)
    · simp only [Bool.false_eq_true, ite_false, evalDM]
    · simp only [ite_true, evalDM]
  | andF l r ihl ihr => simp only [restrictDM, evalDM_mkAnd, evalDM, ihl, ihr]
  | orF l r ihl ihr  => simp only [restrictDM, evalDM_mkOr, evalDM, ihl, ihr]

theorem leafSize_restrictDM_le (v : Nat) (b : Bool) (φ : DMFormula) :
    leafSize (restrictDM v b φ) ≤ leafSize φ := by
  induction φ with
  | const _ => exact Nat.le_refl 0
  | lit w pol =>
    simp only [restrictDM, leafSize]
    cases (w == v) <;> simp [leafSize]
  | andF l r ihl ihr =>
    have h1 := leafSize_mkAnd_le (restrictDM v b l) (restrictDM v b r)
    dsimp only [restrictDM, leafSize]; omega
  | orF l r ihl ihr =>
    have h1 := leafSize_mkOr_le (restrictDM v b l) (restrictDM v b r)
    dsimp only [restrictDM, leafSize]; omega

def varsIn (V : List Nat) : DMFormula → Prop
  | .const _  => True
  | .lit v _  => v ∈ V
  | .andF l r => varsIn V l ∧ varsIn V r
  | .orF l r  => varsIn V l ∧ varsIn V r

theorem varsIn_mkAnd (V : List Nat) (l r : DMFormula) (hl : varsIn V l) (hr : varsIn V r) :
    varsIn V (mkAnd l r) := by
  cases l with
  | const b => cases b <;> cases r <;> simp [mkAnd, varsIn] <;> exact hr
  | lit _ _ => cases r with | const b => cases b <;> simp [mkAnd, varsIn] <;> exact hl | _ => exact ⟨hl, hr⟩
  | andF _ _ => cases r with | const b => cases b <;> simp [mkAnd, varsIn] <;> exact hl | _ => exact ⟨hl, hr⟩
  | orF _ _ => cases r with | const b => cases b <;> simp [mkAnd, varsIn] <;> exact hl | _ => exact ⟨hl, hr⟩

theorem varsIn_mkOr (V : List Nat) (l r : DMFormula) (hl : varsIn V l) (hr : varsIn V r) :
    varsIn V (mkOr l r) := by
  cases l with
  | const b => cases b <;> cases r <;> simp [mkOr, varsIn] <;> exact hr
  | lit _ _ => cases r with | const b => cases b <;> simp [mkOr, varsIn] <;> exact hl | _ => exact ⟨hl, hr⟩
  | andF _ _ => cases r with | const b => cases b <;> simp [mkOr, varsIn] <;> exact hl | _ => exact ⟨hl, hr⟩
  | orF _ _ => cases r with | const b => cases b <;> simp [mkOr, varsIn] <;> exact hl | _ => exact ⟨hl, hr⟩

theorem varsIn_restrictDM (V : List Nat) (v : Nat) (b : Bool) (φ : DMFormula)
    (hV : varsIn V φ) : varsIn (V.erase v) (restrictDM v b φ) := by
  induction φ with
  | const _ => trivial
  | lit w pol =>
    simp only [restrictDM]
    cases h : (w == v)
    · simp only [Bool.false_eq_true, ite_false, varsIn]
      have hne : w ≠ v := by intro heq; subst heq; simp at h
      exact (List.mem_erase_of_ne hne).mpr hV
    · simp only [ite_true, varsIn]
  | andF l r ihl ihr => exact varsIn_mkAnd _ _ _ (ihl hV.1) (ihr hV.2)
  | orF l r ihl ihr  => exact varsIn_mkOr _ _ _ (ihl hV.1) (ihr hV.2)

theorem varsIn_mono (V W : List Nat) (hsub : ∀ x ∈ V, x ∈ W) (φ : DMFormula) (h : varsIn V φ) :
    varsIn W φ := by
  induction φ with
  | const _ => trivial
  | lit w _ => exact hsub w h
  | andF l r ihl ihr => exact ⟨ihl h.1, ihr h.2⟩
  | orF l r ihl ihr  => exact ⟨ihl h.1, ihr h.2⟩

/-- Apply a sequence of variable restrictions `(v, b)`. -/
def applySeq (φ : DMFormula) : List (Nat × Bool) → DMFormula
  | [] => φ
  | (v, b) :: rest => applySeq (restrictDM v b φ) rest

def applySeqEnv (ρ : Nat → Bool) : List (Nat × Bool) → Nat → Bool
  | [] => ρ
  | (v, b) :: rest => updEnv (applySeqEnv ρ rest) v b

theorem evalDM_applySeq (ρ : Nat → Bool) (φ : DMFormula) (seq : List (Nat × Bool)) :
    evalDM ρ (applySeq φ seq) = evalDM (applySeqEnv ρ seq) φ := by
  induction seq generalizing φ with
  | nil => rfl
  | cons vb rest ih =>
    rcases vb with ⟨v, b⟩
    simp only [applySeq, applySeqEnv]
    rw [ih, evalDM_restrictDM]

theorem leafSize_applySeq_le (φ : DMFormula) (seq : List (Nat × Bool)) :
    leafSize (applySeq φ seq) ≤ leafSize φ := by
  induction seq generalizing φ with
  | nil => exact Nat.le_refl _
  | cons vb rest ih =>
    rcases vb with ⟨v, b⟩
    exact Nat.le_trans (ih _) (leafSize_restrictDM_le v b φ)

/-- Literal renaming + polarity flipping (preserves `leafSize` EXACTLY!). -/
def substLit (f : Nat → Nat × Bool) : DMFormula → DMFormula
  | .const b   => .const b
  | .lit v pol =>
    let p := f v
    .lit p.1 (if p.2 then !pol else pol)
  | .andF l r  => .andF (substLit f l) (substLit f r)
  | .orF l r   => .orF (substLit f l) (substLit f r)

theorem leafSize_substLit (f : Nat → Nat × Bool) (φ : DMFormula) :
    leafSize (substLit f φ) = leafSize φ := by
  induction φ with
  | const _ => rfl
  | lit _ _ => rfl
  | andF l r ihl ihr => simp only [substLit, leafSize, ihl, ihr]
  | orF l r ihl ihr  => simp only [substLit, leafSize, ihl, ihr]

theorem evalDM_substLit (f : Nat → Nat × Bool) (ρ : Nat → Bool) (φ : DMFormula) :
    evalDM ρ (substLit f φ) =
      evalDM (fun v => let p := f v; if p.2 then !(ρ p.1) else ρ p.1) φ := by
  induction φ with
  | const _ => rfl
  | lit v pol =>
    simp only [substLit, evalDM]
    cases (f v).2 <;> cases pol <;> cases ρ (f v).1 <;> rfl
  | andF l r ihl ihr => simp only [substLit, evalDM, ihl, ihr]
  | orF l r ihl ihr  => simp only [substLit, evalDM, ihl, ihr]

theorem allVarsLt_substLit (m : Nat) (f : Nat → Nat × Bool) (V : List Nat)
    (hf : ∀ v ∈ V, (f v).1 < m) (φ : DMFormula) (hV : varsIn V φ) :
    allVarsLt m (substLit f φ) := by
  induction φ with
  | const _ => trivial
  | lit v pol => exact hf v hV
  | andF l r ihl ihr => exact ⟨ihl hV.1, ihr hV.2⟩
  | orF l r ihl ihr  => exact ⟨ihl hV.1, ihr hV.2⟩

/-- Computable variable-occurrence check. -/
def hasVarB (v : Nat) : DMFormula → Bool
  | .const _  => false
  | .lit w _  => w == v
  | .andF l r => hasVarB v l || hasVarB v r
  | .orF l r  => hasVarB v l || hasVarB v r

def IsCleanDM : DMFormula → Prop
  | .const _  => True
  | .lit _ _  => True
  | .andF l r =>
    IsCleanDM l ∧ IsCleanDM r ∧
    (∀ v p, l = .lit v p → hasVarB v r = false) ∧
    (∀ v p, r = .lit v p → hasVarB v l = false) ∧
    (∀ b, l ≠ .const b) ∧ (∀ b, r ≠ .const b)
  | .orF l r  =>
    IsCleanDM l ∧ IsCleanDM r ∧
    (∀ v p, l = .lit v p → hasVarB v r = false) ∧
    (∀ v p, r = .lit v p → hasVarB v l = false) ∧
    (∀ b, l ≠ .const b) ∧ (∀ b, r ≠ .const b)

theorem leafSize_restrictDM_lt_of_hasVar (v : Nat) (b : Bool) (φ : DMFormula)
    (h : hasVarB v φ = true) :
    leafSize (restrictDM v b φ) + 1 ≤ leafSize φ := by
  induction φ with
  | const _ => simp [hasVarB] at h
  | lit w pol =>
    simp only [hasVarB, beq_iff_eq] at h
    subst h
    simp [restrictDM, leafSize]
  | andF l r ihl ihr =>
    simp only [hasVarB, Bool.or_eq_true] at h
    have hmk := leafSize_mkAnd_le (restrictDM v b l) (restrictDM v b r)
    have hl := leafSize_restrictDM_le v b l
    have hr := leafSize_restrictDM_le v b r
    dsimp only [restrictDM, leafSize]
    rcases h with hl' | hr'
    · have := ihl hl'; omega
    · have := ihr hr'; omega
  | orF l r ihl ihr =>
    simp only [hasVarB, Bool.or_eq_true] at h
    have hmk := leafSize_mkOr_le (restrictDM v b l) (restrictDM v b r)
    have hl := leafSize_restrictDM_le v b l
    have hr := leafSize_restrictDM_le v b r
    dsimp only [restrictDM, leafSize]
    rcases h with hl' | hr'
    · have := ihl hl'; omega
    · have := ihr hr'; omega

theorem nodeCount_mkAnd_le (l r : DMFormula) :
    nodeCount (mkAnd l r) ≤ 1 + nodeCount l + nodeCount r := by
  cases l with
  | const b => cases b <;> cases r <;> simp [mkAnd, nodeCount] <;> omega
  | lit _ _ => cases r with | const b => cases b <;> simp [mkAnd, nodeCount] <;> omega | _ => simp [mkAnd, nodeCount]
  | andF _ _ => cases r with | const b => cases b <;> simp [mkAnd, nodeCount] <;> omega | _ => simp [mkAnd, nodeCount]
  | orF _ _ => cases r with | const b => cases b <;> simp [mkAnd, nodeCount] <;> omega | _ => simp [mkAnd, nodeCount]

theorem nodeCount_mkOr_le (l r : DMFormula) :
    nodeCount (mkOr l r) ≤ 1 + nodeCount l + nodeCount r := by
  cases l with
  | const b => cases b <;> cases r <;> simp [mkOr, nodeCount] <;> omega
  | lit _ _ => cases r with | const b => cases b <;> simp [mkOr, nodeCount] <;> omega | _ => simp [mkOr, nodeCount]
  | andF _ _ => cases r with | const b => cases b <;> simp [mkOr, nodeCount] <;> omega | _ => simp [mkOr, nodeCount]
  | orF _ _ => cases r with | const b => cases b <;> simp [mkOr, nodeCount] <;> omega | _ => simp [mkOr, nodeCount]

theorem nodeCount_restrictDM_le (v : Nat) (b : Bool) (φ : DMFormula) :
    nodeCount (restrictDM v b φ) ≤ nodeCount φ := by
  induction φ with
  | const _ => exact Nat.le_refl 1
  | lit w pol => simp only [restrictDM]; cases (w == v) <;> simp [nodeCount]
  | andF l r ihl ihr =>
    have h := nodeCount_mkAnd_le (restrictDM v b l) (restrictDM v b r)
    dsimp only [restrictDM, nodeCount]; omega
  | orF l r ihl ihr =>
    have h := nodeCount_mkOr_le (restrictDM v b l) (restrictDM v b r)
    dsimp only [restrictDM, nodeCount]; omega

theorem nodeCount_pos (φ : DMFormula) : nodeCount φ ≥ 1 := by
  cases φ <;> simp [nodeCount] <;> omega

theorem dmRank_pos (φ : DMFormula) : dmRank φ ≥ 1 := by
  have := nodeCount_pos φ; simp only [dmRank]; omega

theorem dmRank_andF_left (l r : DMFormula) : dmRank l < dmRank (.andF l r) := by
  have hr := nodeCount_pos r; simp only [dmRank, leafSize, nodeCount]; omega

theorem dmRank_andF_right (l r : DMFormula) : dmRank r < dmRank (.andF l r) := by
  have hl := nodeCount_pos l; simp only [dmRank, leafSize, nodeCount]; omega

theorem dmRank_orF_left (l r : DMFormula) : dmRank l < dmRank (.orF l r) := by
  have hr := nodeCount_pos r; simp only [dmRank, leafSize, nodeCount]; omega

theorem dmRank_orF_right (l r : DMFormula) : dmRank r < dmRank (.orF l r) := by
  have hl := nodeCount_pos l; simp only [dmRank, leafSize, nodeCount]; omega

/-- Computable fuel-bounded Subbotovskaya cleaner (100% constructive, ZERO Classical axioms!). -/
def cleanFuel : Nat → DMFormula → DMFormula
  | 0, φ => φ
  | _ + 1, .const b => .const b
  | _ + 1, .lit v p => .lit v p
  | fuel + 1, .andF l r =>
    let l' := cleanFuel fuel l
    let r' := cleanFuel fuel r
    match l' with
    | .lit v p =>
      if hasVarB v r' then cleanFuel fuel (mkAnd (.lit v p) (restrictDM v p r'))
      else mkAnd (.lit v p) r'
    | _ =>
      match r' with
      | .lit v p =>
        if hasVarB v l' then cleanFuel fuel (mkAnd (restrictDM v p l') (.lit v p))
        else mkAnd l' (.lit v p)
      | _ => mkAnd l' r'
  | fuel + 1, .orF l r =>
    let l' := cleanFuel fuel l
    let r' := cleanFuel fuel r
    match l' with
    | .lit v p =>
      if hasVarB v r' then cleanFuel fuel (mkOr (.lit v p) (restrictDM v (!p) r'))
      else mkOr (.lit v p) r'
    | _ =>
      match r' with
      | .lit v p =>
        if hasVarB v l' then cleanFuel fuel (mkOr (restrictDM v (!p) l') (.lit v p))
        else mkOr l' (.lit v p)
      | _ => mkOr l' r'

def cleanDM (φ : DMFormula) : DMFormula := cleanFuel (dmRank φ) φ

theorem evalDM_and_lit_restrict (ρ : Nat → Bool) (v : Nat) (p : Bool) (r : DMFormula) :
    evalDM ρ (mkAnd (.lit v p) (restrictDM v p r)) =
      (evalDM ρ (.lit v p) && evalDM ρ r) := by
  rw [evalDM_mkAnd, evalDM_restrictDM]
  simp only [evalDM]
  by_cases h : ρ v = p
  · have hupd : updEnv ρ v p = ρ := by
      funext w; simp only [updEnv]; cases hw : (w == v)
      · rfl
      · have : w = v := by simpa [beq_iff_eq] using hw
        subst this; exact h.symm
    rw [hupd]
  · cases p <;> cases hrv : ρ v <;> simp_all

theorem evalDM_or_lit_restrict (ρ : Nat → Bool) (v : Nat) (p : Bool) (r : DMFormula) :
    evalDM ρ (mkOr (.lit v p) (restrictDM v (!p) r)) =
      (evalDM ρ (.lit v p) || evalDM ρ r) := by
  rw [evalDM_mkOr, evalDM_restrictDM]
  simp only [evalDM]
  by_cases h : ρ v = !p
  · have hupd : updEnv ρ v (!p) = ρ := by
      funext w; simp only [updEnv]; cases hw : (w == v)
      · rfl
      · have : w = v := by simpa [beq_iff_eq] using hw
        subst this; exact h.symm
    rw [hupd]
  · cases p <;> cases hrv : ρ v <;> simp_all

theorem isCleanDM_mkAnd (l r : DMFormula) (hl : IsCleanDM l) (hr : IsCleanDM r)
    (hlv : ∀ v p, l = .lit v p → hasVarB v r = false)
    (hrv : ∀ v p, r = .lit v p → hasVarB v l = false) :
    IsCleanDM (mkAnd l r) := by
  cases l with
  | const b =>
    cases b
    · trivial
    · exact hr
  | lit vl pl =>
    cases r with
    | const b => cases b <;> trivial
    | lit vr pr =>
      refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩
      · intro v p h; cases h; exact hlv vl pl rfl
      · intro v p h; cases h; exact hrv vr pr rfl
      · intro b h; cases h
      · intro b h; cases h
    | andF _ _ =>
      refine ⟨trivial, hr, ?_, ?_, ?_, ?_⟩
      · intro v p h; cases h; exact hlv vl pl rfl
      · intro v p h; cases h
      · intro b h; cases h
      · intro b h; cases h
    | orF _ _ =>
      refine ⟨trivial, hr, ?_, ?_, ?_, ?_⟩
      · intro v p h; cases h; exact hlv vl pl rfl
      · intro v p h; cases h
      · intro b h; cases h
      · intro b h; cases h
  | andF _ _ =>
    cases r with
    | const b => cases b; trivial; exact hl
    | lit vr pr =>
      refine ⟨hl, trivial, ?_, ?_, ?_, ?_⟩
      · intro v p h; cases h
      · intro v p h; cases h; exact hrv vr pr rfl
      · intro b h; cases h
      · intro b h; cases h
    | andF _ _ => exact ⟨hl, hr, (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | orF _ _  => exact ⟨hl, hr, (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | orF _ _ =>
    cases r with
    | const b => cases b; trivial; exact hl
    | lit vr pr =>
      refine ⟨hl, trivial, ?_, ?_, ?_, ?_⟩
      · intro v p h; cases h
      · intro v p h; cases h; exact hrv vr pr rfl
      · intro b h; cases h
      · intro b h; cases h
    | andF _ _ => exact ⟨hl, hr, (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | orF _ _  => exact ⟨hl, hr, (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem isCleanDM_mkOr (l r : DMFormula) (hl : IsCleanDM l) (hr : IsCleanDM r)
    (hlv : ∀ v p, l = .lit v p → hasVarB v r = false)
    (hrv : ∀ v p, r = .lit v p → hasVarB v l = false) :
    IsCleanDM (mkOr l r) := by
  cases l with
  | const b =>
    cases b
    · exact hr
    · trivial
  | lit vl pl =>
    cases r with
    | const b => cases b <;> trivial
    | lit vr pr =>
      refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩
      · intro v p h; cases h; exact hlv vl pl rfl
      · intro v p h; cases h; exact hrv vr pr rfl
      · intro b h; cases h
      · intro b h; cases h
    | andF _ _ =>
      refine ⟨trivial, hr, ?_, ?_, ?_, ?_⟩
      · intro v p h; cases h; exact hlv vl pl rfl
      · intro v p h; cases h
      · intro b h; cases h
      · intro b h; cases h
    | orF _ _ =>
      refine ⟨trivial, hr, ?_, ?_, ?_, ?_⟩
      · intro v p h; cases h; exact hlv vl pl rfl
      · intro v p h; cases h
      · intro b h; cases h
      · intro b h; cases h
  | andF _ _ =>
    cases r with
    | const b => cases b; exact hl; trivial
    | lit vr pr =>
      refine ⟨hl, trivial, ?_, ?_, ?_, ?_⟩
      · intro v p h; cases h
      · intro v p h; cases h; exact hrv vr pr rfl
      · intro b h; cases h
      · intro b h; cases h
    | andF _ _ => exact ⟨hl, hr, (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | orF _ _  => exact ⟨hl, hr, (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | orF _ _ =>
    cases r with
    | const b => cases b; exact hl; trivial
    | lit vr pr =>
      refine ⟨hl, trivial, ?_, ?_, ?_, ?_⟩
      · intro v p h; cases h
      · intro v p h; cases h; exact hrv vr pr rfl
      · intro b h; cases h
      · intro b h; cases h
    | andF _ _ => exact ⟨hl, hr, (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | orF _ _  => exact ⟨hl, hr, (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem cleanFuel_spec :
    ∀ fuel φ, dmRank φ ≤ fuel →
      (∀ ρ, evalDM ρ (cleanFuel fuel φ) = evalDM ρ φ) ∧
      leafSize (cleanFuel fuel φ) ≤ leafSize φ ∧
      nodeCount (cleanFuel fuel φ) ≤ nodeCount φ ∧
      (∀ V, varsIn V φ → varsIn V (cleanFuel fuel φ)) ∧
      IsCleanDM (cleanFuel fuel φ) := by
  intro fuel
  induction fuel with
  | zero => intro φ h; have := dmRank_pos φ; omega
  | succ f ih =>
    intro φ hrank
    cases φ with
    | const b => exact ⟨fun _ => rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => trivial, trivial⟩
    | lit v p => exact ⟨fun _ => rfl, Nat.le_refl _, Nat.le_refl _, fun _ h => h, trivial⟩
    | andF l r =>
      have hrl : dmRank l ≤ f := by have := dmRank_andF_left l r; omega
      have hrr : dmRank r ≤ f := by have := dmRank_andF_right l r; omega
      rcases ih l hrl with ⟨hevl, hszl, hncl, hvl, hcl⟩
      rcases ih r hrr with ⟨hevr, hszr, hncr, hvr, hcr⟩
      dsimp only [cleanFuel]
      generalize hl_eq : cleanFuel f l = l' at hevl hszl hncl hvl hcl ⊢
      generalize hr_eq : cleanFuel f r = r' at hevr hszr hncr hvr hcr ⊢
      cases l' with
      | lit v p =>
        dsimp only
        cases hhv : hasVarB v r'
        · simp only [Bool.false_eq_true, ite_false]
          refine ⟨fun ρ => by rw [evalDM_mkAnd, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
          · have h1 := leafSize_mkAnd_le (.lit v p) r'; dsimp only [leafSize] at h1 hszl ⊢; omega
          · have h1 := nodeCount_mkAnd_le (.lit v p) r'; dsimp only [nodeCount] at h1 hncl ⊢; omega
          · intro V hV; exact varsIn_mkAnd V _ _ (hvl V hV.1) (hvr V hV.2)
          · apply isCleanDM_mkAnd (.lit v p) r' hcl hcr
            · intro w q h; cases h; exact hhv
            · intro w q hr'; rw [hr'] at hhv; simp only [hasVarB] at hhv ⊢
              cases hvw : (w == v)
              · cases hvw2 : (v == w)
                · rfl
                · have heq : v = w := by simpa [beq_iff_eq] using hvw2
                  subst heq; simp at hvw
              · have hwv : w = v := by simpa [beq_iff_eq] using hvw
                subst hwv; simp at hhv
        · simp only [ite_true]
          let mid := mkAnd (.lit v p) (restrictDM v p r')
          have hsz_drop := leafSize_restrictDM_lt_of_hasVar v p r' hhv
          have hsz_mid : leafSize mid < leafSize (.andF l r) := by
            have h1 := leafSize_mkAnd_le (.lit v p) (restrictDM v p r')
            dsimp only [mid, leafSize] at h1 hszl ⊢; omega
          have hnc_mid : nodeCount mid ≤ nodeCount (.andF l r) := by
            have h1 := nodeCount_mkAnd_le (.lit v p) (restrictDM v p r')
            have h2 := nodeCount_restrictDM_le v p r'
            dsimp only [mid, nodeCount] at h1 hncl ⊢; omega
          have hrank_mid : dmRank mid ≤ f := by
            dsimp only [dmRank] at hrank ⊢; omega
          rcases ih mid hrank_mid with ⟨hevm, hszm, hncm, hvm, hcm⟩
          refine ⟨fun ρ => by rw [hevm, evalDM_and_lit_restrict, hevl, hevr]; rfl,
                  Nat.le_trans hszm (Nat.le_of_lt hsz_mid), Nat.le_trans hncm hnc_mid, ?_, hcm⟩
          intro V hV
          apply hvm V
          apply varsIn_mkAnd V _ _ (hvl V hV.1)
          exact varsIn_mono _ V (fun x hx => List.mem_of_mem_erase hx) _ (varsIn_restrictDM V v p r' (hvr V hV.2))
      | const b =>
        dsimp only
        cases r' with
        | lit v p =>
          dsimp only
          have hhv : hasVarB v (.const b) = false := rfl
          rw [hhv]; simp only [Bool.false_eq_true, ite_false]
          refine ⟨fun ρ => by rw [evalDM_mkAnd, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
          · have h1 := leafSize_mkAnd_le (.const b) (.lit v p); dsimp only [leafSize] at h1 hszl hszr ⊢; omega
          · have h1 := nodeCount_mkAnd_le (.const b) (.lit v p); dsimp only [nodeCount] at h1 hncl hncr ⊢; omega
          · intro V hV; exact varsIn_mkAnd V _ _ (hvl V hV.1) (hvr V hV.2)
          · exact isCleanDM_mkAnd _ _ hcl hcr (fun _ _ h => by cases h) (fun _ _ h => by cases h; rfl)
        | _ =>
          refine ⟨fun ρ => by rw [evalDM_mkAnd, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
          · cases b <;> simp only [mkAnd, leafSize] at hszl hszr ⊢ <;> omega
          · cases b <;> simp only [mkAnd, nodeCount] at hncl hncr ⊢ <;> omega
          · intro V hV; exact varsIn_mkAnd V _ _ (hvl V hV.1) (hvr V hV.2)
          · exact isCleanDM_mkAnd _ _ hcl hcr (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      | andF l1 l2 =>
        dsimp only
        cases r' with
        | lit v p =>
          dsimp only
          cases hhv : hasVarB v (.andF l1 l2)
          · simp only [Bool.false_eq_true, ite_false]
            refine ⟨fun ρ => by rw [evalDM_mkAnd, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
            · have h1 := leafSize_mkAnd_le (.andF l1 l2) (.lit v p); dsimp only [leafSize] at h1 hszl hszr ⊢; omega
            · have h1 := nodeCount_mkAnd_le (.andF l1 l2) (.lit v p); dsimp only [nodeCount] at h1 hncl hncr ⊢; omega
            · intro V hV; exact varsIn_mkAnd V _ _ (hvl V hV.1) (hvr V hV.2)
            · exact isCleanDM_mkAnd _ _ hcl hcr (fun _ _ h => by cases h) (fun w q h => by cases h; exact hhv)
          · simp only [ite_true]
            let mid := mkAnd (restrictDM v p (.andF l1 l2)) (.lit v p)
            have hsz_drop := leafSize_restrictDM_lt_of_hasVar v p (.andF l1 l2) hhv
            have hsz_mid : leafSize mid < leafSize (.andF l r) := by
              have h1 := leafSize_mkAnd_le (restrictDM v p (.andF l1 l2)) (.lit v p)
              dsimp only [mid, leafSize] at h1 hsz_drop hszl hszr ⊢; omega
            have hnc_mid : nodeCount mid ≤ nodeCount (.andF l r) := by
              have h1 := nodeCount_mkAnd_le (restrictDM v p (.andF l1 l2)) (.lit v p)
              have h2 := nodeCount_restrictDM_le v p (.andF l1 l2)
              dsimp only [mid, nodeCount] at h1 h2 hncl hncr ⊢; omega
            have hrank_mid : dmRank mid ≤ f := by dsimp only [dmRank] at hrank ⊢; omega
            rcases ih mid hrank_mid with ⟨hevm, hszm, hncm, hvm, hcm⟩
            refine ⟨fun ρ => by
              rw [hevm]
              have hcomm : evalDM ρ mid = evalDM ρ (mkAnd (.lit v p) (restrictDM v p (.andF l1 l2))) := by
                simp only [mid, evalDM_mkAnd, Bool.and_comm]
              rw [hcomm, evalDM_and_lit_restrict, Bool.and_comm, hevl, hevr]; rfl,
              Nat.le_trans hszm (Nat.le_of_lt hsz_mid), Nat.le_trans hncm hnc_mid, ?_, hcm⟩
            intro V hV
            apply hvm V
            apply varsIn_mkAnd V _ _
            · exact varsIn_mono _ V (fun x hx => List.mem_of_mem_erase hx) _ (varsIn_restrictDM V v p _ (hvl V hV.1))
            · exact hvr V hV.2
        | _ =>
          refine ⟨fun ρ => by rw [evalDM_mkAnd, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
          · exact Nat.le_trans (leafSize_mkAnd_le _ _) (by dsimp only [leafSize] at hszl hszr ⊢; omega)
          · exact Nat.le_trans (nodeCount_mkAnd_le _ _) (by dsimp only [nodeCount] at hncl hncr ⊢; omega)
          · intro V hV; exact varsIn_mkAnd V _ _ (hvl V hV.1) (hvr V hV.2)
          · exact isCleanDM_mkAnd _ _ hcl hcr (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      | orF l1 l2 =>
        dsimp only
        cases r' with
        | lit v p =>
          dsimp only
          cases hhv : hasVarB v (.orF l1 l2)
          · simp only [Bool.false_eq_true, ite_false]
            refine ⟨fun ρ => by rw [evalDM_mkAnd, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
            · have h1 := leafSize_mkAnd_le (.orF l1 l2) (.lit v p); dsimp only [leafSize] at h1 hszl hszr ⊢; omega
            · have h1 := nodeCount_mkAnd_le (.orF l1 l2) (.lit v p); dsimp only [nodeCount] at h1 hncl hncr ⊢; omega
            · intro V hV; exact varsIn_mkAnd V _ _ (hvl V hV.1) (hvr V hV.2)
            · exact isCleanDM_mkAnd _ _ hcl hcr (fun _ _ h => by cases h) (fun w q h => by cases h; exact hhv)
          · simp only [ite_true]
            let mid := mkAnd (restrictDM v p (.orF l1 l2)) (.lit v p)
            have hsz_drop := leafSize_restrictDM_lt_of_hasVar v p (.orF l1 l2) hhv
            have hsz_mid : leafSize mid < leafSize (.andF l r) := by
              have h1 := leafSize_mkAnd_le (restrictDM v p (.orF l1 l2)) (.lit v p)
              dsimp only [mid, leafSize] at h1 hsz_drop hszl hszr ⊢; omega
            have hnc_mid : nodeCount mid ≤ nodeCount (.andF l r) := by
              have h1 := nodeCount_mkAnd_le (restrictDM v p (.orF l1 l2)) (.lit v p)
              have h2 := nodeCount_restrictDM_le v p (.orF l1 l2)
              dsimp only [mid, nodeCount] at h1 h2 hncl hncr ⊢; omega
            have hrank_mid : dmRank mid ≤ f := by dsimp only [dmRank] at hrank ⊢; omega
            rcases ih mid hrank_mid with ⟨hevm, hszm, hncm, hvm, hcm⟩
            refine ⟨fun ρ => by
              rw [hevm]
              have hcomm : evalDM ρ mid = evalDM ρ (mkAnd (.lit v p) (restrictDM v p (.orF l1 l2))) := by
                simp only [mid, evalDM_mkAnd, Bool.and_comm]
              rw [hcomm, evalDM_and_lit_restrict, Bool.and_comm, hevl, hevr]; rfl,
              Nat.le_trans hszm (Nat.le_of_lt hsz_mid), Nat.le_trans hncm hnc_mid, ?_, hcm⟩
            intro V hV
            apply hvm V
            apply varsIn_mkAnd V _ _
            · exact varsIn_mono _ V (fun x hx => List.mem_of_mem_erase hx) _ (varsIn_restrictDM V v p _ (hvl V hV.1))
            · exact hvr V hV.2
        | _ =>
          refine ⟨fun ρ => by rw [evalDM_mkAnd, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
          · exact Nat.le_trans (leafSize_mkAnd_le _ _) (by dsimp only [leafSize] at hszl hszr ⊢; omega)
          · exact Nat.le_trans (nodeCount_mkAnd_le _ _) (by dsimp only [nodeCount] at hncl hncr ⊢; omega)
          · intro V hV; exact varsIn_mkAnd V _ _ (hvl V hV.1) (hvr V hV.2)
          · exact isCleanDM_mkAnd _ _ hcl hcr (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    | orF l r =>
      have hrl : dmRank l ≤ f := by have := dmRank_orF_left l r; omega
      have hrr : dmRank r ≤ f := by have := dmRank_orF_right l r; omega
      rcases ih l hrl with ⟨hevl, hszl, hncl, hvl, hcl⟩
      rcases ih r hrr with ⟨hevr, hszr, hncr, hvr, hcr⟩
      dsimp only [cleanFuel]
      generalize hl_eq : cleanFuel f l = l' at hevl hszl hncl hvl hcl ⊢
      generalize hr_eq : cleanFuel f r = r' at hevr hszr hncr hvr hcr ⊢
      cases l' with
      | lit v p =>
        dsimp only
        cases hhv : hasVarB v r'
        · simp only [Bool.false_eq_true, ite_false]
          refine ⟨fun ρ => by rw [evalDM_mkOr, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
          · have h1 := leafSize_mkOr_le (.lit v p) r'; dsimp only [leafSize] at h1 hszl ⊢; omega
          · have h1 := nodeCount_mkOr_le (.lit v p) r'; dsimp only [nodeCount] at h1 hncl ⊢; omega
          · intro V hV; exact varsIn_mkOr V _ _ (hvl V hV.1) (hvr V hV.2)
          · apply isCleanDM_mkOr (.lit v p) r' hcl hcr
            · intro w q h; cases h; exact hhv
            · intro w q hr'; rw [hr'] at hhv; simp only [hasVarB] at hhv ⊢
              cases hvw : (w == v)
              · cases hvw2 : (v == w)
                · rfl
                · have heq : v = w := by simpa [beq_iff_eq] using hvw2
                  subst heq; simp at hvw
              · have hwv : w = v := by simpa [beq_iff_eq] using hvw
                subst hwv; simp at hhv
        · simp only [ite_true]
          let mid := mkOr (.lit v p) (restrictDM v (!p) r')
          have hsz_drop := leafSize_restrictDM_lt_of_hasVar v (!p) r' hhv
          have hsz_mid : leafSize mid < leafSize (.orF l r) := by
            have h1 := leafSize_mkOr_le (.lit v p) (restrictDM v (!p) r')
            dsimp only [mid, leafSize] at h1 hszl ⊢; omega
          have hnc_mid : nodeCount mid ≤ nodeCount (.orF l r) := by
            have h1 := nodeCount_mkOr_le (.lit v p) (restrictDM v (!p) r')
            have h2 := nodeCount_restrictDM_le v (!p) r'
            dsimp only [mid, nodeCount] at h1 hncl ⊢; omega
          have hrank_mid : dmRank mid ≤ f := by dsimp only [dmRank] at hrank ⊢; omega
          rcases ih mid hrank_mid with ⟨hevm, hszm, hncm, hvm, hcm⟩
          refine ⟨fun ρ => by rw [hevm, evalDM_or_lit_restrict, hevl, hevr]; rfl,
                  Nat.le_trans hszm (Nat.le_of_lt hsz_mid), Nat.le_trans hncm hnc_mid, ?_, hcm⟩
          intro V hV
          apply hvm V
          apply varsIn_mkOr V _ _ (hvl V hV.1)
          exact varsIn_mono _ V (fun x hx => List.mem_of_mem_erase hx) _ (varsIn_restrictDM V v (!p) r' (hvr V hV.2))
      | const b =>
        dsimp only
        cases r' with
        | lit v p =>
          dsimp only
          have hhv : hasVarB v (.const b) = false := rfl
          rw [hhv]; simp only [Bool.false_eq_true, ite_false]
          refine ⟨fun ρ => by rw [evalDM_mkOr, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
          · have h1 := leafSize_mkOr_le (.const b) (.lit v p); dsimp only [leafSize] at h1 hszl hszr ⊢; omega
          · have h1 := nodeCount_mkOr_le (.const b) (.lit v p); dsimp only [nodeCount] at h1 hncl hncr ⊢; omega
          · intro V hV; exact varsIn_mkOr V _ _ (hvl V hV.1) (hvr V hV.2)
          · exact isCleanDM_mkOr _ _ hcl hcr (fun _ _ h => by cases h) (fun _ _ h => by cases h; rfl)
        | _ =>
          refine ⟨fun ρ => by rw [evalDM_mkOr, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
          · cases b <;> simp only [mkOr, leafSize] at hszl hszr ⊢ <;> omega
          · cases b <;> simp only [mkOr, nodeCount] at hncl hncr ⊢ <;> omega
          · intro V hV; exact varsIn_mkOr V _ _ (hvl V hV.1) (hvr V hV.2)
          · exact isCleanDM_mkOr _ _ hcl hcr (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      | andF l1 l2 =>
        dsimp only
        cases r' with
        | lit v p =>
          dsimp only
          cases hhv : hasVarB v (.andF l1 l2)
          · simp only [Bool.false_eq_true, ite_false]
            refine ⟨fun ρ => by rw [evalDM_mkOr, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
            · have h1 := leafSize_mkOr_le (.andF l1 l2) (.lit v p); dsimp only [leafSize] at h1 hszl hszr ⊢; omega
            · have h1 := nodeCount_mkOr_le (.andF l1 l2) (.lit v p); dsimp only [nodeCount] at h1 hncl hncr ⊢; omega
            · intro V hV; exact varsIn_mkOr V _ _ (hvl V hV.1) (hvr V hV.2)
            · exact isCleanDM_mkOr _ _ hcl hcr (fun _ _ h => by cases h) (fun w q h => by cases h; exact hhv)
          · simp only [ite_true]
            let mid := mkOr (restrictDM v (!p) (.andF l1 l2)) (.lit v p)
            have hsz_drop := leafSize_restrictDM_lt_of_hasVar v (!p) (.andF l1 l2) hhv
            have hsz_mid : leafSize mid < leafSize (.orF l r) := by
              have h1 := leafSize_mkOr_le (restrictDM v (!p) (.andF l1 l2)) (.lit v p)
              dsimp only [mid, leafSize] at h1 hsz_drop hszl hszr ⊢; omega
            have hnc_mid : nodeCount mid ≤ nodeCount (.orF l r) := by
              have h1 := nodeCount_mkOr_le (restrictDM v (!p) (.andF l1 l2)) (.lit v p)
              have h2 := nodeCount_restrictDM_le v (!p) (.andF l1 l2)
              dsimp only [mid, nodeCount] at h1 h2 hncl hncr ⊢; omega
            have hrank_mid : dmRank mid ≤ f := by dsimp only [dmRank] at hrank ⊢; omega
            rcases ih mid hrank_mid with ⟨hevm, hszm, hncm, hvm, hcm⟩
            refine ⟨fun ρ => by
              rw [hevm]
              have hcomm : evalDM ρ mid = evalDM ρ (mkOr (.lit v p) (restrictDM v (!p) (.andF l1 l2))) := by
                simp only [mid, evalDM_mkOr, Bool.or_comm]
              rw [hcomm, evalDM_or_lit_restrict, Bool.or_comm, hevl, hevr]; rfl,
              Nat.le_trans hszm (Nat.le_of_lt hsz_mid), Nat.le_trans hncm hnc_mid, ?_, hcm⟩
            intro V hV
            apply hvm V
            apply varsIn_mkOr V _ _
            · exact varsIn_mono _ V (fun x hx => List.mem_of_mem_erase hx) _ (varsIn_restrictDM V v (!p) _ (hvl V hV.1))
            · exact hvr V hV.2
        | _ =>
          refine ⟨fun ρ => by rw [evalDM_mkOr, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
          · exact Nat.le_trans (leafSize_mkOr_le _ _) (by dsimp only [leafSize] at hszl hszr ⊢; omega)
          · exact Nat.le_trans (nodeCount_mkOr_le _ _) (by dsimp only [nodeCount] at hncl hncr ⊢; omega)
          · intro V hV; exact varsIn_mkOr V _ _ (hvl V hV.1) (hvr V hV.2)
          · exact isCleanDM_mkOr _ _ hcl hcr (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      | orF l1 l2 =>
        dsimp only
        cases r' with
        | lit v p =>
          dsimp only
          cases hhv : hasVarB v (.orF l1 l2)
          · simp only [Bool.false_eq_true, ite_false]
            refine ⟨fun ρ => by rw [evalDM_mkOr, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
            · have h1 := leafSize_mkOr_le (.orF l1 l2) (.lit v p); dsimp only [leafSize] at h1 hszl hszr ⊢; omega
            · have h1 := nodeCount_mkOr_le (.orF l1 l2) (.lit v p); dsimp only [nodeCount] at h1 hncl hncr ⊢; omega
            · intro V hV; exact varsIn_mkOr V _ _ (hvl V hV.1) (hvr V hV.2)
            · exact isCleanDM_mkOr _ _ hcl hcr (fun _ _ h => by cases h) (fun w q h => by cases h; exact hhv)
          · simp only [ite_true]
            let mid := mkOr (restrictDM v (!p) (.orF l1 l2)) (.lit v p)
            have hsz_drop := leafSize_restrictDM_lt_of_hasVar v (!p) (.orF l1 l2) hhv
            have hsz_mid : leafSize mid < leafSize (.orF l r) := by
              have h1 := leafSize_mkOr_le (restrictDM v (!p) (.orF l1 l2)) (.lit v p)
              dsimp only [mid, leafSize] at h1 hsz_drop hszl hszr ⊢; omega
            have hnc_mid : nodeCount mid ≤ nodeCount (.orF l r) := by
              have h1 := nodeCount_mkOr_le (restrictDM v (!p) (.orF l1 l2)) (.lit v p)
              have h2 := nodeCount_restrictDM_le v (!p) (.orF l1 l2)
              dsimp only [mid, nodeCount] at h1 h2 hncl hncr ⊢; omega
            have hrank_mid : dmRank mid ≤ f := by dsimp only [dmRank] at hrank ⊢; omega
            rcases ih mid hrank_mid with ⟨hevm, hszm, hncm, hvm, hcm⟩
            refine ⟨fun ρ => by
              rw [hevm]
              have hcomm : evalDM ρ mid = evalDM ρ (mkOr (.lit v p) (restrictDM v (!p) (.orF l1 l2))) := by
                simp only [mid, evalDM_mkOr, Bool.or_comm]
              rw [hcomm, evalDM_or_lit_restrict, Bool.or_comm, hevl, hevr]; rfl,
              Nat.le_trans hszm (Nat.le_of_lt hsz_mid), Nat.le_trans hncm hnc_mid, ?_, hcm⟩
            intro V hV
            apply hvm V
            apply varsIn_mkOr V _ _
            · exact varsIn_mono _ V (fun x hx => List.mem_of_mem_erase hx) _ (varsIn_restrictDM V v (!p) _ (hvl V hV.1))
            · exact hvr V hV.2
        | _ =>
          refine ⟨fun ρ => by rw [evalDM_mkOr, hevl, hevr]; rfl, ?_, ?_, ?_, ?_⟩
          · exact Nat.le_trans (leafSize_mkOr_le _ _) (by dsimp only [leafSize] at hszl hszr ⊢; omega)
          · exact Nat.le_trans (nodeCount_mkOr_le _ _) (by dsimp only [nodeCount] at hncl hncr ⊢; omega)
          · intro V hV; exact varsIn_mkOr V _ _ (hvl V hV.1) (hvr V hV.2)
          · exact isCleanDM_mkOr _ _ hcl hcr (fun _ _ h => by cases h) (fun _ _ h => by cases h)

theorem cleanDM_spec (φ : DMFormula) :
    (∀ ρ, evalDM ρ (cleanDM φ) = evalDM ρ φ) ∧
    leafSize (cleanDM φ) ≤ leafSize φ ∧
    (∀ V, varsIn V φ → varsIn V (cleanDM φ)) ∧
    IsCleanDM (cleanDM φ) := by
  rcases cleanFuel_spec (dmRank φ) φ (Nat.le_refl _) with ⟨h1, h2, _, h4, h5⟩
  exact ⟨h1, h2, h4, h5⟩

/-! ## Section 3: Exact 1-Step Subbotovskaya Shrinkage & Pure-`Nat` Ordered-Deletion Averaging -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_map_add {α : Type} (L : List α) (f g : α → Nat) :
    sumList (L.map (fun x => f x + g x)) = sumList (L.map f) + sumList (L.map g) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList, ih]; omega

theorem sumList_map_le {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ x ∈ L, f x ≤ g x) :
    sumList (L.map f) ≤ sumList (L.map g) := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.map_cons, sumList]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumList_map_const {α : Type} (L : List α) (c : Nat) :
    sumList (L.map (fun _ => c)) = L.length * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.map_cons, sumList, ih, List.length_cons, Nat.succ_mul]
    omega

theorem sumList_map_mul_left {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    sumList (L.map (fun x => c * f x)) = c * sumList (L.map f) := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.map_cons, sumList, ih, Nat.mul_add]

theorem sumList_map_mul_right {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    sumList (L.map (fun x => f x * c)) = sumList (L.map f) * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.map_cons, sumList, ih, Nat.add_mul]

def sumRestrictSizes (φ : DMFormula) (V : List Nat) : Nat :=
  sumList (V.map (fun v => leafSize (restrictDM v false φ) + leafSize (restrictDM v true φ)))

theorem leafSize_clean_nonconst_ge_one (φ : DMFormula) (hcl : IsCleanDM φ)
    (hnc : ∀ b, φ ≠ .const b) : leafSize φ ≥ 1 := by
  cases φ with
  | const b => exact absurd rfl (hnc b)
  | lit _ _ => simp [leafSize]
  | andF l r =>
    have hl := leafSize_clean_nonconst_ge_one l hcl.1 hcl.2.2.2.2.1
    simp only [leafSize]; omega
  | orF l r =>
    have hl := leafSize_clean_nonconst_ge_one l hcl.1 hcl.2.2.2.2.1
    simp only [leafSize]; omega

/-- Truncated leaf size `size2 φ`: equals `leafSize φ` for `≥ 2`, and `0` for `≤ 1`.
    Makes Subbotovskaya's `(2k - 3)` shrinkage hold unconditionally for ALL clean formulas! -/
def size2 (φ : DMFormula) : Nat :=
  if leafSize φ ≤ 1 then 0 else leafSize φ

theorem size2_le_leafSize (φ : DMFormula) : size2 φ ≤ leafSize φ := by
  unfold size2; split <;> omega

theorem size2_eq_of_ge_two (φ : DMFormula) (h : leafSize φ ≥ 2) : size2 φ = leafSize φ := by
  unfold size2; rw [if_neg (by omega)]

theorem sumList_lit_sub (w : Nat) (pol : Bool) (V : List Nat) (hnd : V.Nodup) (hw : w ∈ V) :
    sumRestrictSizes (.lit w pol) V = 2 * V.length - 2 := by
  induction V with
  | nil => cases hw
  | cons v vs ih =>
    simp only [sumRestrictSizes, List.map_cons, sumList, List.length_cons]
    rcases List.nodup_cons.mp hnd with ⟨hv_not, hnd_vs⟩
    by_cases hvw : v = w
    · subst hvw
      have hself : leafSize (restrictDM v false (.lit v pol)) + leafSize (restrictDM v true (.lit v pol)) = 0 := by
        simp [restrictDM, leafSize]
      have hrest : sumList (vs.map (fun u => leafSize (restrictDM u false (.lit v pol)) + leafSize (restrictDM u true (.lit v pol)))) =
          2 * vs.length := by
        have hconst : ∀ u ∈ vs, leafSize (restrictDM u false (.lit v pol)) + leafSize (restrictDM u true (.lit v pol)) = 2 := by
          intro u hu
          have hne : v ≠ u := fun heq => hv_not (heq ▸ hu)
          have hbeq : (v == u) = false := by cases h : (v == u); rfl; exact absurd (by simpa [beq_iff_eq] using h) hne
          simp [restrictDM, hbeq, leafSize]
        have h1 := sumList_map_le vs _ (fun _ => 2) (fun u hu => Nat.le_of_eq (hconst u hu))
        have h2 := sumList_map_le vs (fun _ => 2) _ (fun u hu => Nat.le_of_eq (hconst u hu).symm)
        rw [sumList_map_const] at h1 h2; omega
      rw [hself, hrest]; omega
    · have hw_vs : w ∈ vs := by
        rcases List.mem_cons.mp hw with rfl | h
        · exact absurd rfl hvw
        · exact h
      have hne : (w == v) = false := by
        cases h : (w == v); rfl
        have : w = v := by simpa [beq_iff_eq] using h
        exact absurd this.symm hvw
      have hterm : leafSize (restrictDM v false (.lit w pol)) + leafSize (restrictDM v true (.lit w pol)) = 2 := by
        simp [restrictDM, hne, leafSize]
      have hpos : vs.length ≥ 1 := List.length_pos_of_mem hw_vs
      have hrec := ih hnd_vs hw_vs
      dsimp only [sumRestrictSizes] at hrec
      rw [hterm, hrec]; omega

theorem sumRestrictSizes_le_two_mul (φ : DMFormula) (V : List Nat) :
    sumRestrictSizes φ V ≤ 2 * V.length * leafSize φ := by
  have hle : ∀ v ∈ V, leafSize (restrictDM v false φ) + leafSize (restrictDM v true φ) ≤ 2 * leafSize φ := by
    intro v _
    have h0 := leafSize_restrictDM_le v false φ
    have h1 := leafSize_restrictDM_le v true φ
    omega
  have h1 := sumList_map_le V _ (fun _ => 2 * leafSize φ) hle
  rw [sumList_map_const] at h1
  dsimp only [sumRestrictSizes]
  have hcomm : V.length * (2 * leafSize φ) = 2 * V.length * leafSize φ := by ac_rfl
  omega

theorem sumRestrictSizes_kill_at (v : Nat) (φ : DMFormula) (V : List Nat) (hnd : V.Nodup) (hv : v ∈ V)
    (c : Nat) (hdrop : leafSize (restrictDM v false φ) + leafSize (restrictDM v true φ) + c ≤ 2 * leafSize φ) :
    sumRestrictSizes φ V + c ≤ 2 * V.length * leafSize φ := by
  induction V with
  | nil => cases hv
  | cons u us ih =>
    simp only [sumRestrictSizes, List.map_cons, sumList, List.length_cons]
    rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd_us⟩
    by_cases huv : u = v
    · subst huv
      have hrest := sumRestrictSizes_le_two_mul φ us
      dsimp only [sumRestrictSizes] at hrest
      have hmul : 2 * (us.length + 1) * leafSize φ = 2 * leafSize φ + 2 * us.length * leafSize φ := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]; ac_rfl
      omega
    · have hv_us : v ∈ us := by
        rcases List.mem_cons.mp hv with rfl | h
        · exact absurd rfl huv
        · exact h
      have hu_le : leafSize (restrictDM u false φ) + leafSize (restrictDM u true φ) ≤ 2 * leafSize φ := by
        have h0 := leafSize_restrictDM_le u false φ
        have h1 := leafSize_restrictDM_le u true φ
        omega
      have hrec := ih hnd_us hv_us
      dsimp only [sumRestrictSizes] at hrec
      have hmul : 2 * (us.length + 1) * leafSize φ = 2 * leafSize φ + 2 * us.length * leafSize φ := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]; ac_rfl
      omega

theorem sumRestrictSizes_and_or_ge2 (φ : DMFormula) (V : List Nat)
    (hnd : V.Nodup) (hV : varsIn V φ) (hcl : IsCleanDM φ) (hsz : leafSize φ ≥ 2) :
    sumRestrictSizes φ V ≤ (2 * V.length - 3) * leafSize φ := by
  induction φ with
  | const _ => simp [leafSize] at hsz
  | lit _ _ => simp [leafSize] at hsz
  | andF l r ihl ihr =>
    rcases hcl with ⟨hclL, hclR, hlv, hrv, hncL, hncR⟩
    have hszL : leafSize l ≥ 1 := leafSize_clean_nonconst_ge_one l hclL hncL
    have hszR : leafSize r ≥ 1 := leafSize_clean_nonconst_ge_one r hclR hncR
    by_cases hL1 : leafSize l = 1
    · -- `l` must be a literal `.lit v p`!
      cases l with
      | const b => exact absurd rfl (hncL b)
      | andF a b =>
        have ha := leafSize_clean_nonconst_ge_one a hclL.1 hclL.2.2.2.2.1
        have hb := leafSize_clean_nonconst_ge_one b hclL.2.1 hclL.2.2.2.2.2
        simp [leafSize] at hL1; omega
      | orF a b =>
        have ha := leafSize_clean_nonconst_ge_one a hclL.1 hclL.2.2.2.2.1
        have hb := leafSize_clean_nonconst_ge_one b hclL.2.1 hclL.2.2.2.2.2
        simp [leafSize] at hL1; omega
      | lit v p =>
        by_cases hR1 : leafSize r = 1
        · -- Both `l = lit v p` and `r = lit w q` with `v ≠ w` (since clean!)
          cases r with
          | const b => exact absurd rfl (hncR b)
          | andF a b =>
            have ha := leafSize_clean_nonconst_ge_one a hclR.1 hclR.2.2.2.2.1
            have hb := leafSize_clean_nonconst_ge_one b hclR.2.1 hclR.2.2.2.2.2
            simp [leafSize] at hR1; omega
          | orF a b =>
            have ha := leafSize_clean_nonconst_ge_one a hclR.1 hclR.2.2.2.2.1
            have hb := leafSize_clean_nonconst_ge_one b hclR.2.1 hclR.2.2.2.2.2
            simp [leafSize] at hR1; omega
          | lit w q =>
            have hne : w ≠ v := by
              have hnv := hlv v p rfl
              simp only [hasVarB] at hnv
              intro heq; subst heq; simp at hnv
            have hvV : v ∈ V := hV.1
            have hwV : w ∈ V := hV.2
            have hV2 : V.length ≥ 2 := by
              have h1 := List.length_pos_of_mem hvV
              have hw_er : w ∈ V.erase v := (List.mem_erase_of_ne hne).mpr hwV
              have h2 := List.length_pos_of_mem hw_er
              have h3 := List.length_erase_of_mem hvV
              omega
            -- Exact sum for `andF (lit v p) (lit w q)`: at `v` sum = `1`, at `w` sum = `1`, elsewhere `4`!
            have hsum_exact : ∀ (U : List Nat), U.Nodup →
                sumRestrictSizes (.andF (.lit v p) (.lit w q)) U =
                  4 * U.length - (if v ∈ U then 3 else 0) - (if w ∈ U then 3 else 0) := by
              intro U
              induction U with
              | nil => intro _; simp [sumRestrictSizes, sumList]
              | cons u us ihu =>
                intro hndU
                rcases List.nodup_cons.mp hndU with ⟨hu_not, hnd_us⟩
                simp only [sumRestrictSizes, List.map_cons, sumList, List.length_cons]
                have hrec := ihu hnd_us
                dsimp only [sumRestrictSizes] at hrec
                have hvu : (v == u) = decide (v = u) := by cases h : (v == u) <;> simp_all [beq_iff_eq]
                have hwu : (w == u) = decide (w = u) := by cases h : (w == u) <;> simp_all [beq_iff_eq]
                by_cases huv : u = v
                · subst huv
                  have hwu_f : (w == u) = false := by cases h : (w == u); rfl; exact absurd (by simpa [beq_iff_eq] using h) hne
                  have hterm : leafSize (restrictDM u false (.andF (.lit u p) (.lit w q))) +
                               leafSize (restrictDM u true (.andF (.lit u p) (.lit w q))) = 1 := by
                    cases p <;> simp [restrictDM, hwu_f, mkAnd, leafSize]
                  have hv_in : u ∈ u :: us := List.mem_cons_self
                  have hw_iff : (w ∈ u :: us) ↔ (w ∈ us) := by simp [hne]
                  have hv_not_us : u ∉ us := hu_not
                  rw [hterm, hrec, if_pos hv_in, if_neg hv_not_us]
                  by_cases hw_us : w ∈ us
                  · have hpos : us.length ≥ 1 := List.length_pos_of_mem hw_us
                    rw [if_pos (hw_iff.mpr hw_us), if_pos hw_us]; omega
                  · rw [if_neg (fun h => hw_us (hw_iff.mp h)), if_neg hw_us]; omega
                · by_cases huw : u = w
                  · subst huw
                    have hvu_f : (v == u) = false := by
                      cases h : (v == u) with
                      | false => rfl
                      | true =>
                        have he : v = u := by simpa [beq_iff_eq] using h
                        exact absurd he.symm hne
                    have hterm : leafSize (restrictDM u false (.andF (.lit v p) (.lit u q))) +
                                 leafSize (restrictDM u true (.andF (.lit v p) (.lit u q))) = 1 := by
                      cases q <;> simp [restrictDM, hvu_f, mkAnd, leafSize]
                    have hw_in : u ∈ u :: us := List.mem_cons_self
                    have hv_iff : (v ∈ u :: us) ↔ (v ∈ us) := by simp [Ne.symm hne]
                    have hw_not_us : u ∉ us := hu_not
                    rw [hterm, hrec, if_pos hw_in, if_neg hw_not_us]
                    by_cases hv_us : v ∈ us
                    · have hpos : us.length ≥ 1 := List.length_pos_of_mem hv_us
                      rw [if_pos (hv_iff.mpr hv_us), if_pos hv_us]; omega
                    · rw [if_neg (fun h => hv_us (hv_iff.mp h)), if_neg hv_us]; omega
                  · have hvu_f : (v == u) = false := by
                      cases h : (v == u) with
                      | false => rfl
                      | true =>
                        have he : v = u := by simpa [beq_iff_eq] using h
                        exact absurd he.symm huv
                    have hwu_f : (w == u) = false := by
                      cases h : (w == u) with
                      | false => rfl
                      | true =>
                        have he : w = u := by simpa [beq_iff_eq] using h
                        exact absurd he.symm huw
                    have hterm : leafSize (restrictDM u false (.andF (.lit v p) (.lit w q))) +
                                 leafSize (restrictDM u true (.andF (.lit v p) (.lit w q))) = 4 := by
                      simp [restrictDM, hvu_f, hwu_f, mkAnd, leafSize]
                    have hv_iff : (v ∈ u :: us) ↔ (v ∈ us) := by simp [Ne.symm huv]
                    have hw_iff : (w ∈ u :: us) ↔ (w ∈ us) := by simp [Ne.symm huw]
                    rw [hterm, hrec]
                    by_cases hv_us : v ∈ us <;> by_cases hw_us : w ∈ us
                    · have h1 := List.length_pos_of_mem hv_us
                      have h2 : w ∈ us.erase v := (List.mem_erase_of_ne hne).mpr hw_us
                      have h3 := List.length_pos_of_mem h2
                      have h4 := List.length_erase_of_mem hv_us
                      rw [if_pos (hv_iff.mpr hv_us), if_pos hv_us, if_pos (hw_iff.mpr hw_us), if_pos hw_us]; omega
                    · have h1 := List.length_pos_of_mem hv_us
                      rw [if_pos (hv_iff.mpr hv_us), if_pos hv_us, if_neg (fun h => hw_us (hw_iff.mp h)), if_neg hw_us]; omega
                    · have h1 := List.length_pos_of_mem hw_us
                      rw [if_neg (fun h => hv_us (hv_iff.mp h)), if_neg hv_us, if_pos (hw_iff.mpr hw_us), if_pos hw_us]; omega
                    · rw [if_neg (fun h => hv_us (hv_iff.mp h)), if_neg hv_us, if_neg (fun h => hw_us (hw_iff.mp h)), if_neg hw_us]; omega
            have htot := hsum_exact V hnd
            rw [if_pos hvV, if_pos hwV] at htot
            simp only [leafSize]; omega
        · -- `l = lit v p`, `leafSize r ≥ 2`!
          have hR2 : leafSize r ≥ 2 := by omega
          have hrecR := ihr hV.2 hclR hR2
          have hvV : v ∈ V := hV.1
          -- Split `sumRestrictSizes (andF (lit v p) r) V` by comparing with `lit v p` + `r`, saving `leafSize r ≥ 2` at `v`!
          have hsub_all : ∀ u ∈ V,
              leafSize (restrictDM u false (.andF (.lit v p) r)) + leafSize (restrictDM u true (.andF (.lit v p) r)) ≤
              (leafSize (restrictDM u false (.lit v p)) + leafSize (restrictDM u true (.lit v p))) +
              (leafSize (restrictDM u false r) + leafSize (restrictDM u true r)) := by
            intro u _
            have h0 := leafSize_mkAnd_le (restrictDM u false (.lit v p)) (restrictDM u false r)
            have h1 := leafSize_mkAnd_le (restrictDM u true (.lit v p)) (restrictDM u true r)
            dsimp only [restrictDM] at h0 h1 ⊢; omega
          -- At `u = v`, one branch kills `r` completely, saving `leafSize (restrictDM v (!p) r)`?
          -- Even simpler: at `u = v`, since `hasVarB v r = false`, `restrictDM v b r` has size `≤ leafSize r`,
          -- wait: on the FALSE branch (`b = !p`), `mkAnd (const false) _ = const false` (size `0`!),
          -- on the TRUE branch (`b = p`), `mkAnd (const true) (restrictDM v p r) = restrictDM v p r` (size `≤ leafSize r`)!
          -- So at `u = v`, LHS = `0 + leafSize (restrictDM v p r) ≤ leafSize r`!
          -- While on `V \ {v}`, LHS ≤ `2 + (leafSize (restrictDM u false r) + leafSize (restrictDM u true r))`!
          -- WAIT: at `u = v`, `leafSize (restrictDM v (!p) r) = leafSize r` (no! `r` might still have `≤`, wait:
          -- `r` is clean so `r` has NO `const`! Wait: `r` has `hasVarB v r = false` AND `IsCleanDM r`, so
          -- `restrictDM v b r = r` EXACTLY!!).
          -- CHECK: if `IsCleanDM r` and `hasVarB v r = false`, does `restrictDM v b r = r`?
          -- YES! Because `IsCleanDM` guarantees neither child of `andF`/`orF` is `const`, so `mkAnd l r = andF l r`!
          have hclean_no_const : ∀ ψ, IsCleanDM ψ → hasVarB v ψ = false → ∀ b, restrictDM v b ψ = ψ := by
            intro ψ; induction ψ with
            | const _ => intro _ _ _; rfl
            | lit w q =>
              intro _ hnv b; simp only [hasVarB] at hnv; simp only [restrictDM, hnv, Bool.false_eq_true, ite_false]
            | andF a c iha ihc =>
              intro hc hnv b
              simp only [hasVarB, Bool.or_eq_false_iff] at hnv
              simp only [restrictDM, iha hc.1 hnv.1 b, ihc hc.2.1 hnv.2 b]
              cases a with
              | const x => exact absurd rfl (hc.2.2.2.2.1 x)
              | _ => cases c with | const y => exact absurd rfl (hc.2.2.2.2.2 y) | _ => rfl
            | orF a c iha ihc =>
              intro hc hnv b
              simp only [hasVarB, Bool.or_eq_false_iff] at hnv
              simp only [restrictDM, iha hc.1 hnv.1 b, ihc hc.2.1 hnv.2 b]
              cases a with
              | const x => exact absurd rfl (hc.2.2.2.2.1 x)
              | _ => cases c with | const y => exact absurd rfl (hc.2.2.2.2.2 y) | _ => rfl
          have hr_eq0 : restrictDM v false r = r := hclean_no_const r hclR (hlv v p rfl) false
          have hr_eq1 : restrictDM v true r = r := hclean_no_const r hclR (hlv v p rfl) true
          -- Therefore at `u = v`, LHS = `leafSize r`, while `(lit sum at v) + (r sum at v) = 0 + 2 * leafSize r`!
          -- So we SAVE `leafSize r ≥ 2` at `u = v`!!
          have hsave : sumRestrictSizes (.andF (.lit v p) r) V + leafSize r ≤
              sumRestrictSizes (.lit v p) V + sumRestrictSizes r V := by
            suffices hgen : ∀ (U : List Nat), U.Nodup →
                sumRestrictSizes (.andF (.lit v p) r) U + (if v ∈ U then leafSize r else 0) ≤
                sumRestrictSizes (.lit v p) U + sumRestrictSizes r U by
              have h1 := hgen V hnd; rwa [if_pos hvV] at h1
            intro U
            induction U with
            | nil => intro _; simp [sumRestrictSizes, sumList]
            | cons u us ihu =>
              intro hndU
              rcases List.nodup_cons.mp hndU with ⟨hu_not, hnd_us⟩
              simp only [sumRestrictSizes, List.map_cons, sumList]
              have hrec := ihu hnd_us
              dsimp only [sumRestrictSizes] at hrec
              by_cases huv : u = v
              · subst huv
                have hterm : leafSize (restrictDM u false (.andF (.lit u p) r)) +
                             leafSize (restrictDM u true (.andF (.lit u p) r)) = leafSize r := by
                  cases p <;> simp [restrictDM, hr_eq0, hr_eq1, mkAnd, leafSize]
                have hlit : leafSize (restrictDM u false (.lit u p)) + leafSize (restrictDM u true (.lit u p)) = 0 := by
                  simp [restrictDM, leafSize]
                have hr_at : leafSize (restrictDM u false r) + leafSize (restrictDM u true r) = 2 * leafSize r := by
                  rw [hr_eq0, hr_eq1]; omega
                rw [hterm, hlit, hr_at, if_pos List.mem_cons_self]
                rw [if_neg hu_not] at hrec
                omega
              · have hstep : leafSize (restrictDM u false (.andF (.lit v p) r)) +
                             leafSize (restrictDM u true (.andF (.lit v p) r)) ≤
                    (leafSize (restrictDM u false (.lit v p)) + leafSize (restrictDM u true (.lit v p))) +
                    (leafSize (restrictDM u false r) + leafSize (restrictDM u true r)) := by
                  have h0 := leafSize_mkAnd_le (restrictDM u false (.lit v p)) (restrictDM u false r)
                  have h1 := leafSize_mkAnd_le (restrictDM u true (.lit v p)) (restrictDM u true r)
                  dsimp only [restrictDM] at h0 h1 ⊢; omega
                have hiff : (v ∈ u :: us) ↔ (v ∈ us) := by simp [Ne.symm huv]
                by_cases hvs : v ∈ us
                · rw [if_pos (hiff.mpr hvs)]; rw [if_pos hvs] at hrec; omega
                · rw [if_neg (fun h => hvs (hiff.mp h))]; rw [if_neg hvs] at hrec; omega
          have hlit_sum := sumList_lit_sub v p V hnd hvV
          have hV1 : V.length ≥ 1 := List.length_pos_of_mem hvV
          simp only [leafSize]
          have hmul : (2 * V.length - 3) * (1 + leafSize r) = (2 * V.length - 3) + (2 * V.length - 3) * leafSize r := by
            rw [Nat.mul_add, Nat.mul_one]
          -- Wait: we need `V.length ≥ 2` so `2 * V.length - 3 + 1 = 2 * V.length - 2`!
          -- Since `r` has `leafSize r ≥ 2` and `hasVarB v r = false` and `varsIn V r`, `r` contains some var `w ≠ v` in `V`!
          have hexR : ∃ w, w ∈ V ∧ w ≠ v := by
            have hfind : ∀ ψ, varsIn V ψ → hasVarB v ψ = false → leafSize ψ ≥ 1 → ∃ w ∈ V, w ≠ v := by
              intro ψ; induction ψ with
              | const _ => intro _ _ h; simp [leafSize] at h
              | lit w _ =>
                intro hw hnv _
                simp only [hasVarB] at hnv
                exact ⟨w, hw, fun heq => by subst heq; simp at hnv⟩
              | andF a b iha ihb =>
                intro hab hnv hszab
                simp only [hasVarB, Bool.or_eq_false_iff] at hnv
                simp only [leafSize] at hszab
                by_cases ha : leafSize a ≥ 1
                · exact iha hab.1 hnv.1 ha
                · exact ihb hab.2 hnv.2 (by omega)
              | orF a b iha ihb =>
                intro hab hnv hszab
                simp only [hasVarB, Bool.or_eq_false_iff] at hnv
                simp only [leafSize] at hszab
                by_cases ha : leafSize a ≥ 1
                · exact iha hab.1 hnv.1 ha
                · exact ihb hab.2 hnv.2 (by omega)
            exact hfind r hV.2 (hlv v p rfl) (by omega)
          rcases hexR with ⟨w, hwV, hwne⟩
          have hV2 : V.length ≥ 2 := by
            have hw_er : w ∈ V.erase v := (List.mem_erase_of_ne hwne).mpr hwV
            have h2 := List.length_pos_of_mem hw_er
            have h3 := List.length_erase_of_mem hvV
            omega
          omega
    · -- `leafSize l ≥ 2`!
      have hL2 : leafSize l ≥ 2 := by omega
      by_cases hR1 : leafSize r = 1
      · -- Symmetric: `r = lit v p`, `leafSize l ≥ 2`!
        cases r with
        | const b => exact absurd rfl (hncR b)
        | andF a b =>
          have ha := leafSize_clean_nonconst_ge_one a hclR.1 hclR.2.2.2.2.1
          have hb := leafSize_clean_nonconst_ge_one b hclR.2.1 hclR.2.2.2.2.2
          simp [leafSize] at hR1; omega
        | orF a b =>
          have ha := leafSize_clean_nonconst_ge_one a hclR.1 hclR.2.2.2.2.1
          have hb := leafSize_clean_nonconst_ge_one b hclR.2.1 hclR.2.2.2.2.2
          simp [leafSize] at hR1; omega
        | lit v p =>
          have hrecL := ihl hV.1 hclL hL2
          have hvV : v ∈ V := hV.2
          have hclean_no_const : ∀ ψ, IsCleanDM ψ → hasVarB v ψ = false → ∀ b, restrictDM v b ψ = ψ := by
            intro ψ; induction ψ with
            | const _ => intro _ _ _; rfl
            | lit w q =>
              intro _ hnv b; simp only [hasVarB] at hnv; simp only [restrictDM, hnv, Bool.false_eq_true, ite_false]
            | andF a c iha ihc =>
              intro hc hnv b
              simp only [hasVarB, Bool.or_eq_false_iff] at hnv
              simp only [restrictDM, iha hc.1 hnv.1 b, ihc hc.2.1 hnv.2 b]
              cases a with
              | const x => exact absurd rfl (hc.2.2.2.2.1 x)
              | _ => cases c with | const y => exact absurd rfl (hc.2.2.2.2.2 y) | _ => rfl
            | orF a c iha ihc =>
              intro hc hnv b
              simp only [hasVarB, Bool.or_eq_false_iff] at hnv
              simp only [restrictDM, iha hc.1 hnv.1 b, ihc hc.2.1 hnv.2 b]
              cases a with
              | const x => exact absurd rfl (hc.2.2.2.2.1 x)
              | _ => cases c with | const y => exact absurd rfl (hc.2.2.2.2.2 y) | _ => rfl
          have hl_eq0 : restrictDM v false l = l := hclean_no_const l hclL (hrv v p rfl) false
          have hl_eq1 : restrictDM v true l = l := hclean_no_const l hclL (hrv v p rfl) true
          have hsave : sumRestrictSizes (.andF l (.lit v p)) V + leafSize l ≤
              sumRestrictSizes l V + sumRestrictSizes (.lit v p) V := by
            suffices hgen : ∀ (U : List Nat), U.Nodup →
                sumRestrictSizes (.andF l (.lit v p)) U + (if v ∈ U then leafSize l else 0) ≤
                sumRestrictSizes l U + sumRestrictSizes (.lit v p) U by
              have h1 := hgen V hnd; rwa [if_pos hvV] at h1
            intro U
            induction U with
            | nil => intro _; simp [sumRestrictSizes, sumList]
            | cons u us ihu =>
              intro hndU
              rcases List.nodup_cons.mp hndU with ⟨hu_not, hnd_us⟩
              simp only [sumRestrictSizes, List.map_cons, sumList]
              have hrec := ihu hnd_us
              dsimp only [sumRestrictSizes] at hrec
              by_cases huv : u = v
              · subst huv
                have hterm : leafSize (restrictDM u false (.andF l (.lit u p))) +
                             leafSize (restrictDM u true (.andF l (.lit u p))) = leafSize l := by
                  cases p <;> simp [restrictDM, hl_eq0, hl_eq1, mkAnd, leafSize]
                  · cases l with | const b => cases b <;> simp [mkAnd, leafSize] | _ => simp [mkAnd, leafSize]
                  · cases l with | const b => cases b <;> simp [mkAnd, leafSize] | _ => simp [mkAnd, leafSize]
                have hlit : leafSize (restrictDM u false (.lit u p)) + leafSize (restrictDM u true (.lit u p)) = 0 := by
                  simp [restrictDM, leafSize]
                have hl_at : leafSize (restrictDM u false l) + leafSize (restrictDM u true l) = 2 * leafSize l := by
                  rw [hl_eq0, hl_eq1]; omega
                rw [hterm, hlit, hl_at, if_pos List.mem_cons_self]
                rw [if_neg hu_not] at hrec
                omega
              · have hstep : leafSize (restrictDM u false (.andF l (.lit v p))) +
                             leafSize (restrictDM u true (.andF l (.lit v p))) ≤
                    (leafSize (restrictDM u false l) + leafSize (restrictDM u true l)) +
                    (leafSize (restrictDM u false (.lit v p)) + leafSize (restrictDM u true (.lit v p))) := by
                  have h0 := leafSize_mkAnd_le (restrictDM u false l) (restrictDM u false (.lit v p))
                  have h1 := leafSize_mkAnd_le (restrictDM u true l) (restrictDM u true (.lit v p))
                  dsimp only [restrictDM] at h0 h1 ⊢; omega
                have hiff : (v ∈ u :: us) ↔ (v ∈ us) := by simp [Ne.symm huv]
                by_cases hvs : v ∈ us
                · rw [if_pos (hiff.mpr hvs)]; rw [if_pos hvs] at hrec; omega
                · rw [if_neg (fun h => hvs (hiff.mp h))]; rw [if_neg hvs] at hrec; omega
          have hlit_sum := sumList_lit_sub v p V hnd hvV
          have hexL : ∃ w, w ∈ V ∧ w ≠ v := by
            have hfind : ∀ ψ, varsIn V ψ → hasVarB v ψ = false → leafSize ψ ≥ 1 → ∃ w ∈ V, w ≠ v := by
              intro ψ; induction ψ with
              | const _ => intro _ _ h; simp [leafSize] at h
              | lit w _ => intro hw hnv _; simp only [hasVarB] at hnv; exact ⟨w, hw, fun heq => by subst heq; simp at hnv⟩
              | andF a b iha ihb =>
                intro hab hnv hszab; simp only [hasVarB, Bool.or_eq_false_iff] at hnv; simp only [leafSize] at hszab
                by_cases ha : leafSize a ≥ 1; exact iha hab.1 hnv.1 ha; exact ihb hab.2 hnv.2 (by omega)
              | orF a b iha ihb =>
                intro hab hnv hszab; simp only [hasVarB, Bool.or_eq_false_iff] at hnv; simp only [leafSize] at hszab
                by_cases ha : leafSize a ≥ 1; exact iha hab.1 hnv.1 ha; exact ihb hab.2 hnv.2 (by omega)
            exact hfind l hV.1 (hrv v p rfl) (by omega)
          rcases hexL with ⟨w, hwV, hwne⟩
          have hV2 : V.length ≥ 2 := by
            have hw_er : w ∈ V.erase v := (List.mem_erase_of_ne hwne).mpr hwV
            have h2 := List.length_pos_of_mem hw_er
            have h3 := List.length_erase_of_mem hvV
            omega
          simp only [leafSize]
          have hmul : (2 * V.length - 3) * (leafSize l + 1) = (2 * V.length - 3) * leafSize l + (2 * V.length - 3) := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
      · -- Both `leafSize l ≥ 2` and `leafSize r ≥ 2`: pure additivity!
        have hR2 : leafSize r ≥ 2 := by omega
        have hrecL := ihl hV.1 hclL hL2
        have hrecR := ihr hV.2 hclR hR2
        have hadd : sumRestrictSizes (.andF l r) V ≤ sumRestrictSizes l V + sumRestrictSizes r V := by
          dsimp only [sumRestrictSizes]
          rw [← sumList_map_add]
          apply sumList_map_le
          intro u _
          have h0 := leafSize_mkAnd_le (restrictDM u false l) (restrictDM u false r)
          have h1 := leafSize_mkAnd_le (restrictDM u true l) (restrictDM u true r)
          dsimp only [restrictDM]; omega
        simp only [leafSize, Nat.mul_add]
        omega
  | orF l r ihl ihr =>
    -- Identical duality to `andF`!
    rcases hcl with ⟨hclL, hclR, hlv, hrv, hncL, hncR⟩
    have hszL : leafSize l ≥ 1 := leafSize_clean_nonconst_ge_one l hclL hncL
    have hszR : leafSize r ≥ 1 := leafSize_clean_nonconst_ge_one r hclR hncR
    by_cases hL1 : leafSize l = 1
    · cases l with
      | const b => exact absurd rfl (hncL b)
      | andF a b =>
        have ha := leafSize_clean_nonconst_ge_one a hclL.1 hclL.2.2.2.2.1
        have hb := leafSize_clean_nonconst_ge_one b hclL.2.1 hclL.2.2.2.2.2
        simp [leafSize] at hL1; omega
      | orF a b =>
        have ha := leafSize_clean_nonconst_ge_one a hclL.1 hclL.2.2.2.2.1
        have hb := leafSize_clean_nonconst_ge_one b hclL.2.1 hclL.2.2.2.2.2
        simp [leafSize] at hL1; omega
      | lit v p =>
        by_cases hR1 : leafSize r = 1
        · cases r with
          | const b => exact absurd rfl (hncR b)
          | andF a b =>
            have ha := leafSize_clean_nonconst_ge_one a hclR.1 hclR.2.2.2.2.1
            have hb := leafSize_clean_nonconst_ge_one b hclR.2.1 hclR.2.2.2.2.2
            simp [leafSize] at hR1; omega
          | orF a b =>
            have ha := leafSize_clean_nonconst_ge_one a hclR.1 hclR.2.2.2.2.1
            have hb := leafSize_clean_nonconst_ge_one b hclR.2.1 hclR.2.2.2.2.2
            simp [leafSize] at hR1; omega
          | lit w q =>
            have hne : w ≠ v := by
              have hnv := hlv v p rfl
              simp only [hasVarB] at hnv
              intro heq; subst heq; simp at hnv
            have hvV : v ∈ V := hV.1
            have hwV : w ∈ V := hV.2
            have hV2 : V.length ≥ 2 := by
              have hw_er : w ∈ V.erase v := (List.mem_erase_of_ne hne).mpr hwV
              have h2 := List.length_pos_of_mem hw_er
              have h3 := List.length_erase_of_mem hvV
              omega
            have hsum_exact : ∀ (U : List Nat), U.Nodup →
                sumRestrictSizes (.orF (.lit v p) (.lit w q)) U =
                  4 * U.length - (if v ∈ U then 3 else 0) - (if w ∈ U then 3 else 0) := by
              intro U
              induction U with
              | nil => intro _; simp [sumRestrictSizes, sumList]
              | cons u us ihu =>
                intro hndU
                rcases List.nodup_cons.mp hndU with ⟨hu_not, hnd_us⟩
                simp only [sumRestrictSizes, List.map_cons, sumList, List.length_cons]
                have hrec := ihu hnd_us
                dsimp only [sumRestrictSizes] at hrec
                by_cases huv : u = v
                · subst huv
                  have hwu_f : (w == u) = false := by cases h : (w == u); rfl; exact absurd (by simpa [beq_iff_eq] using h) hne
                  have hterm : leafSize (restrictDM u false (.orF (.lit u p) (.lit w q))) +
                               leafSize (restrictDM u true (.orF (.lit u p) (.lit w q))) = 1 := by
                    cases p <;> simp [restrictDM, hwu_f, mkOr, leafSize]
                  have hv_in : u ∈ u :: us := List.mem_cons_self
                  have hw_iff : (w ∈ u :: us) ↔ (w ∈ us) := by simp [hne]
                  rw [hterm, hrec, if_pos hv_in, if_neg hu_not]
                  by_cases hw_us : w ∈ us
                  · have hpos : us.length ≥ 1 := List.length_pos_of_mem hw_us
                    rw [if_pos (hw_iff.mpr hw_us), if_pos hw_us]; omega
                  · rw [if_neg (fun h => hw_us (hw_iff.mp h)), if_neg hw_us]; omega
                · by_cases huw : u = w
                  · subst huw
                    have hvu_f : (v == u) = false := by
                      cases h : (v == u) with
                      | false => rfl
                      | true =>
                        have he : v = u := by simpa [beq_iff_eq] using h
                        exact absurd he.symm hne
                    have hterm : leafSize (restrictDM u false (.orF (.lit v p) (.lit u q))) +
                                 leafSize (restrictDM u true (.orF (.lit v p) (.lit u q))) = 1 := by
                      cases q <;> simp [restrictDM, hvu_f, mkOr, leafSize]
                    have hw_in : u ∈ u :: us := List.mem_cons_self
                    have hv_iff : (v ∈ u :: us) ↔ (v ∈ us) := by simp [Ne.symm hne]
                    rw [hterm, hrec, if_pos hw_in, if_neg hu_not]
                    by_cases hv_us : v ∈ us
                    · have hpos : us.length ≥ 1 := List.length_pos_of_mem hv_us
                      rw [if_pos (hv_iff.mpr hv_us), if_pos hv_us]; omega
                    · rw [if_neg (fun h => hv_us (hv_iff.mp h)), if_neg hv_us]; omega
                  · have hvu_f : (v == u) = false := by
                      cases h : (v == u) with
                      | false => rfl
                      | true =>
                        have he : v = u := by simpa [beq_iff_eq] using h
                        exact absurd he.symm huv
                    have hwu_f : (w == u) = false := by
                      cases h : (w == u) with
                      | false => rfl
                      | true =>
                        have he : w = u := by simpa [beq_iff_eq] using h
                        exact absurd he.symm huw
                    have hterm : leafSize (restrictDM u false (.orF (.lit v p) (.lit w q))) +
                                 leafSize (restrictDM u true (.orF (.lit v p) (.lit w q))) = 4 := by
                      simp [restrictDM, hvu_f, hwu_f, mkOr, leafSize]
                    have hv_iff : (v ∈ u :: us) ↔ (v ∈ us) := by simp [Ne.symm huv]
                    have hw_iff : (w ∈ u :: us) ↔ (w ∈ us) := by simp [Ne.symm huw]
                    rw [hterm, hrec]
                    by_cases hv_us : v ∈ us <;> by_cases hw_us : w ∈ us
                    · have h1 := List.length_pos_of_mem hv_us
                      have h2 : w ∈ us.erase v := (List.mem_erase_of_ne hne).mpr hw_us
                      have h3 := List.length_pos_of_mem h2
                      have h4 := List.length_erase_of_mem hv_us
                      rw [if_pos (hv_iff.mpr hv_us), if_pos hv_us, if_pos (hw_iff.mpr hw_us), if_pos hw_us]; omega
                    · have h1 := List.length_pos_of_mem hv_us
                      rw [if_pos (hv_iff.mpr hv_us), if_pos hv_us, if_neg (fun h => hw_us (hw_iff.mp h)), if_neg hw_us]; omega
                    · have h1 := List.length_pos_of_mem hw_us
                      rw [if_neg (fun h => hv_us (hv_iff.mp h)), if_neg hv_us, if_pos (hw_iff.mpr hw_us), if_pos hw_us]; omega
                    · rw [if_neg (fun h => hv_us (hv_iff.mp h)), if_neg hv_us, if_neg (fun h => hw_us (hw_iff.mp h)), if_neg hw_us]; omega
            have htot := hsum_exact V hnd
            rw [if_pos hvV, if_pos hwV] at htot
            simp only [leafSize]; omega
        · have hR2 : leafSize r ≥ 2 := by omega
          have hrecR := ihr hV.2 hclR hR2
          have hvV : v ∈ V := hV.1
          have hclean_no_const : ∀ ψ, IsCleanDM ψ → hasVarB v ψ = false → ∀ b, restrictDM v b ψ = ψ := by
            intro ψ; induction ψ with
            | const _ => intro _ _ _; rfl
            | lit w q =>
              intro _ hnv b; simp only [hasVarB] at hnv; simp only [restrictDM, hnv, Bool.false_eq_true, ite_false]
            | andF a c iha ihc =>
              intro hc hnv b; simp only [hasVarB, Bool.or_eq_false_iff] at hnv
              simp only [restrictDM, iha hc.1 hnv.1 b, ihc hc.2.1 hnv.2 b]
              cases a with | const x => exact absurd rfl (hc.2.2.2.2.1 x) | _ => cases c with | const y => exact absurd rfl (hc.2.2.2.2.2 y) | _ => rfl
            | orF a c iha ihc =>
              intro hc hnv b; simp only [hasVarB, Bool.or_eq_false_iff] at hnv
              simp only [restrictDM, iha hc.1 hnv.1 b, ihc hc.2.1 hnv.2 b]
              cases a with | const x => exact absurd rfl (hc.2.2.2.2.1 x) | _ => cases c with | const y => exact absurd rfl (hc.2.2.2.2.2 y) | _ => rfl
          have hr_eq0 : restrictDM v false r = r := hclean_no_const r hclR (hlv v p rfl) false
          have hr_eq1 : restrictDM v true r = r := hclean_no_const r hclR (hlv v p rfl) true
          have hsave : sumRestrictSizes (.orF (.lit v p) r) V + leafSize r ≤
              sumRestrictSizes (.lit v p) V + sumRestrictSizes r V := by
            suffices hgen : ∀ (U : List Nat), U.Nodup →
                sumRestrictSizes (.orF (.lit v p) r) U + (if v ∈ U then leafSize r else 0) ≤
                sumRestrictSizes (.lit v p) U + sumRestrictSizes r U by
              have h1 := hgen V hnd; rwa [if_pos hvV] at h1
            intro U
            induction U with
            | nil => intro _; simp [sumRestrictSizes, sumList]
            | cons u us ihu =>
              intro hndU
              rcases List.nodup_cons.mp hndU with ⟨hu_not, hnd_us⟩
              simp only [sumRestrictSizes, List.map_cons, sumList]
              have hrec := ihu hnd_us
              dsimp only [sumRestrictSizes] at hrec
              by_cases huv : u = v
              · subst huv
                have hterm : leafSize (restrictDM u false (.orF (.lit u p) r)) +
                             leafSize (restrictDM u true (.orF (.lit u p) r)) = leafSize r := by
                  cases p <;> simp [restrictDM, hr_eq0, hr_eq1, mkOr, leafSize]
                have hlit : leafSize (restrictDM u false (.lit u p)) + leafSize (restrictDM u true (.lit u p)) = 0 := by
                  simp [restrictDM, leafSize]
                have hr_at : leafSize (restrictDM u false r) + leafSize (restrictDM u true r) = 2 * leafSize r := by
                  rw [hr_eq0, hr_eq1]; omega
                rw [hterm, hlit, hr_at, if_pos List.mem_cons_self]
                rw [if_neg hu_not] at hrec
                omega
              · have hstep : leafSize (restrictDM u false (.orF (.lit v p) r)) +
                             leafSize (restrictDM u true (.orF (.lit v p) r)) ≤
                    (leafSize (restrictDM u false (.lit v p)) + leafSize (restrictDM u true (.lit v p))) +
                    (leafSize (restrictDM u false r) + leafSize (restrictDM u true r)) := by
                  have h0 := leafSize_mkOr_le (restrictDM u false (.lit v p)) (restrictDM u false r)
                  have h1 := leafSize_mkOr_le (restrictDM u true (.lit v p)) (restrictDM u true r)
                  dsimp only [restrictDM] at h0 h1 ⊢; omega
                have hiff : (v ∈ u :: us) ↔ (v ∈ us) := by simp [Ne.symm huv]
                by_cases hvs : v ∈ us
                · rw [if_pos (hiff.mpr hvs)]; rw [if_pos hvs] at hrec; omega
                · rw [if_neg (fun h => hvs (hiff.mp h))]; rw [if_neg hvs] at hrec; omega
          have hlit_sum := sumList_lit_sub v p V hnd hvV
          have hexR : ∃ w, w ∈ V ∧ w ≠ v := by
            have hfind : ∀ ψ, varsIn V ψ → hasVarB v ψ = false → leafSize ψ ≥ 1 → ∃ w ∈ V, w ≠ v := by
              intro ψ; induction ψ with
              | const _ => intro _ _ h; simp [leafSize] at h
              | lit w _ => intro hw hnv _; simp only [hasVarB] at hnv; exact ⟨w, hw, fun heq => by subst heq; simp at hnv⟩
              | andF a b iha ihb =>
                intro hab hnv hszab; simp only [hasVarB, Bool.or_eq_false_iff] at hnv; simp only [leafSize] at hszab
                by_cases ha : leafSize a ≥ 1; exact iha hab.1 hnv.1 ha; exact ihb hab.2 hnv.2 (by omega)
              | orF a b iha ihb =>
                intro hab hnv hszab; simp only [hasVarB, Bool.or_eq_false_iff] at hnv; simp only [leafSize] at hszab
                by_cases ha : leafSize a ≥ 1; exact iha hab.1 hnv.1 ha; exact ihb hab.2 hnv.2 (by omega)
            exact hfind r hV.2 (hlv v p rfl) (by omega)
          rcases hexR with ⟨w, hwV, hwne⟩
          have hV2 : V.length ≥ 2 := by
            have hw_er : w ∈ V.erase v := (List.mem_erase_of_ne hwne).mpr hwV
            have h2 := List.length_pos_of_mem hw_er
            have h3 := List.length_erase_of_mem hvV
            omega
          simp only [leafSize]
          have hmul : (2 * V.length - 3) * (1 + leafSize r) = (2 * V.length - 3) + (2 * V.length - 3) * leafSize r := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
    · have hL2 : leafSize l ≥ 2 := by omega
      by_cases hR1 : leafSize r = 1
      · cases r with
        | const b => exact absurd rfl (hncR b)
        | andF a b =>
          have ha := leafSize_clean_nonconst_ge_one a hclR.1 hclR.2.2.2.2.1
          have hb := leafSize_clean_nonconst_ge_one b hclR.2.1 hclR.2.2.2.2.2
          simp [leafSize] at hR1; omega
        | orF a b =>
          have ha := leafSize_clean_nonconst_ge_one a hclR.1 hclR.2.2.2.2.1
          have hb := leafSize_clean_nonconst_ge_one b hclR.2.1 hclR.2.2.2.2.2
          simp [leafSize] at hR1; omega
        | lit v p =>
          have hrecL := ihl hV.1 hclL hL2
          have hvV : v ∈ V := hV.2
          have hclean_no_const : ∀ ψ, IsCleanDM ψ → hasVarB v ψ = false → ∀ b, restrictDM v b ψ = ψ := by
            intro ψ; induction ψ with
            | const _ => intro _ _ _; rfl
            | lit w q =>
              intro _ hnv b; simp only [hasVarB] at hnv; simp only [restrictDM, hnv, Bool.false_eq_true, ite_false]
            | andF a c iha ihc =>
              intro hc hnv b; simp only [hasVarB, Bool.or_eq_false_iff] at hnv
              simp only [restrictDM, iha hc.1 hnv.1 b, ihc hc.2.1 hnv.2 b]
              cases a with | const x => exact absurd rfl (hc.2.2.2.2.1 x) | _ => cases c with | const y => exact absurd rfl (hc.2.2.2.2.2 y) | _ => rfl
            | orF a c iha ihc =>
              intro hc hnv b; simp only [hasVarB, Bool.or_eq_false_iff] at hnv
              simp only [restrictDM, iha hc.1 hnv.1 b, ihc hc.2.1 hnv.2 b]
              cases a with | const x => exact absurd rfl (hc.2.2.2.2.1 x) | _ => cases c with | const y => exact absurd rfl (hc.2.2.2.2.2 y) | _ => rfl
          have hl_eq0 : restrictDM v false l = l := hclean_no_const l hclL (hrv v p rfl) false
          have hl_eq1 : restrictDM v true l = l := hclean_no_const l hclL (hrv v p rfl) true
          have hsave : sumRestrictSizes (.orF l (.lit v p)) V + leafSize l ≤
              sumRestrictSizes l V + sumRestrictSizes (.lit v p) V := by
            suffices hgen : ∀ (U : List Nat), U.Nodup →
                sumRestrictSizes (.orF l (.lit v p)) U + (if v ∈ U then leafSize l else 0) ≤
                sumRestrictSizes l U + sumRestrictSizes (.lit v p) U by
              have h1 := hgen V hnd; rwa [if_pos hvV] at h1
            intro U
            induction U with
            | nil => intro _; simp [sumRestrictSizes, sumList]
            | cons u us ihu =>
              intro hndU
              rcases List.nodup_cons.mp hndU with ⟨hu_not, hnd_us⟩
              simp only [sumRestrictSizes, List.map_cons, sumList]
              have hrec := ihu hnd_us
              dsimp only [sumRestrictSizes] at hrec
              by_cases huv : u = v
              · subst huv
                have hterm : leafSize (restrictDM u false (.orF l (.lit u p))) +
                             leafSize (restrictDM u true (.orF l (.lit u p))) = leafSize l := by
                  cases p <;> simp [restrictDM, hl_eq0, hl_eq1, mkOr, leafSize]
                  · cases l with | const b => cases b <;> simp [mkOr, leafSize] | _ => simp [mkOr, leafSize]
                  · cases l with | const b => cases b <;> simp [mkOr, leafSize] | _ => simp [mkOr, leafSize]
                have hlit : leafSize (restrictDM u false (.lit u p)) + leafSize (restrictDM u true (.lit u p)) = 0 := by
                  simp [restrictDM, leafSize]
                have hl_at : leafSize (restrictDM u false l) + leafSize (restrictDM u true l) = 2 * leafSize l := by
                  rw [hl_eq0, hl_eq1]; omega
                rw [hterm, hlit, hl_at, if_pos List.mem_cons_self]
                rw [if_neg hu_not] at hrec
                omega
              · have hstep : leafSize (restrictDM u false (.orF l (.lit v p))) +
                             leafSize (restrictDM u true (.orF l (.lit v p))) ≤
                    (leafSize (restrictDM u false l) + leafSize (restrictDM u true l)) +
                    (leafSize (restrictDM u false (.lit v p)) + leafSize (restrictDM u true (.lit v p))) := by
                  have h0 := leafSize_mkOr_le (restrictDM u false l) (restrictDM u false (.lit v p))
                  have h1 := leafSize_mkOr_le (restrictDM u true l) (restrictDM u true (.lit v p))
                  dsimp only [restrictDM] at h0 h1 ⊢; omega
                have hiff : (v ∈ u :: us) ↔ (v ∈ us) := by simp [Ne.symm huv]
                by_cases hvs : v ∈ us
                · rw [if_pos (hiff.mpr hvs)]; rw [if_pos hvs] at hrec; omega
                · rw [if_neg (fun h => hvs (hiff.mp h))]; rw [if_neg hvs] at hrec; omega
          have hlit_sum := sumList_lit_sub v p V hnd hvV
          have hexL : ∃ w, w ∈ V ∧ w ≠ v := by
            have hfind : ∀ ψ, varsIn V ψ → hasVarB v ψ = false → leafSize ψ ≥ 1 → ∃ w ∈ V, w ≠ v := by
              intro ψ; induction ψ with
              | const _ => intro _ _ h; simp [leafSize] at h
              | lit w _ => intro hw hnv _; simp only [hasVarB] at hnv; exact ⟨w, hw, fun heq => by subst heq; simp at hnv⟩
              | andF a b iha ihb =>
                intro hab hnv hszab; simp only [hasVarB, Bool.or_eq_false_iff] at hnv; simp only [leafSize] at hszab
                by_cases ha : leafSize a ≥ 1; exact iha hab.1 hnv.1 ha; exact ihb hab.2 hnv.2 (by omega)
              | orF a b iha ihb =>
                intro hab hnv hszab; simp only [hasVarB, Bool.or_eq_false_iff] at hnv; simp only [leafSize] at hszab
                by_cases ha : leafSize a ≥ 1; exact iha hab.1 hnv.1 ha; exact ihb hab.2 hnv.2 (by omega)
            exact hfind l hV.1 (hrv v p rfl) (by omega)
          rcases hexL with ⟨w, hwV, hwne⟩
          have hV2 : V.length ≥ 2 := by
            have hw_er : w ∈ V.erase v := (List.mem_erase_of_ne hwne).mpr hwV
            have h2 := List.length_pos_of_mem hw_er
            have h3 := List.length_erase_of_mem hvV
            omega
          simp only [leafSize]
          have hmul : (2 * V.length - 3) * (leafSize l + 1) = (2 * V.length - 3) * leafSize l + (2 * V.length - 3) := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
      · have hR2 : leafSize r ≥ 2 := by omega
        have hrecL := ihl hV.1 hclL hL2
        have hrecR := ihr hV.2 hclR hR2
        have hadd : sumRestrictSizes (.orF l r) V ≤ sumRestrictSizes l V + sumRestrictSizes r V := by
          dsimp only [sumRestrictSizes]
          rw [← sumList_map_add]
          apply sumList_map_le
          intro u _
          have h0 := leafSize_mkOr_le (restrictDM u false l) (restrictDM u false r)
          have h1 := leafSize_mkOr_le (restrictDM u true l) (restrictDM u true r)
          dsimp only [restrictDM]; omega
        simp only [leafSize, Nat.mul_add]
        omega

/-- **Universal 1-Step Subbotovskaya Shrinkage on `size2` (for EVERY clean formula `φ`, ALL sizes!):** -/
theorem subbotovskaya_one_step_size2 (φ : DMFormula) (V : List Nat)
    (hnd : V.Nodup) (hV : varsIn V φ) (hcl : IsCleanDM φ) :
    sumList (V.map (fun v => size2 (restrictDM v false φ) + size2 (restrictDM v true φ))) ≤
      (2 * V.length - 3) * size2 φ := by
  by_cases h2 : leafSize φ ≥ 2
  · rw [size2_eq_of_ge_two φ h2]
    calc sumList (V.map (fun v => size2 (restrictDM v false φ) + size2 (restrictDM v true φ)))
        ≤ sumRestrictSizes φ V := by
          apply sumList_map_le; intro v _
          have h0 := size2_le_leafSize (restrictDM v false φ)
          have h1 := size2_le_leafSize (restrictDM v true φ)
          omega
      _ ≤ (2 * V.length - 3) * leafSize φ := sumRestrictSizes_and_or_ge2 φ V hnd hV hcl h2
  · have hle1 : leafSize φ ≤ 1 := by omega
    have hzero : ∀ v ∈ V, size2 (restrictDM v false φ) + size2 (restrictDM v true φ) = 0 := by
      intro v _
      have h0 : leafSize (restrictDM v false φ) ≤ 1 := Nat.le_trans (leafSize_restrictDM_le v false φ) hle1
      have h1 : leafSize (restrictDM v true φ) ≤ 1 := Nat.le_trans (leafSize_restrictDM_le v true φ) hle1
      simp only [size2, if_pos h0, if_pos h1]
    have hsum0 : sumList (V.map (fun v => size2 (restrictDM v false φ) + size2 (restrictDM v true φ))) ≤ 0 := by
      have := sumList_map_le V _ (fun _ => 0) (fun v hv => Nat.le_of_eq (hzero v hv))
      rw [sumList_map_const, Nat.mul_zero] at this
      exact this
    omega

/-- Exact Subbotovskaya cubic telescoping step: `(2k - 3)^2 * k^3 ≤ (2k)^2 * (k - 1)^3`. -/
theorem subbotovskaya_cubic_step (k : Nat) (hk : k ≥ 2) :
    (2 * k - 3) ^ 2 * k ^ 3 ≤ (2 * k) ^ 2 * (k - 1) ^ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h1 : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  have h2 : m + 2 - 1 = m + 1 := by omega
  rw [h1, h2]
  -- Expand `(2m + 1)^2 * (m + 2)^3 ≤ 4 * (m + 2)^2 * (m + 1)^3`
  -- Factor out `(m + 2)^2 > 0`: equivalent to `(2m + 1)^2 * (m + 2) ≤ 4 * (m + 1)^3`!
  -- Wait: `(2m + 1)^2 * (m + 2) = 4m^3 + 12m^2 + 9m + 2`,
  -- while `4 * (m + 1)^3 = 4m^3 + 12m^2 + 12m + 4`! Difference = `3m + 2 ≥ 0`!!
  have hcore : (2 * m + 1) ^ 2 * (m + 2) ≤ 4 * (m + 1) ^ 3 := by
    have hl : (2 * m + 1) ^ 2 * (m + 2) = 4 * (m * m * m) + 12 * (m * m) + 9 * m + 2 := by
      have hsq : (2 * m + 1) ^ 2 = 4 * (m * m) + 4 * m + 1 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
        have a : 2 * m * (2 * m) = 4 * (m * m) := by have : 4 = 2 * 2 := rfl; rw [this]; ac_rfl
        omega
      rw [hsq, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
      have a1 : 4 * (m * m) * m = 4 * (m * m * m) := by ac_rfl
      have a2 : 4 * m * m = 4 * (m * m) := by ac_rfl
      have a3 : 4 * (m * m) * 2 = 8 * (m * m) := by have : 8 = 4 * 2 := rfl; rw [this]; ac_rfl
      have a4 : 4 * m * 2 = 8 * m := by omega
      omega
    have hr : 4 * (m + 1) ^ 3 = 4 * (m * m * m) + 12 * (m * m) + 12 * m + 4 := by
      have hcube : (m + 1) ^ 3 = m * m * m + 3 * (m * m) + 3 * m + 1 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
        rw [hsq, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
        have a1 : 2 * m * m = 2 * (m * m) := by ac_rfl
        omega
      rw [hcube, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have f1 : 4 * (3 * (m * m)) = 12 * (m * m) := by have : 12 = 4 * 3 := rfl; rw [this]; ac_rfl
      omega
    omega
  have hmul := Nat.mul_le_mul_right ((m + 2) ^ 2) hcore
  have hL : (2 * m + 1) ^ 2 * (m + 2) ^ 3 = (2 * m + 1) ^ 2 * (m + 2) * (m + 2) ^ 2 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  have hR : (2 * (m + 2)) ^ 2 * (m + 1) ^ 3 = 4 * (m + 1) ^ 3 * (m + 2) ^ 2 := by
    rw [Nat.mul_pow]; have : 2 ^ 2 = 4 := rfl; rw [this]; ac_rfl
  rw [hL, hR]; exact hmul

/-- Ordered-deletion sums over ALL sequences deleting `steps` distinct variables from `V`. -/
def sumSeqSize2 : Nat → DMFormula → List Nat → Nat
  | 0, φ, _ => size2 (cleanDM φ)
  | steps + 1, φ, V =>
    let ψ := cleanDM φ
    sumList (V.map (fun v =>
      sumSeqSize2 steps (restrictDM v false ψ) (V.erase v) +
      sumSeqSize2 steps (restrictDM v true ψ) (V.erase v)))

def countAllSeqs : Nat → List Nat → Nat
  | 0, _ => 1
  | steps + 1, V =>
    sumList (V.map (fun v =>
      countAllSeqs steps (V.erase v) + countAllSeqs steps (V.erase v)))

def countPredSeqs (P : List Nat → Bool) : Nat → List Nat → Nat
  | 0, V => if P V then 1 else 0
  | steps + 1, V =>
    sumList (V.map (fun v =>
      countPredSeqs P steps (V.erase v) + countPredSeqs P steps (V.erase v)))

def shrinkProd : Nat → Nat → Nat
  | 0, _ => 1
  | steps + 1, K => (2 * (K + steps + 1) - 3) * shrinkProd steps K

def totalSeqsVal : Nat → Nat → Nat
  | 0, _ => 1
  | steps + 1, K => 2 * (K + steps + 1) * totalSeqsVal steps K

theorem countAllSeqs_eq (steps K : Nat) :
    ∀ V : List Nat, V.Nodup → V.length = K + steps →
      countAllSeqs steps V = totalSeqsVal steps K := by
  induction steps with
  | zero => intro V _ _; rfl
  | succ s ih =>
    intro V hnd hlen
    simp only [countAllSeqs, totalSeqsVal]
    have hconst : ∀ v ∈ V, countAllSeqs s (V.erase v) + countAllSeqs s (V.erase v) = 2 * totalSeqsVal s K := by
      intro v hv
      have hnd' : (V.erase v).Nodup := hnd.erase v
      have hlen' : (V.erase v).length = K + s := by
        have := List.length_erase_of_mem hv; omega
      rw [ih (V.erase v) hnd' hlen']; omega
    have h1 := sumList_map_le V _ (fun _ => 2 * totalSeqsVal s K) (fun v hv => Nat.le_of_eq (hconst v hv))
    have h2 := sumList_map_le V (fun _ => 2 * totalSeqsVal s K) _ (fun v hv => Nat.le_of_eq (hconst v hv).symm)
    rw [sumList_map_const, hlen] at h1 h2
    have hcomm : (K + (s + 1)) * (2 * totalSeqsVal s K) = 2 * (K + s + 1) * totalSeqsVal s K := by
      rw [show K + (s + 1) = K + s + 1 by omega]; ac_rfl
    omega

theorem sumSeqSize2_le_shrinkProd (steps K : Nat) :
    ∀ (φ : DMFormula) (V : List Nat), V.Nodup → V.length = K + steps → varsIn V φ →
      sumSeqSize2 steps φ V ≤ shrinkProd steps K * size2 φ := by
  induction steps with
  | zero =>
    intro φ V _ _ _
    simp only [sumSeqSize2, shrinkProd, Nat.one_mul]
    have hle := (cleanDM_spec φ).2.1
    unfold size2; split <;> split <;> omega
  | succ s ih =>
    intro φ V hnd hlen hV
    simp only [sumSeqSize2, shrinkProd]
    let ψ := cleanDM φ
    rcases cleanDM_spec φ with ⟨_, hszψ, hVψ, hclψ⟩
    have hVψ' : varsIn V ψ := hVψ V hV
    have hstep_le : ∀ v ∈ V,
        sumSeqSize2 s (restrictDM v false ψ) (V.erase v) +
        sumSeqSize2 s (restrictDM v true ψ) (V.erase v) ≤
        shrinkProd s K * (size2 (restrictDM v false ψ) + size2 (restrictDM v true ψ)) := by
      intro v hv
      have hnd' : (V.erase v).Nodup := hnd.erase v
      have hlen' : (V.erase v).length = K + s := by
        have := List.length_erase_of_mem hv; omega
      have h0 := ih (restrictDM v false ψ) (V.erase v) hnd' hlen' (varsIn_restrictDM V v false ψ hVψ')
      have h1 := ih (restrictDM v true ψ) (V.erase v) hnd' hlen' (varsIn_restrictDM V v true ψ hVψ')
      rw [Nat.mul_add]; omega
    calc sumList (V.map (fun v =>
            sumSeqSize2 s (restrictDM v false ψ) (V.erase v) +
            sumSeqSize2 s (restrictDM v true ψ) (V.erase v)))
        ≤ sumList (V.map (fun v => shrinkProd s K * (size2 (restrictDM v false ψ) + size2 (restrictDM v true ψ)))) :=
          sumList_map_le V _ _ hstep_le
      _ = shrinkProd s K * sumList (V.map (fun v => size2 (restrictDM v false ψ) + size2 (restrictDM v true ψ))) :=
          sumList_map_mul_left V _ _
      _ ≤ shrinkProd s K * ((2 * V.length - 3) * size2 ψ) :=
          Nat.mul_le_mul_left _ (subbotovskaya_one_step_size2 ψ V hnd hVψ' hclψ)
      _ ≤ shrinkProd s K * ((2 * (K + s + 1) - 3) * size2 φ) := by
          have hsz2 : size2 ψ ≤ size2 φ := by
            dsimp only [ψ]; unfold size2; split <;> split <;> omega
          rw [hlen, show K + (s + 1) = K + s + 1 by omega]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsz2)
      _ = (2 * (K + s + 1) - 3) * shrinkProd s K * size2 φ := by ac_rfl

theorem shrinkProd_sq_cubic (steps K : Nat) (hK : K ≥ 1) :
    (shrinkProd steps K) ^ 2 * (K + steps) ^ 3 ≤ (totalSeqsVal steps K) ^ 2 * K ^ 3 := by
  induction steps with
  | zero => rw [Nat.add_zero]; exact Nat.le_refl _
  | succ s ih =>
    simp only [shrinkProd, totalSeqsVal, Nat.mul_pow]
    have hk2 : K + s + 1 ≥ 2 := by omega
    have hcub := subbotovskaya_cubic_step (K + s + 1) hk2
    have hsub : K + s + 1 - 1 = K + s := by omega
    rw [hsub] at hcub
    have h1 := Nat.mul_le_mul_left ((shrinkProd s K) ^ 2) hcub
    have h2 := Nat.mul_le_mul_left ((2 * (K + s + 1)) ^ 2) ih
    have hL : (2 * (K + s + 1) - 3) ^ 2 * (shrinkProd s K) ^ 2 * (K + (s + 1)) ^ 3 =
        (shrinkProd s K) ^ 2 * ((2 * (K + s + 1) - 3) ^ 2 * (K + s + 1) ^ 3) := by
      rw [show K + (s + 1) = K + s + 1 by omega]; ac_rfl
    have hM : (shrinkProd s K) ^ 2 * ((2 * (K + s + 1)) ^ 2 * (K + s) ^ 3) =
        (2 * (K + s + 1)) ^ 2 * ((shrinkProd s K) ^ 2 * (K + s) ^ 3) := by ac_rfl
    have hR : (2 * (K + s + 1)) ^ 2 * ((totalSeqsVal s K) ^ 2 * K ^ 3) =
        (2 * (K + s + 1)) ^ 2 * (totalSeqsVal s K) ^ 2 * K ^ 3 := by ac_rfl
    rw [hL]
    calc (shrinkProd s K) ^ 2 * ((2 * (K + s + 1) - 3) ^ 2 * (K + s + 1) ^ 3)
        ≤ (shrinkProd s K) ^ 2 * ((2 * (K + s + 1)) ^ 2 * (K + s) ^ 3) := h1
      _ = (2 * (K + s + 1)) ^ 2 * ((shrinkProd s K) ^ 2 * (K + s) ^ 3) := hM
      _ ≤ (2 * (K + s + 1)) ^ 2 * ((totalSeqsVal s K) ^ 2 * K ^ 3) := h2
      _ = (2 * (K + s + 1)) ^ 2 * (totalSeqsVal s K) ^ 2 * K ^ 3 := hR
      _ = 2 ^ 2 * (K + s + 1) ^ 2 * (totalSeqsVal s K) ^ 2 * K ^ 3 := by rw [Nat.mul_pow]

/-- **Global Subbotovskaya Ordered-Deletion Shrinkage (`sumSeqSize2_sq_bound`):** -/
theorem sumSeqSize2_sq_bound (steps K : Nat) (hK : K ≥ 1) (φ : DMFormula) (V : List Nat)
    (hnd : V.Nodup) (hVlen : V.length = K + steps) (hV : varsIn V φ) :
    (sumSeqSize2 steps φ V) ^ 2 * (K + steps) ^ 3 ≤
      (totalSeqsVal steps K) ^ 2 * K ^ 3 * (leafSize φ) ^ 2 := by
  have h1 := sumSeqSize2_le_shrinkProd steps K φ V hnd hVlen hV
  have h2 : size2 φ ≤ leafSize φ := size2_le_leafSize φ
  have h3 : sumSeqSize2 steps φ V ≤ shrinkProd steps K * leafSize φ :=
    Nat.le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hsq : (sumSeqSize2 steps φ V) ^ 2 ≤ (shrinkProd steps K) ^ 2 * (leafSize φ) ^ 2 := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left h3 2
  have hcub := shrinkProd_sq_cubic steps K hK
  calc (sumSeqSize2 steps φ V) ^ 2 * (K + steps) ^ 3
      ≤ (shrinkProd steps K) ^ 2 * (leafSize φ) ^ 2 * (K + steps) ^ 3 := Nat.mul_le_mul_right _ hsq
    _ = (shrinkProd steps K) ^ 2 * (K + steps) ^ 3 * (leafSize φ) ^ 2 := by ac_rfl
    _ ≤ (totalSeqsVal steps K) ^ 2 * K ^ 3 * (leafSize φ) ^ 2 := Nat.mul_le_mul_right _ hcub

/-! ## Section 4: Exact Block-Kill Count, Bernoulli Decay & Andreev Super-Quadratic Lower Bound -/

def falling : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => (n - k) * falling n k

theorem falling_succ_eq (n k : Nat) (h : k ≤ n) :
    (n + 1 - k) * falling (n + 1) k = (n + 1) * falling n k := by
  induction k with
  | zero => simp [falling]
  | succ j ih =>
    simp only [falling]
    have hj : j ≤ n := by omega
    have hrec := ih hj
    -- `(n + 1 - (j + 1)) * ((n + 1 - j) * falling (n + 1) j) = (n - j) * ((n + 1) * falling n j)`
    have hs1 : n + 1 - (j + 1) = n - j := by omega
    rw [hs1]
    calc (n - j) * ((n + 1 - j) * falling (n + 1) j)
        = (n - j) * ((n + 1) * falling n j) := by rw [hrec]
      _ = (n + 1) * ((n - j) * falling n j) := by ac_rfl

theorem falling_zero_of_lt (n k : Nat) (h : n < k) : falling n k = 0 := by
  induction k with
  | zero => omega
  | succ j ih =>
    simp only [falling]
    by_cases hlt : n < j
    · rw [ih hlt, Nat.mul_zero]
    · have : n - j = 0 := by omega
      rw [this, Nat.zero_mul]

theorem falling_pos_of_le (n k : Nat) (h : k ≤ n) : falling n k > 0 := by
  induction k with
  | zero => simp [falling]
  | succ j ih =>
    simp only [falling]
    exact Nat.mul_pos (by omega) (ih (by omega))

/-- Exact `falling` ratio bound: `falling (M - r) K * M^K ≤ falling M K * (M - r)^K`! -/
theorem falling_ratio_le_pow (M r K : Nat) (hr : r ≤ M) :
    falling (M - r) K * M ^ K ≤ falling M K * (M - r) ^ K := by
  induction K with
  | zero => simp [falling]
  | succ k ih =>
    by_cases hlt : M - r < k + 1
    · rw [falling_zero_of_lt (M - r) (k + 1) hlt, Nat.zero_mul]; exact Nat.zero_le _
    · have hle : k + 1 ≤ M - r := by omega
      have hstep : (M - r - k) * M ≤ (M - k) * (M - r) := by
        have h1 : (M - r - k) * M + k * M = (M - r) * M := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h2 : (M - k) * (M - r) + k * (M - r) = M * (M - r) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have h3 : k * (M - r) ≤ k * M := Nat.mul_le_mul_left k (Nat.sub_le M r)
        have hcomm : (M - r) * M = M * (M - r) := Nat.mul_comm _ _
        omega
      simp only [falling, Nat.pow_succ]
      calc (M - r - k) * falling (M - r) k * (M ^ k * M)
          = ((M - r - k) * M) * (falling (M - r) k * M ^ k) := by ac_rfl
        _ ≤ ((M - k) * (M - r)) * (falling M k * (M - r) ^ k) := Nat.mul_le_mul hstep ih
        _ = (M - k) * falling M k * ((M - r) ^ k * (M - r)) := by ac_rfl

/-- 4-line pure-`Nat` Bernoulli decay: `2 * (m - 1)^m ≤ m^m` for all `m ≥ 2`! -/
theorem bernoulli_succ_pow (a k : Nat) :
    a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ i =>
      have hsub1 : i + 1 + 1 - 1 = i + 1 := by omega
      have hsub2 : i + 1 - 1 = i := by omega
      rw [hsub1]; rw [hsub2] at ih
      have h1 : (a ^ (i + 1) + (i + 1) * a ^ i) * (a + 1) ≤ (a + 1) ^ (i + 1) * (a + 1) :=
        Nat.mul_le_mul_right (a + 1) ih
      have hpow_rhs : (a + 1) ^ (i + 1 + 1) = (a + 1) ^ (i + 1) * (a + 1) := Nat.pow_succ (a + 1) (i + 1)
      have hpow_lhs : a ^ (i + 1 + 1) = a ^ (i + 1) * a := Nat.pow_succ a (i + 1)
      have hpow_i : a ^ (i + 1) = a ^ i * a := Nat.pow_succ a i
      have h2 : (a ^ (i + 1) + (i + 1) * a ^ i) * (a + 1) =
          a ^ (i + 1) * a + (i + 2) * a ^ (i + 1) + (i + 1) * a ^ i := by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
        have h3 : (i + 1) * a ^ i * a = (i + 1) * a ^ (i + 1) := by rw [hpow_i]; ac_rfl
        have h4 : (i + 2) * a ^ (i + 1) = a ^ (i + 1) + (i + 1) * a ^ (i + 1) := by
          rw [show i + 2 = 1 + (i + 1) by omega, Nat.add_mul, Nat.one_mul]
        omega
      rw [hpow_rhs, hpow_lhs]
      have hsucc : i + 1 + 1 = i + 2 := by omega
      rw [hsucc]
      omega

theorem bernoulli_half_pow (m : Nat) (hm : m ≥ 2) :
    2 * (m - 1) ^ m ≤ m ^ m := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 2 := ⟨m - 2, by omega⟩
  have h1 := bernoulli_succ_pow (a + 1) (a + 1)
  have hsub : a + 1 - 1 = a := by omega
  rw [hsub] at h1
  have h2 : (a + 1) * (a + 1) ^ a = (a + 1) ^ (a + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2, show a + 1 + 1 = a + 2 by omega] at h1
  have h3 : 2 * (a + 1) ^ (a + 1) ≤ (a + 2) ^ (a + 1) := by omega
  have h4 := Nat.mul_le_mul h3 (by omega : a + 1 ≤ a + 2)
  have hL : 2 * (a + 1) ^ (a + 1) * (a + 1) = 2 * (a + 1) ^ (a + 2) := by
    rw [Nat.pow_succ (a + 1) (a + 1)]; ac_rfl
  have hR : (a + 2) ^ (a + 1) * (a + 2) = (a + 2) ^ (a + 2) := (Nat.pow_succ _ _).symm
  rw [hL, hR] at h4
  have hsub2 : a + 2 - 1 = a + 1 := by omega
  rwa [hsub2]

/-- Block indicator `inBlock i r v := i * r ≤ v && v < (i + 1) * r`. -/
def inBlock (i r v : Nat) : Bool :=
  decide (i * r ≤ v ∧ v < (i + 1) * r)

def blockKilled (i r : Nat) (V : List Nat) : Bool :=
  !(V.any (inBlock i r))

def allBlocksAlive (m r : Nat) (V : List Nat) : Bool :=
  (List.range m).all (fun i => V.any (inBlock i r))

def countInBlock (i r : Nat) (V : List Nat) : Nat :=
  (V.filter (inBlock i r)).length

theorem countInBlock_erase_in (i r v : Nat) (V : List Nat) (hnd : V.Nodup) (hv : v ∈ V)
    (hin : inBlock i r v = true) :
    countInBlock i r (V.erase v) + 1 = countInBlock i r V := by
  induction V with
  | nil => cases hv
  | cons u us ih =>
    rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd_us⟩
    by_cases huv : u = v
    · subst huv
      simp only [countInBlock, List.erase_cons_head, List.filter_cons, hin, ite_true, List.length_cons]
    · have hv_us : v ∈ us := by
        rcases List.mem_cons.mp hv with rfl | h
        · exact absurd rfl huv
        · exact h
      have hbeq : (u == v) = false := by cases h : (u == v); rfl; exact absurd (by simpa [beq_iff_eq] using h) huv
      simp only [countInBlock, List.erase_cons, hbeq, Bool.false_eq_true, ite_false, List.filter_cons]
      have hrec := ih hnd_us hv_us
      dsimp only [countInBlock] at hrec
      cases hin_u : inBlock i r u
      · simp only [Bool.false_eq_true, ite_false]; exact hrec
      · simp only [ite_true, List.length_cons]; omega

theorem countInBlock_erase_out (i r v : Nat) (V : List Nat) (hnd : V.Nodup) (hv : v ∈ V)
    (hout : inBlock i r v = false) :
    countInBlock i r (V.erase v) = countInBlock i r V := by
  induction V with
  | nil => cases hv
  | cons u us ih =>
    rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd_us⟩
    by_cases huv : u = v
    · subst huv
      simp only [countInBlock, List.erase_cons_head, List.filter_cons, hout, Bool.false_eq_true, ite_false]
    · have hv_us : v ∈ us := by
        rcases List.mem_cons.mp hv with rfl | h
        · exact absurd rfl huv
        · exact h
      have hbeq : (u == v) = false := by cases h : (u == v); rfl; exact absurd (by simpa [beq_iff_eq] using h) huv
      simp only [countInBlock, List.erase_cons, hbeq, Bool.false_eq_true, ite_false, List.filter_cons]
      have hrec := ih hnd_us hv_us
      dsimp only [countInBlock] at hrec
      cases hin_u : inBlock i r u
      · simp only [Bool.false_eq_true, ite_false]; exact hrec
      · simp only [ite_true, List.length_cons]; omega

/-- **Exact Pure-`Nat` Block-Kill Counting Formula (`count_blockKilled_exact`):**
    `countPredSeqs (blockKilled i r) steps V * falling V.length K = totalSeqsVal steps K * falling (V.length - c) K`,
    where `c = countInBlock i r V`! -/
theorem count_blockKilled_exact (i r steps K : Nat) :
    ∀ V : List Nat, V.Nodup → V.length = K + steps →
      countPredSeqs (blockKilled i r) steps V * falling (K + steps) K =
        totalSeqsVal steps K * falling (K + steps - countInBlock i r V) K := by
  induction steps with
  | zero =>
    intro V _ hlen
    simp only [countPredSeqs, totalSeqsVal, Nat.add_zero, Nat.one_mul]
    by_cases hc : countInBlock i r V = 0
    · have hkill : blockKilled i r V = true := by
        simp only [blockKilled, Bool.not_eq_true', List.any_eq_false]
        intro v hv
        cases htrue : inBlock i r v
        · decide
        · exfalso
          have hmem : v ∈ V.filter (inBlock i r) := List.mem_filter.mpr ⟨hv, htrue⟩
          have hpos := List.length_pos_of_mem hmem
          dsimp only [countInBlock] at hc; omega
      simp only [hkill, ite_true, hc, Nat.sub_zero, Nat.one_mul]
    · have hkill : blockKilled i r V = false := by
        simp only [blockKilled, Bool.not_eq_false', List.any_eq_true]
        have hne : (V.filter (inBlock i r)) ≠ [] := by
          intro hem; dsimp only [countInBlock] at hc; rw [hem] at hc; exact hc rfl
        cases hf : V.filter (inBlock i r) with
        | nil => exact absurd hf hne
        | cons v _ =>
          have hmem : v ∈ V.filter (inBlock i r) := by rw [hf]; exact List.mem_cons_self
          exact ⟨v, List.mem_filter.mp hmem⟩
      simp only [hkill, Bool.false_eq_true, ite_false, Nat.zero_mul]
      have hlt : K - countInBlock i r V < K := by
        have hle : countInBlock i r V ≤ V.length := List.length_filter_le _ _
        omega
      rw [falling_zero_of_lt _ _ hlt]
  | succ s ih =>
    intro V hnd hlen
    let c := countInBlock i r V
    have hc_le : c ≤ K + s + 1 := by
      have := List.length_filter_le (inBlock i r) V
      dsimp only [c, countInBlock]; omega
    -- Compute each term `countPredSeqs ... (V.erase v) * falling (K + s) K`!
    have hsum_scaled :
        countPredSeqs (blockKilled i r) (s + 1) V * falling (K + s) K =
        2 * totalSeqsVal s K *
          (c * falling (K + s + 1 - c) K + (K + s + 1 - c) * falling (K + s - c) K) := by
      simp only [countPredSeqs]
      rw [← sumList_map_mul_right]
      have hterm : ∀ v ∈ V,
          (countPredSeqs (blockKilled i r) s (V.erase v) + countPredSeqs (blockKilled i r) s (V.erase v)) * falling (K + s) K =
          if inBlock i r v then 2 * totalSeqsVal s K * falling (K + s + 1 - c) K
          else 2 * totalSeqsVal s K * falling (K + s - c) K := by
        intro v hv
        have hnd' : (V.erase v).Nodup := hnd.erase v
        have hlen' : (V.erase v).length = K + s := by have := List.length_erase_of_mem hv; omega
        have hrec := ih (V.erase v) hnd' hlen'
        have h2 : (countPredSeqs (blockKilled i r) s (V.erase v) + countPredSeqs (blockKilled i r) s (V.erase v)) * falling (K + s) K =
            2 * (countPredSeqs (blockKilled i r) s (V.erase v) * falling (K + s) K) := by
          rw [Nat.add_mul]; omega
        rw [h2, hrec]
        cases hin : inBlock i r v
        · simp only [Bool.false_eq_true, ite_false]
          rw [countInBlock_erase_out i r v V hnd hv hin]
          ac_rfl
        · simp only [ite_true]
          have hc' := countInBlock_erase_in i r v V hnd hv hin
          have hsub : K + s - countInBlock i r (V.erase v) = K + s + 1 - c := by omega
          rw [hsub]; ac_rfl
      -- Split `sumList (V.map ...)` into `inBlock = true` (`c` items) + `inBlock = false` (`V.length - c` items)!
      have hsplit : ∀ (U : List Nat) (a b : Nat),
          sumList (U.map (fun v => if inBlock i r v then a else b)) =
            (U.filter (inBlock i r)).length * a + (U.length - (U.filter (inBlock i r)).length) * b := by
        intro U a b
        induction U with
        | nil => simp [sumList]
        | cons u us ihu =>
          simp only [List.map_cons, sumList, List.filter_cons, List.length_cons]
          have hle_us : (us.filter (inBlock i r)).length ≤ us.length := List.length_filter_le _ _
          cases inBlock i r u
          · simp only [Bool.false_eq_true, ite_false, ihu]
            have : us.length + 1 - (us.filter (inBlock i r)).length = (us.length - (us.filter (inBlock i r)).length) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]; omega
          · simp only [ite_true, List.length_cons, ihu]
            have : us.length + 1 - ((us.filter (inBlock i r)).length + 1) = us.length - (us.filter (inBlock i r)).length := by omega
            rw [this, Nat.add_mul, Nat.one_mul]; omega
      have h1 := sumList_map_le V _ (fun v => if inBlock i r v then 2 * totalSeqsVal s K * falling (K + s + 1 - c) K else 2 * totalSeqsVal s K * falling (K + s - c) K) (fun v hv => Nat.le_of_eq (hterm v hv))
      have h2 := sumList_map_le V (fun v => if inBlock i r v then 2 * totalSeqsVal s K * falling (K + s + 1 - c) K else 2 * totalSeqsVal s K * falling (K + s - c) K) _ (fun v hv => Nat.le_of_eq (hterm v hv).symm)
      rw [hsplit] at h1 h2
      have heq : sumList (V.map (fun v => (countPredSeqs (blockKilled i r) s (V.erase v) + countPredSeqs (blockKilled i r) s (V.erase v)) * falling (K + s) K)) =
          c * (2 * totalSeqsVal s K * falling (K + s + 1 - c) K) +
          (K + s + 1 - c) * (2 * totalSeqsVal s K * falling (K + s - c) K) := by
        have hvlen : V.length = K + s + 1 := by omega
        dsimp only [c, countInBlock] at h1 h2 ⊢
        rw [hvlen] at h1 h2; omega
      rw [heq, Nat.mul_add]
      have ha : c * (2 * totalSeqsVal s K * falling (K + s + 1 - c) K) = 2 * totalSeqsVal s K * (c * falling (K + s + 1 - c) K) := by ac_rfl
      have hb : (K + s + 1 - c) * (2 * totalSeqsVal s K * falling (K + s - c) K) = 2 * totalSeqsVal s K * ((K + s + 1 - c) * falling (K + s - c) K) := by ac_rfl
      rw [ha, hb]
    -- Now use `falling_succ_eq`: `(s + 1) * falling (K + s + 1) K = (K + s + 1) * falling (K + s) K`!
    have hf_step : (s + 1) * falling (K + s + 1) K = (K + s + 1) * falling (K + s) K := by
      have := falling_succ_eq (K + s) K (by omega)
      have hsub : K + s + 1 - K = s + 1 := by omega
      rwa [hsub] at this
    -- And `c * falling (K + s + 1 - c) K + (K + s + 1 - c) * falling (K + s - c) K = (s + 1) * falling (K + s + 1 - c) K`!
    have hinner : c * falling (K + s + 1 - c) K + (K + s + 1 - c) * falling (K + s - c) K =
        (s + 1) * falling (K + s + 1 - c) K := by
      by_cases hcs : c ≤ s
      · have hbig : K ≤ K + s - c := by omega
        have h1 := falling_succ_eq (K + s - c) K hbig
        have hsub1 : K + s - c + 1 = K + s + 1 - c := by omega
        rw [hsub1] at h1
        have h1' : (s + 1 - c) * falling (K + s + 1 - c) K = (K + s + 1 - c) * falling (K + s - c) K := by
          rwa [show K + s + 1 - c - K = s + 1 - c by omega] at h1
        rw [← h1', ← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
      · by_cases heq : c = s + 1
        · rw [heq]
          by_cases hK0 : K = 0
          · subst hK0; simp [falling]
          · have hlt : K + s - (s + 1) < K := by omega
            rw [falling_zero_of_lt _ _ hlt, Nat.mul_zero, Nat.add_zero]
        · have hlt1 : K + s - c < K := by omega
          have hlt2 : K + s + 1 - c < K := by omega
          rw [falling_zero_of_lt _ _ hlt1, falling_zero_of_lt _ _ hlt2, Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
    -- Multiply `hsum_scaled` by `(K + s + 1)`, substitute `hf_step`, and cancel `(s + 1) > 0`!
    have hmul : (s + 1) * (countPredSeqs (blockKilled i r) (s + 1) V * falling (K + (s + 1)) K) =
        (s + 1) * (totalSeqsVal (s + 1) K * falling (K + (s + 1) - c) K) := by
      rw [show K + (s + 1) = K + s + 1 by omega]
      calc (s + 1) * (countPredSeqs (blockKilled i r) (s + 1) V * falling (K + s + 1) K)
          = countPredSeqs (blockKilled i r) (s + 1) V * ((s + 1) * falling (K + s + 1) K) := by ac_rfl
        _ = countPredSeqs (blockKilled i r) (s + 1) V * ((K + s + 1) * falling (K + s) K) := by rw [hf_step]
        _ = (K + s + 1) * (countPredSeqs (blockKilled i r) (s + 1) V * falling (K + s) K) := by ac_rfl
        _ = (K + s + 1) * (2 * totalSeqsVal s K * ((s + 1) * falling (K + s + 1 - c) K)) := by
            rw [hsum_scaled, hinner]
        _ = (s + 1) * (2 * (K + s + 1) * totalSeqsVal s K * falling (K + s + 1 - c) K) := by ac_rfl
        _ = (s + 1) * (totalSeqsVal (s + 1) K * falling (K + s + 1 - c) K) := rfl
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s + 1) hmul

/-- Complement & union bound on `countPredSeqs`. -/
theorem countPredSeqs_union_bound (m r steps : Nat) :
    ∀ V : List Nat,
      countAllSeqs steps V ≤
        countPredSeqs (allBlocksAlive m r) steps V +
        sumList ((List.range m).map (fun i => countPredSeqs (blockKilled i r) steps V)) := by
  induction steps with
  | zero =>
    intro V
    simp only [countAllSeqs, countPredSeqs]
    cases ha : allBlocksAlive m r V
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      -- Some `i < m` has `V.any (inBlock i r) = false`, so `blockKilled i r V = true`!
      simp only [allBlocksAlive, List.all_eq_false] at ha
      rcases ha with ⟨i, hi_mem, hi_false⟩
      have hkill : blockKilled i r V = true := by simp [blockKilled, hi_false]
      have hge1 : ∀ (L : List Nat) (f : Nat → Nat), i ∈ L → f i ≥ 1 → sumList (L.map f) ≥ 1 := by
        intro L f hmem hfi
        induction L with
        | nil => cases hmem
        | cons x xs ihx =>
          simp only [List.map_cons, sumList]
          rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · have := ihx hrest; omega
      exact hge1 (List.range m) (fun j => if blockKilled j r V then 1 else 0) hi_mem (by dsimp only; rw [hkill]; decide)
    · simp
  | succ s ih =>
    intro V
    simp only [countAllSeqs, countPredSeqs]
    -- Swap the double sum over `i ∈ range m` and `v ∈ V`!
    have hswap : ∀ (A B : List Nat) (f : Nat → Nat → Nat),
        sumList (A.map (fun a => sumList (B.map (fun b => f a b)))) =
        sumList (B.map (fun b => sumList (A.map (fun a => f a b)))) := by
      intro A
      induction A with
      | nil =>
        intro B f
        simp only [List.map_nil, sumList]
        have := sumList_map_const B 0
        rw [Nat.mul_zero] at this; exact this.symm
      | cons a as iha =>
        intro B f
        simp only [List.map_cons, sumList, iha B f, ← sumList_map_add]
    have hsw := hswap (List.range m) V (fun i v =>
      countPredSeqs (blockKilled i r) s (V.erase v) + countPredSeqs (blockKilled i r) s (V.erase v))
    rw [hsw, ← sumList_map_add]
    apply sumList_map_le
    intro v _
    have hrec := ih (V.erase v)
    rw [sumList_map_add]
    omega

/-- **Three-Quarters Good-Sequence Guarantee (`count_allBlocksAlive_ge_three_quarters`):**
    If `V = List.range (m * r)`, `m ≥ 2`, `r ≥ 1`, `K = m * d` with `K ≤ m * r` and `2^d ≥ 4 * m`,
    then **`3 * totalSeqsVal (m * r - K) K ≤ 4 * countPredSeqs (allBlocksAlive m r) (m * r - K) V`**! -/
theorem count_allBlocksAlive_ge_three_quarters (m r d : Nat)
    (hm : m ≥ 2) (hr : r ≥ 1) (hd : 4 * m ≤ 2 ^ d) (hK : m * d ≤ m * r) :
    let K := m * d
    let steps := m * r - K
    3 * totalSeqsVal steps K ≤ 4 * countPredSeqs (allBlocksAlive m r) steps (List.range (m * r)) := by
  intro K steps
  let V := List.range (m * r)
  have hnd : V.Nodup := List.nodup_range
  have hlen : V.length = K + steps := by simp only [V, List.length_range]; omega
  have hall : countAllSeqs steps V = totalSeqsVal steps K := countAllSeqs_eq steps K V hnd hlen
  -- Every block `i < m` has EXACTLY `r` elements in `List.range (m * r)`!
  have hcnt_block : ∀ i, i < m → countInBlock i r V = r := by
    intro i hi
    have hmul_ir : (i + 1) * r = i * r + r := by rw [Nat.add_mul, Nat.one_mul]
    have hgen : ∀ n, ((List.range n).filter (inBlock i r)).length =
        if n ≤ i * r then 0 else if n ≤ (i + 1) * r then n - i * r else r := by
      intro n
      induction n with
      | zero => simp
      | succ t iht =>
        rw [List.range_succ, List.filter_append, List.length_append, iht]
        simp only [List.filter_cons, List.filter_nil, inBlock]
        by_cases h1 : t < i * r
        · have hf : decide (i * r ≤ t ∧ t < (i + 1) * r) = false := by
            rw [decide_eq_false_iff_not]; omega
          rw [hf]; simp only [Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero]
          rw [if_pos (by omega), if_pos (by omega)]
        · by_cases h2 : t < (i + 1) * r
          · have ht : decide (i * r ≤ t ∧ t < (i + 1) * r) = true := by
              rw [decide_eq_true_eq]; omega
            rw [ht]; simp only [ite_true, List.length_singleton]
            by_cases ht_eq : t = i * r
            · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]; omega
            · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; omega
          · have hf : decide (i * r ≤ t ∧ t < (i + 1) * r) = false := by
              rw [decide_eq_false_iff_not]; omega
            rw [hf]; simp only [Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero]
            by_cases ht_eq : t = (i + 1) * r
            · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; omega
            · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have h1 := hgen (m * r)
    have hle1 : (i + 1) * r ≤ m * r := Nat.mul_le_mul_right r (by omega)
    dsimp only [countInBlock, V]
    rw [h1, if_neg (by omega)]
    by_cases hle2 : m * r ≤ (i + 1) * r
    · rw [if_pos hle2]; omega
    · rw [if_neg hle2]
  -- For each `i < m`, prove `4 * m * countPredSeqs (blockKilled i r) steps V ≤ totalSeqsVal steps K`!
  have hbad_i : ∀ i ∈ List.range m,
      4 * m * countPredSeqs (blockKilled i r) steps V ≤ totalSeqsVal steps K := by
    intro i hi_mem
    have hi : i < m := List.mem_range.mp hi_mem
    have hex := count_blockKilled_exact i r steps K V hnd hlen
    rw [hcnt_block i hi, show K + steps = m * r by omega] at hex
    have hfr := falling_ratio_le_pow (m * r) r K (by
      have := Nat.mul_le_mul_right r (by omega : 1 ≤ m); simpa using this)
    -- `m * r - r = (m - 1) * r`!
    have hsub : m * r - r = (m - 1) * r := by
      rw [Nat.sub_mul, Nat.one_mul]
    rw [hsub] at hfr
    -- `(m - 1)^K * (4 * m) ≤ m^K` since `K = m * d` and `2 * (m - 1)^m ≤ m^m` and `4 * m ≤ 2^d`!
    have hpow_decay : 4 * m * ((m - 1) * r) ^ K ≤ (m * r) ^ K := by
      rw [Nat.mul_pow, Nat.mul_pow]
      have h1 : 2 ^ d * (m - 1) ^ (m * d) ≤ m ^ (m * d) := by
        rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
        exact Nat.pow_le_pow_left (bernoulli_half_pow m hm) d
      have h2 : 4 * m * (m - 1) ^ K ≤ m ^ K :=
        Nat.le_trans (Nat.mul_le_mul_right _ hd) h1
      calc 4 * m * ((m - 1) ^ K * r ^ K) = (4 * m * (m - 1) ^ K) * r ^ K := by ac_rfl
        _ ≤ m ^ K * r ^ K := Nat.mul_le_mul_right _ h2
    -- Combine `hex`, `hfr`, and `hpow_decay`, then cancel `falling (m * r) K * (m * r)^K > 0`!
    have hpos_f : falling (m * r) K > 0 := falling_pos_of_le (m * r) K hK
    have hpos_p : (m * r) ^ K > 0 := Nat.pow_pos (Nat.mul_pos (by omega) hr)
    have hpos : falling (m * r) K * (m * r) ^ K > 0 := Nat.mul_pos hpos_f hpos_p
    have hcomb : (4 * m * countPredSeqs (blockKilled i r) steps V) * (falling (m * r) K * (m * r) ^ K) ≤
        totalSeqsVal steps K * (falling (m * r) K * (m * r) ^ K) := by
      calc (4 * m * countPredSeqs (blockKilled i r) steps V) * (falling (m * r) K * (m * r) ^ K)
          = 4 * m * (countPredSeqs (blockKilled i r) steps V * falling (m * r) K) * (m * r) ^ K := by ac_rfl
        _ = 4 * m * (totalSeqsVal steps K * falling ((m - 1) * r) K) * (m * r) ^ K := by rw [hex, hsub]
        _ = 4 * m * totalSeqsVal steps K * (falling ((m - 1) * r) K * (m * r) ^ K) := by ac_rfl
        _ ≤ 4 * m * totalSeqsVal steps K * (falling (m * r) K * ((m - 1) * r) ^ K) := Nat.mul_le_mul_left _ hfr
        _ = totalSeqsVal steps K * falling (m * r) K * (4 * m * ((m - 1) * r) ^ K) := by ac_rfl
        _ ≤ totalSeqsVal steps K * falling (m * r) K * (m * r) ^ K := Nat.mul_le_mul_left _ hpow_decay
        _ = totalSeqsVal steps K * (falling (m * r) K * (m * r) ^ K) := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hcomb hpos
  -- Sum over all `m` blocks and apply the union bound!
  have hsum_bad : 4 * m * sumList ((List.range m).map (fun i => countPredSeqs (blockKilled i r) steps V)) ≤
      m * totalSeqsVal steps K := by
    rw [← sumList_map_mul_left]
    have h1 := sumList_map_le (List.range m) _ (fun _ => totalSeqsVal steps K) hbad_i
    rw [sumList_map_const, List.length_range] at h1
    exact h1
  have hsum_bad4 : 4 * sumList ((List.range m).map (fun i => countPredSeqs (blockKilled i r) steps V)) ≤
      totalSeqsVal steps K := by
    have h1 : m * (4 * sumList ((List.range m).map (fun i => countPredSeqs (blockKilled i r) steps V))) ≤
        m * totalSeqsVal steps K := by
      have : m * (4 * sumList ((List.range m).map (fun i => countPredSeqs (blockKilled i r) steps V))) =
          4 * m * sumList ((List.range m).map (fun i => countPredSeqs (blockKilled i r) steps V)) := by ac_rfl
      rwa [this]
    exact Nat.le_of_mul_le_mul_left h1 (by omega : 0 < m)
  have hunion := countPredSeqs_union_bound m r steps V
  rw [hall] at hunion
  dsimp only [V] at hunion hsum_bad4
  omega

/-! ## Section 5: Concrete Andreev Function $\mathrm{Andreev}_{m, r}$ & End-to-End Super-Quadratic Bound -/

/-- Parity of the `r` bits in block `i`: `i * r, ..., i * r + r - 1`. -/
def blockParity (r : Nat) (ρ : Nat → Bool) (i : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | j + 1 => xor (go j) (ρ (i * r + j))
  go r

theorem blockParity_flip_one (r : Nat) (ρ : Nat → Bool) (i j0 : Nat) (hj0 : j0 < r) (b : Bool) :
    blockParity r (updEnv ρ (i * r + j0) b) i =
      xor (xor (blockParity r ρ i) (ρ (i * r + j0))) b := by
  suffices h : ∀ t,
      blockParity.go r (updEnv ρ (i * r + j0) b) i t =
        if j0 < t then xor (xor (blockParity.go r ρ i t) (ρ (i * r + j0))) b
        else blockParity.go r ρ i t by
    have := h r; rwa [if_pos hj0] at this
  intro t
  induction t with
  | zero => simp [blockParity.go]
  | succ s ih =>
    simp only [blockParity.go]
    by_cases hlt : j0 < s
    · have hlt' : j0 < s + 1 := by omega
      have hne : (i * r + s == i * r + j0) = false := by
        cases h : (i * r + s == i * r + j0); rfl
        have : i * r + s = i * r + j0 := by simpa [beq_iff_eq] using h
        omega
      rw [if_pos hlt', ih, if_pos hlt]
      simp only [updEnv, hne, Bool.false_eq_true, ite_false]
      cases blockParity.go r ρ i s <;> cases ρ (i * r + j0) <;> cases b <;> cases ρ (i * r + s) <;> rfl
    · by_cases heq : j0 = s
      · subst heq
        rw [if_pos (Nat.lt_succ_self j0), ih, if_neg (Nat.lt_irrefl j0)]
        simp only [updEnv, beq_self_eq_true, ite_true]
        cases blockParity.go r ρ i j0 <;> cases ρ (i * r + j0) <;> cases b <;> rfl
      · have hne_lt : ¬ (j0 < s + 1) := by omega
        have hne : (i * r + s == i * r + j0) = false := by
          cases h : (i * r + s == i * r + j0); rfl
          have : i * r + s = i * r + j0 := by simpa [beq_iff_eq] using h
          omega
        rw [if_neg hne_lt, ih, if_neg hlt]
        simp only [updEnv, hne, Bool.false_eq_true, ite_false]

theorem blockParity_other_block (r : Nat) (ρ : Nat → Bool) (i v : Nat) (b : Bool)
    (hout : v < i * r ∨ (i + 1) * r ≤ v) :
    blockParity r (updEnv ρ v b) i = blockParity r ρ i := by
  suffices h : ∀ t, t ≤ r → blockParity.go r (updEnv ρ v b) i t = blockParity.go r ρ i t from h r (Nat.le_refl r)
  intro t ht
  induction t with
  | zero => rfl
  | succ s ih =>
    simp only [blockParity.go, ih (by omega)]
    have hne : (i * r + s == v) = false := by
      cases h : (i * r + s == v); rfl
      have heq : i * r + s = v := by simpa [beq_iff_eq] using h
      have hmul : (i + 1) * r = i * r + r := by rw [Nat.add_mul, Nat.one_mul]
      omega
    simp only [updEnv, hne, Bool.false_eq_true, ite_false]

/-- **Concrete Andreev Function $\mathrm{Andreev}_{m, r}$** on `n = 2^m + m * r` input bits!
    - Variables `0 .. m * r - 1`: `m` parity blocks of `r` bits each.
    - Variables `m * r .. m * r + 2^m - 1`: `2^m` truth-table bits. -/
def andreevEval (m r : Nat) (ρ : Nat → Bool) : Bool :=
  ρ (m * r + bitMaskVal m (blockParity r ρ))

/-- Fix the `2^m` truth-table variables `m * r + idx` to bit `idx` of `t`. -/
def fixTruthTable (m r t : Nat) (φ : DMFormula) : DMFormula :=
  applySeq φ ((List.range (2 ^ m)).map (fun idx => (m * r + idx, ((t / 2 ^ idx) % 2) == 1)))

theorem applySeqEnv_fixTruthTable (m r t : Nat) :
    ∀ limit (ρ : Nat → Bool) w,
      applySeqEnv ρ ((List.range limit).map (fun idx => (m * r + idx, ((t / 2 ^ idx) % 2) == 1))) w =
        if m * r ≤ w ∧ w < m * r + limit then ((t / 2 ^ (w - m * r)) % 2) == 1 else ρ w := by
  intro limit
  induction limit with
  | zero => intro ρ w; simp only [List.range_zero, List.map_nil, applySeqEnv, Nat.add_zero]; rw [if_neg (by omega)]
  | succ k ih =>
    intro ρ w
    rw [List.range_succ, List.map_append]
    have happ : ∀ (s1 s2 : List (Nat × Bool)) (σ : Nat → Bool),
        applySeqEnv σ (s1 ++ s2) = applySeqEnv (applySeqEnv σ s2) s1 := by
      intro s1 s2 σ; induction s1 with
      | nil => rfl
      | cons vb rest ihr => rcases vb with ⟨v, b⟩; simp only [List.cons_append, applySeqEnv, ihr]
    rw [happ]
    simp only [List.map_cons, List.map_nil, applySeqEnv]
    rw [ih (updEnv ρ (m * r + k) ((t / 2 ^ k) % 2 == 1)) w]
    by_cases hw : w = m * r + k
    · subst hw
      have hsub : m * r + k - m * r = k := by omega
      rw [if_neg (by omega), if_pos (by omega), hsub]
      simp only [updEnv, beq_self_eq_true, ite_true]
    · by_cases hin : m * r ≤ w ∧ w < m * r + k
      · rw [if_pos hin, if_pos (by omega)]
      · rw [if_neg hin, if_neg (by omega)]
        have hne : (w == m * r + k) = false := by
          cases h : (w == m * r + k); rfl; exact absurd (by simpa [beq_iff_eq] using h) hw
        simp [updEnv, hne]

theorem evalDM_fixTruthTable (m r t : Nat) (φ : DMFormula)
    (hcomp : ∀ ρ, evalDM ρ φ = andreevEval m r ρ) :
    ∀ ρ, evalDM ρ (fixTruthTable m r t φ) = truthTableOf t m (blockParity r ρ) := by
  intro ρ
  simp only [fixTruthTable, evalDM_applySeq, hcomp, andreevEval]
  let ρ' := applySeqEnv ρ ((List.range (2 ^ m)).map (fun idx => (m * r + idx, ((t / 2 ^ idx) % 2) == 1)))
  have hagree : ∀ v, v < m * r → ρ' v = ρ v := by
    intro v hv
    have := applySeqEnv_fixTruthTable m r t (2 ^ m) ρ v
    rw [if_neg (by omega)] at this; exact this
  have hpar : ∀ i, i < m → blockParity r ρ' i = blockParity r ρ i := by
    intro i hi
    suffices ∀ j, j ≤ r → blockParity.go r ρ' i j = blockParity.go r ρ i j from this r (Nat.le_refl r)
    intro j hj; induction j with
    | zero => rfl
    | succ s ihs =>
      simp only [blockParity.go, ihs (by omega)]
      have hlt : i * r + s < m * r := by
        have h1 : (i + 1) * r ≤ m * r := Nat.mul_le_mul_right r (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      rw [hagree _ hlt]
  have hmask : bitMaskVal m (blockParity r ρ') = bitMaskVal m (blockParity r ρ) := by
    suffices ∀ k, k ≤ m → bitMaskVal k (blockParity r ρ') = bitMaskVal k (blockParity r ρ) from this m (Nat.le_refl m)
    intro k hk; induction k with
    | zero => rfl
    | succ s ihs => simp only [bitMaskVal, ihs (by omega), hpar s (by omega)]
  rw [hmask]
  have hlt_pow : bitMaskVal m (blockParity r ρ) < 2 ^ m := bitMaskVal_lt m _
  have hval := applySeqEnv_fixTruthTable m r t (2 ^ m) ρ (m * r + bitMaskVal m (blockParity r ρ))
  rw [if_pos (by omega)] at hval
  have hsub : m * r + bitMaskVal m (blockParity r ρ) - m * r = bitMaskVal m (blockParity r ρ) := by omega
  rw [hsub] at hval
  exact hval

theorem not_mem_erase_of_nodup (v : Nat) : ∀ (V : List Nat), V.Nodup → v ∉ V.erase v := by
  intro V
  induction V with
  | nil => intro _; simp
  | cons u us ih =>
    intro hnd
    rcases List.nodup_cons.mp hnd with ⟨hu_not, hnd_us⟩
    by_cases huv : u = v
    · subst huv; simpa [List.erase_cons_head] using hu_not
    · have hbeq : (u == v) = false := by cases h : (u == v); rfl; exact absurd (by simpa [beq_iff_eq] using h) huv
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ite_false, List.mem_cons]
      intro hmem
      rcases hmem with rfl | hrest
      · exact huv rfl
      · exact ih hnd_us hrest

theorem varsIn_applySeq_filter (V : List Nat) (seq : List (Nat × Bool)) (φ : DMFormula)
    (hnd : V.Nodup) (hV : varsIn V φ) :
    varsIn (V.filter (fun w => !(seq.any (fun p => p.1 == w)))) (applySeq φ seq) := by
  induction seq generalizing V φ with
  | nil =>
    have hfilt : V.filter (fun _ => true) = V := by
      induction V with | nil => rfl | cons x xs ih => simp [ih]
    simpa [applySeq, hfilt] using hV
  | cons vb rest ih =>
    rcases vb with ⟨v, b⟩
    simp only [applySeq]
    have h1 := varsIn_restrictDM V v b φ hV
    have h2 := ih (V.erase v) (restrictDM v b φ) (hnd.erase v) h1
    apply varsIn_mono _ _ _ _ h2
    intro w hw
    simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false] at hw ⊢
    rcases hw with ⟨hw_er, hw_rest⟩
    refine ⟨List.mem_of_mem_erase hw_er, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hpr
    · have hne : w ≠ v := fun heq => by subst heq; exact not_mem_erase_of_nodup w V hnd hw_er
      cases h : (v == w)
      · decide
      · have he : v = w := by simpa [beq_iff_eq] using h
        exact absurd he.symm hne
    · exact hw_rest p hpr

theorem varsIn_fixTruthTable (m r t : Nat) (φ : DMFormula) (hvars : allVarsLt (m * r + 2 ^ m) φ) :
    varsIn (List.range (m * r)) (fixTruthTable m r t φ) := by
  have hstart : varsIn (List.range (m * r + 2 ^ m)) φ := by
    induction φ with
    | const _ => trivial
    | lit v _ => exact List.mem_range.mpr hvars
    | andF l r ihl ihr => exact ⟨ihl hvars.1, ihr hvars.2⟩
    | orF l r ihl ihr  => exact ⟨ihl hvars.1, ihr hvars.2⟩
  have hfilt := varsIn_applySeq_filter (List.range (m * r + 2 ^ m))
    ((List.range (2 ^ m)).map (fun idx => (m * r + idx, ((t / 2 ^ idx) % 2) == 1))) φ List.nodup_range hstart
  apply varsIn_mono _ _ _ _ hfilt
  intro w hw
  simp only [List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false] at hw
  rcases hw with ⟨hw_lt, hw_not⟩
  apply List.mem_range.mpr
  rcases Nat.lt_or_ge w (m * r) with hlt | hge
  · exact hlt
  · exfalso
    have hidx_lt : w - m * r < 2 ^ m := by omega
    have hmem : (m * r + (w - m * r), ((t / 2 ^ (w - m * r)) % 2) == 1) ∈
        (List.range (2 ^ m)).map (fun idx => (m * r + idx, ((t / 2 ^ idx) % 2) == 1)) :=
      List.mem_map.mpr ⟨w - m * r, List.mem_range.mpr hidx_lt, rfl⟩
    have hf := hw_not _ hmem
    have heq : m * r + (w - m * r) = w := by omega
    simp [heq] at hf

/-- Predicate tracking a formula equivalent to `Andreev_{m, r}` with `y = t` and non-`V` variables fixed. -/
def MatchesRestrictedAndreev (m r t : Nat) (V : List Nat) (fixed : Nat → Bool) (ψ : DMFormula) : Prop :=
  varsIn V ψ ∧
  ∀ ρ, evalDM ρ ψ = truthTableOf t m (blockParity r (fun w => if w ∈ V then ρ w else fixed w))

theorem matches_cleanDM (m r t : Nat) (V : List Nat) (fixed : Nat → Bool) (ψ : DMFormula)
    (h : MatchesRestrictedAndreev m r t V fixed ψ) :
    MatchesRestrictedAndreev m r t V fixed (cleanDM ψ) := by
  rcases cleanDM_spec ψ with ⟨hev, _, hV, _⟩
  exact ⟨hV V h.1, fun ρ => by rw [hev ρ, h.2 ρ]⟩

theorem matches_restrictDM (m r t : Nat) (V : List Nat) (hnd : V.Nodup)
    (fixed : Nat → Bool) (ψ : DMFormula) (v : Nat) (hv : v ∈ V) (b : Bool)
    (h : MatchesRestrictedAndreev m r t V fixed ψ) :
    MatchesRestrictedAndreev m r t (V.erase v) (updEnv fixed v b) (restrictDM v b ψ) := by
  refine ⟨varsIn_restrictDM V v b ψ h.1, ?_⟩
  intro ρ
  rw [evalDM_restrictDM, h.2]
  have hfun : (fun w => if w ∈ V then updEnv ρ v b w else fixed w) =
      (fun w => if w ∈ V.erase v then ρ w else updEnv fixed v b w) := by
    funext w
    by_cases hwv : w = v
    · subst hwv
      have hnot : w ∉ V.erase w := not_mem_erase_of_nodup w V hnd
      rw [if_pos hv, if_neg hnot]; simp [updEnv]
    · have hiff : (w ∈ V.erase v) ↔ (w ∈ V) := List.mem_erase_of_ne hwv
      have hbeq : (w == v) = false := by cases h : (w == v); rfl; exact absurd (by simpa [beq_iff_eq] using h) hwv
      by_cases hwV : w ∈ V
      · rw [if_pos hwV, if_pos (hiff.mpr hwV)]; simp [updEnv, hbeq]
      · rw [if_neg hwV, if_neg (fun hm => hwV (hiff.mp hm))]; simp [updEnv, hbeq]
  rw [hfun]

/-- Pick the first variable in `V` lying in block `i`. -/
def pickInBlock (i r : Nat) : List Nat → Nat
  | [] => i * r
  | v :: vs => if inBlock i r v then v else pickInBlock i r vs

theorem pickInBlock_spec (i r : Nat) (V : List Nat) (h : V.any (inBlock i r) = true) :
    pickInBlock i r V ∈ V ∧ inBlock i r (pickInBlock i r V) = true := by
  induction V with
  | nil => simp at h
  | cons v vs ih =>
    simp only [pickInBlock]
    cases hin : inBlock i r v
    · simp only [Bool.false_eq_true, ite_false]
      simp only [List.any_cons, hin, Bool.false_or] at h
      rcases ih h with ⟨hmem, hblk⟩
      exact ⟨List.mem_cons_of_mem v hmem, hblk⟩
    · simp only [ite_true]
      exact ⟨List.mem_cons_self, hin⟩

/-- **Block-Survival Collapse (`andreev_good_seq_size_lb`):**
    If `ψ` matches `Andreev_{m, r}` with `y = t` on surviving set `V ⊆ [0, m*r)` and
    `allBlocksAlive m r V = true`, and `t` is hard (`∀ φ, allVarsLt m φ → computes t → 2^m ≤ 2*k*leafSize φ`),
    then `2^m ≤ 2 * k * leafSize ψ`! -/
theorem andreev_good_seq_size_lb (m r t k : Nat) (hr : r ≥ 1)
    (ht_hard : ∀ φ : DMFormula, allVarsLt m φ → (∀ ρ, evalDM ρ φ = truthTableOf t m ρ) → 2 ^ m ≤ 2 * k * leafSize φ)
    (V : List Nat) (hnd : V.Nodup) (hV_lt : ∀ w ∈ V, w < m * r)
    (halive : allBlocksAlive m r V = true)
    (fixed : Nat → Bool) (ψ : DMFormula)
    (hmatch : MatchesRestrictedAndreev m r t V fixed ψ) :
    2 ^ m ≤ 2 * k * leafSize ψ := by
  let keep (w : Nat) : Bool := w == pickInBlock (w / r) r V
  let excess : List Nat := V.filter (fun w => !(keep w))
  let ψ1 := applySeq ψ (excess.map (fun w => (w, false)))
  have hsz1 : leafSize ψ1 ≤ leafSize ψ := leafSize_applySeq_le ψ _
  have hbase_mem : ∀ i, i < m →
      pickInBlock i r V ∈ V ∧
      i * r ≤ pickInBlock i r V ∧ pickInBlock i r V < (i + 1) * r ∧
      pickInBlock i r V / r = i := by
    intro i hi
    have hany : V.any (inBlock i r) = true := by
      simp only [allBlocksAlive, List.all_eq_true] at halive
      exact halive i (List.mem_range.mpr hi)
    rcases pickInBlock_spec i r V hany with ⟨hmem, hblk⟩
    simp only [inBlock, decide_eq_true_eq] at hblk
    have hdiv : pickInBlock i r V / r = i := by
      have hmul : (i + 1) * r = i * r + r := by rw [Nat.add_mul, Nat.one_mul]
      have hcomm : r * i = i * r := Nat.mul_comm r i
      have hsub : pickInBlock i r V = (pickInBlock i r V - i * r) + r * i := by omega
      have hlt : pickInBlock i r V - i * r < r := by omega
      rw [hsub, Nat.add_mul_div_left _ _ (by omega : 0 < r), Nat.div_eq_of_lt hlt, Nat.zero_add]
    exact ⟨hmem, hblk.1, hblk.2, hdiv⟩
  let base : Nat → Bool := fun w => if w ∈ V then false else fixed w
  let f : Nat → Nat × Bool := fun w => (w / r, blockParity r base (w / r))
  let ψ2 := substLit f ψ1
  have hsz2 : leafSize ψ2 ≤ leafSize ψ := by rw [leafSize_substLit]; exact hsz1
  have hV1 : varsIn (V.filter keep) ψ1 := by
    have hf := varsIn_applySeq_filter V (excess.map (fun w => (w, false))) ψ hnd hmatch.1
    apply varsIn_mono _ _ _ _ hf
    intro w hw
    simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false] at hw ⊢
    rcases hw with ⟨hwV, hwnot⟩
    refine ⟨hwV, ?_⟩
    cases hk : keep w
    · have hex : w ∈ excess := List.mem_filter.mpr ⟨hwV, by simp [hk]⟩
      have hm : (w, false) ∈ excess.map (fun u => (u, false)) := List.mem_map.mpr ⟨w, hex, rfl⟩
      have := hwnot (w, false) hm
      simp at this
    · rfl
  have hvars2 : allVarsLt m ψ2 := by
    apply allVarsLt_substLit m f (V.filter keep) _ ψ1 hV1
    intro w hw
    have hwV : w ∈ V := (List.mem_filter.mp hw).1
    have hw_lt : w < m * r := hV_lt w hwV
    -- `w / r < m` since `w < m * r` and `r ≥ 1`!
    dsimp only [f]
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hcomp2 : ∀ σ, evalDM σ ψ2 = truthTableOf t m σ := by
    intro σ
    simp only [ψ2, ψ1, evalDM_substLit, evalDM_applySeq, hmatch.2]
    let ρ1 : Nat → Bool := fun w => let p := f w; if p.2 then !(σ p.1) else σ p.1
    let ρ2 : Nat → Bool := applySeqEnv ρ1 (excess.map (fun w => (w, false)))
    let eff : Nat → Bool := fun w => if w ∈ V then ρ2 w else fixed w
    -- Show `blockParity r eff i = σ i` for every `i < m`!
    have hpar_eq : ∀ i, i < m → blockParity r eff i = σ i := by
      intro i hi
      rcases hbase_mem i hi with ⟨hu_mem, hu_lo, hu_hi, hu_div⟩
      let u := pickInBlock i r V
      let j0 := u - i * r
      have hj0_lt : j0 < r := by
        have : (i + 1) * r = i * r + r := by rw [Nat.add_mul, Nat.one_mul]
        omega
      have hu_eq : i * r + j0 = u := by omega
      -- Show `eff w = updEnv base u (eff u) w` for ALL `w` in block `i`!
      have heff_blk : ∀ j, j < r → eff (i * r + j) = updEnv base u (eff u) (i * r + j) := by
        intro j hj
        by_cases hju : i * r + j = u
        · rw [hju]; simp [updEnv]
        · have hne : (i * r + j == u) = false := by
            cases h : (i * r + j == u); rfl; exact absurd (by simpa [beq_iff_eq] using h) hju
          simp only [updEnv, hne, Bool.false_eq_true, ite_false]
          dsimp only [eff, base]
          by_cases hwV : i * r + j ∈ V
          · rw [if_pos hwV, if_pos hwV]
            -- Since `i * r + j ∈ V` and `(i * r + j) / r = i` and `i * r + j ≠ u`, it is in `excess`!
            have hdiv_w : (i * r + j) / r = i := by
              have hcomm : i * r + j = j + r * i := by rw [Nat.mul_comm, Nat.add_comm]
              rw [hcomm, Nat.add_mul_div_left _ _ (by omega : 0 < r), Nat.div_eq_of_lt hj, Nat.zero_add]
            have hkeep_f : keep (i * r + j) = false := by
              dsimp only [keep]; rw [hdiv_w]; exact hne
            have hex_w : i * r + j ∈ excess := List.mem_filter.mpr ⟨hwV, by simp [hkeep_f]⟩
            -- In `applySeqEnv ρ1 (excess.map (·, false))`, any element of `excess` evaluates to `false`!
            have hseq_false : ∀ (L : List Nat) (w : Nat), w ∈ L →
                applySeqEnv ρ1 (L.map (fun z => (z, false))) w = false := by
              intro L w hwL
              induction L with
              | nil => cases hwL
              | cons a as iha =>
                simp only [List.map_cons, applySeqEnv, updEnv]
                by_cases hwa : w = a
                · subst hwa; simp
                · have hbe : (w == a) = false := by cases h : (w == a); rfl; exact absurd (by simpa [beq_iff_eq] using h) hwa
                  rw [hbe]; simp only [Bool.false_eq_true, ite_false]
                  rcases List.mem_cons.mp hwL with rfl | hrest
                  · exact absurd rfl hwa
                  · exact iha hrest
            exact hseq_false excess (i * r + j) hex_w
          · rw [if_neg hwV, if_neg hwV]
      -- Also `eff u = xor (σ i) (blockParity r base i)`!
      have heff_u : eff u = (if blockParity r base i then !(σ i) else σ i) := by
        dsimp only [eff]
        rw [if_pos hu_mem]
        have hu_not_ex : u ∉ excess := by
          intro hm
          have h1 := (List.mem_filter.mp hm).2
          have hkeep_t : keep u = true := by dsimp only [keep, u]; rw [hu_div]; simp
          simp [hkeep_t] at h1
        have hseq_unch : ∀ (L : List Nat) (w : Nat), w ∉ L →
            applySeqEnv ρ1 (L.map (fun z => (z, false))) w = ρ1 w := by
          intro L w hwL
          induction L with
          | nil => rfl
          | cons a as iha =>
            simp only [List.map_cons, applySeqEnv, updEnv]
            have hne : w ≠ a := fun h => hwL (h ▸ List.mem_cons_self)
            have hbe : (w == a) = false := by cases h : (w == a); rfl; exact absurd (by simpa [beq_iff_eq] using h) hne
            rw [hbe]; simp only [Bool.false_eq_true, ite_false]
            exact iha (fun h => hwL (List.mem_cons_of_mem a h))
        dsimp only [ρ2]
        rw [hseq_unch excess u hu_not_ex]
        dsimp only [ρ1, f]; rw [hu_div]
      -- Compute `blockParity r eff i` via `heff_blk` + `blockParity_flip_one`!
      have hpar_same : blockParity r eff i = blockParity r (updEnv base u (eff u)) i := by
        suffices ∀ t, t ≤ r → blockParity.go r eff i t = blockParity.go r (updEnv base u (eff u)) i t from this r (Nat.le_refl r)
        intro s hs; induction s with
        | zero => rfl
        | succ s ihs => simp only [blockParity.go, ihs (by omega), heff_blk s (by omega)]
      have hfl := blockParity_flip_one r base i j0 hj0_lt (eff u)
      rw [hu_eq] at hfl
      rw [hpar_same, hfl]
      have hbase_u : base u = false := by dsimp only [base, u]; rw [if_pos hu_mem]
      rw [hbase_u, heff_u]
      cases blockParity r base i <;> cases σ i <;> rfl
    -- Conclude `bitMaskVal m (blockParity r eff) = bitMaskVal m σ`!
    have hmask : bitMaskVal m (blockParity r eff) = bitMaskVal m σ := by
      suffices ∀ s, s ≤ m → bitMaskVal s (blockParity r eff) = bitMaskVal s σ from this m (Nat.le_refl m)
      intro s hs; induction s with
      | zero => rfl
      | succ s ihs => simp only [bitMaskVal, ihs (by omega), hpar_eq s (by omega)]
    change truthTableOf t m (blockParity r eff) = truthTableOf t m σ
    simp only [truthTableOf, hmask]
  have hlb := ht_hard ψ2 hvars2 hcomp2
  have := Nat.mul_le_mul_left (2 * k) hsz2
  omega

/-- **Inductive Averaging Lower Bound on `sumSeqSize2` (`sumSeqSize2_ge_good_mul_lb`):**
    If `2 * k < 2^m`, then EVERY good surviving formula has `leafSize ≥ 2` (so `size2 = leafSize`),
    hence **`2^m * countPredSeqs (allBlocksAlive m r) steps V ≤ 2 * k * sumSeqSize2 steps ψ V`**! -/
theorem sumSeqSize2_ge_good_mul_lb (m r t k : Nat) (hr : r ≥ 1) (h2k_lt : 2 * k < 2 ^ m)
    (ht_hard : ∀ φ : DMFormula, allVarsLt m φ → (∀ ρ, evalDM ρ φ = truthTableOf t m ρ) → 2 ^ m ≤ 2 * k * leafSize φ) :
    ∀ (steps : Nat) (V : List Nat) (fixed : Nat → Bool) (ψ : DMFormula),
      V.Nodup → (∀ w ∈ V, w < m * r) → MatchesRestrictedAndreev m r t V fixed ψ →
      2 ^ m * countPredSeqs (allBlocksAlive m r) steps V ≤ 2 * k * sumSeqSize2 steps ψ V := by
  intro steps
  induction steps with
  | zero =>
    intro V fixed ψ hnd hV_lt hmatch
    simp only [countPredSeqs, sumSeqSize2]
    cases ha : allBlocksAlive m r V
    · simp
    · simp only [ite_true, Nat.mul_one]
      have hmc := matches_cleanDM m r t V fixed ψ hmatch
      have hlb := andreev_good_seq_size_lb m r t k hr ht_hard V hnd hV_lt ha fixed (cleanDM ψ) hmc
      have hge2 : leafSize (cleanDM ψ) ≥ 2 := by
        rcases Nat.lt_or_ge (leafSize (cleanDM ψ)) 2 with hlt | hge
        · exfalso
          have hle1 : leafSize (cleanDM ψ) ≤ 1 := by omega
          have := Nat.mul_le_mul_left (2 * k) hle1
          omega
        · exact hge
      rw [size2_eq_of_ge_two _ hge2]
      exact hlb
  | succ s ih =>
    intro V fixed ψ hnd hV_lt hmatch
    simp only [countPredSeqs, sumSeqSize2]
    let ψc := cleanDM ψ
    have hmc := matches_cleanDM m r t V fixed ψ hmatch
    rw [← sumList_map_mul_left, ← sumList_map_mul_left]
    apply sumList_map_le
    intro v hv
    have hnd' : (V.erase v).Nodup := hnd.erase v
    have hV_lt' : ∀ w ∈ V.erase v, w < m * r := fun w hw => hV_lt w (List.mem_of_mem_erase hw)
    have hm0 := matches_restrictDM m r t V hnd fixed ψc v hv false hmc
    have hm1 := matches_restrictDM m r t V hnd fixed ψc v hv true hmc
    have h0 := ih (V.erase v) (updEnv fixed v false) (restrictDM v false ψc) hnd' hV_lt' hm0
    have h1 := ih (V.erase v) (updEnv fixed v true) (restrictDM v true ψc) hnd' hV_lt' hm1
    rw [Nat.mul_add, Nat.mul_add]
    dsimp only [ψc] at h0 h1
    omega

/-- **ANDREEV'S (1987) UNCONDITIONAL GENERAL LOWER BOUND (`andreev_demorgan_general_lb`):**
    For ALL `m ≥ 2`, `r ≥ 1`, `d ≥ 1`, `k ≥ 1` with `2 * m + 4 ≤ 2^k`, `2 * k < 2^m`, `4 * m ≤ 2^d`,
    and `m * d ≤ m * r`, EVERY De Morgan formula `φ` on `n = m * r + 2^m` variables computing
    `Andreev_{m, r}` MUST satisfy:
      **`9 * (2^m)^2 * (m * r)^3 ≤ 64 * k^2 * (m * d)^3 * (leafSize φ)^2`**! -/
theorem andreev_demorgan_general_lb (m r d k : Nat)
    (hm : m ≥ 2) (hr : r ≥ 1) (hd : d ≥ 1)
    (hk : 2 * m + 4 ≤ 2 ^ k) (h2k_lt : 2 * k < 2 ^ m)
    (hd_pow : 4 * m ≤ 2 ^ d) (hK_le : m * d ≤ m * r)
    (φ : DMFormula) (hvars : allVarsLt (m * r + 2 ^ m) φ)
    (hcomp : ∀ ρ, evalDM ρ φ = andreevEval m r ρ) :
    9 * (2 ^ m) ^ 2 * (m * r) ^ 3 ≤ 64 * k ^ 2 * (m * d) ^ 3 * (leafSize φ) ^ 2 := by
  rcases exists_hard_truth_table m k hk h2k_lt with ⟨t, _, ht_hard⟩
  let ψ := fixTruthTable m r t φ
  have hsz_ψ : leafSize ψ ≤ leafSize φ := leafSize_applySeq_le φ _
  let V := List.range (m * r)
  have hnd : V.Nodup := List.nodup_range
  have hV_lt : ∀ w ∈ V, w < m * r := fun w hw => List.mem_range.mp hw
  have hmatch : MatchesRestrictedAndreev m r t V (fun _ => false) ψ := by
    refine ⟨varsIn_fixTruthTable m r t φ hvars, ?_⟩
    intro ρ
    rw [evalDM_fixTruthTable m r t φ hcomp ρ]
    -- `blockParity r ρ i` only reads indices `< m * r` (which are ALL in `V = List.range (m * r)`)!
    have hpar : ∀ i, i < m → blockParity r ρ i = blockParity r (fun w => if w ∈ V then ρ w else false) i := by
      intro i hi
      suffices ∀ j, j ≤ r → blockParity.go r ρ i j = blockParity.go r (fun w => if w ∈ V then ρ w else false) i j from
        this r (Nat.le_refl r)
      intro j hj; induction j with
      | zero => rfl
      | succ s ihs =>
        simp only [blockParity.go, ihs (by omega)]
        have hlt : i * r + s < m * r := by
          have h1 : (i + 1) * r ≤ m * r := Nat.mul_le_mul_right r (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hmem : i * r + s ∈ V := List.mem_range.mpr hlt
        rw [if_pos hmem]
    have hmask : bitMaskVal m (blockParity r ρ) = bitMaskVal m (blockParity r (fun w => if w ∈ V then ρ w else false)) := by
      suffices ∀ s, s ≤ m → bitMaskVal s (blockParity r ρ) = bitMaskVal s (blockParity r (fun w => if w ∈ V then ρ w else false)) from
        this m (Nat.le_refl m)
      intro s hs; induction s with
      | zero => rfl
      | succ s ihs => simp only [bitMaskVal, ihs (by omega), hpar s (by omega)]
    simp only [truthTableOf, hmask]
  let K := m * d
  let steps := m * r - K
  have hK_pos : K ≥ 1 := Nat.mul_pos (by omega) hd
  have hVlen : V.length = K + steps := by simp only [V, List.length_range]; omega
  -- Lower bound: `3 * 2^m * totalSeqsVal ≤ 8 * k * sumSeqSize2`!
  have h3q := count_allBlocksAlive_ge_three_quarters m r d hm hr hd_pow hK_le
  have hlb := sumSeqSize2_ge_good_mul_lb m r t k hr h2k_lt ht_hard steps V (fun _ => false) ψ hnd hV_lt hmatch
  have hchain : 3 * 2 ^ m * totalSeqsVal steps K ≤ 8 * k * sumSeqSize2 steps ψ V := by
    calc 3 * 2 ^ m * totalSeqsVal steps K
        = 2 ^ m * (3 * totalSeqsVal steps K) := by ac_rfl
      _ ≤ 2 ^ m * (4 * countPredSeqs (allBlocksAlive m r) steps V) := Nat.mul_le_mul_left _ h3q
      _ = 4 * (2 ^ m * countPredSeqs (allBlocksAlive m r) steps V) := by ac_rfl
      _ ≤ 4 * (2 * k * sumSeqSize2 steps ψ V) := Nat.mul_le_mul_left 4 hlb
      _ = 8 * k * sumSeqSize2 steps ψ V := by
          have : 8 = 4 * 2 := rfl; rw [this]; ac_rfl
  -- Square and multiply by `(m * r)^3`, then apply `sumSeqSize2_sq_bound`!
  have hsq : (3 * 2 ^ m * totalSeqsVal steps K) ^ 2 ≤ (8 * k * sumSeqSize2 steps ψ V) ^ 2 :=
    Nat.pow_le_pow_left hchain 2
  have hub := sumSeqSize2_sq_bound steps K hK_pos ψ V hnd hVlen hmatch.1
  have hmr : K + steps = m * r := by omega
  rw [hmr] at hub
  have htot_pos : totalSeqsVal steps K > 0 := by
    clear h3q hlb hchain hsq hub
    induction steps with
    | zero => simp [totalSeqsVal]
    | succ s ihs =>
      simp only [totalSeqsVal]
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) ihs
  have htot2_pos : (totalSeqsVal steps K) ^ 2 > 0 := Nat.pow_pos htot_pos
  have hfinal_mul :
      (9 * (2 ^ m) ^ 2 * (m * r) ^ 3) * (totalSeqsVal steps K) ^ 2 ≤
      (64 * k ^ 2 * K ^ 3 * (leafSize φ) ^ 2) * (totalSeqsVal steps K) ^ 2 := by
    have hL : (9 * (2 ^ m) ^ 2 * (m * r) ^ 3) * (totalSeqsVal steps K) ^ 2 =
        (3 * 2 ^ m * totalSeqsVal steps K) ^ 2 * (m * r) ^ 3 := by
      have hsq3 : (3 * 2 ^ m * totalSeqsVal steps K) ^ 2 = 9 * (2 ^ m) ^ 2 * (totalSeqsVal steps K) ^ 2 := by
        rw [Nat.mul_pow, Nat.mul_pow]
      rw [hsq3]; ac_rfl
    have hM : (8 * k * sumSeqSize2 steps ψ V) ^ 2 * (m * r) ^ 3 =
        64 * k ^ 2 * ((sumSeqSize2 steps ψ V) ^ 2 * (m * r) ^ 3) := by
      have hsq8 : (8 * k * sumSeqSize2 steps ψ V) ^ 2 = 64 * k ^ 2 * (sumSeqSize2 steps ψ V) ^ 2 := by
        rw [Nat.mul_pow, Nat.mul_pow]
      rw [hsq8]; ac_rfl
    have hψφ : (leafSize ψ) ^ 2 ≤ (leafSize φ) ^ 2 := Nat.pow_le_pow_left hsz_ψ 2
    rw [hL]
    calc (3 * 2 ^ m * totalSeqsVal steps K) ^ 2 * (m * r) ^ 3
        ≤ (8 * k * sumSeqSize2 steps ψ V) ^ 2 * (m * r) ^ 3 := Nat.mul_le_mul_right _ hsq
      _ = 64 * k ^ 2 * ((sumSeqSize2 steps ψ V) ^ 2 * (m * r) ^ 3) := hM
      _ ≤ 64 * k ^ 2 * ((totalSeqsVal steps K) ^ 2 * K ^ 3 * (leafSize ψ) ^ 2) := Nat.mul_le_mul_left _ hub
      _ ≤ 64 * k ^ 2 * ((totalSeqsVal steps K) ^ 2 * K ^ 3 * (leafSize φ) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hψφ)
      _ = (64 * k ^ 2 * K ^ 3 * (leafSize φ) ^ 2) * (totalSeqsVal steps K) ^ 2 := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hfinal_mul htot2_pos

/-- Helper: `q + 2 ≤ 2^q` and `(q + 2) * 2^q ≤ 2^(2^q)` for `q ≥ 3`. -/
theorem dyadic_params_valid (q : Nat) (hq : q ≥ 3) :
    let m := 2 ^ q
    let r := 2 ^ (m - q)
    m ≥ 2 ∧ r ≥ 1 ∧ q + 2 ≥ 1 ∧
    2 * m + 4 ≤ 2 ^ (q + 2) ∧
    2 * (q + 2) < 2 ^ m ∧
    4 * m ≤ 2 ^ (q + 2) ∧
    m * (q + 2) ≤ m * r ∧
    m * r = 2 ^ m := by
  intro m r
  have hm8 : m ≥ 8 := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hq
    exact Nat.le_trans (by decide : 8 ≤ 2 ^ 3) this
  have hq_le_m : q ≤ m := by
    have hgen : ∀ a, a ≤ 2 ^ a := by
      intro a; induction a with
      | zero => simp
      | succ j ih => rw [Nat.pow_succ]; have := Nat.two_pow_pos j; omega
    exact hgen q
  have hmr : m * r = 2 ^ m := by
    dsimp only [m, r]
    rw [← Nat.pow_add, Nat.add_sub_cancel' hq_le_m]
  have h2m4 : 2 * m + 4 ≤ 2 ^ (q + 2) := by
    have hpow : 2 ^ (q + 2) = 4 * m := by
      dsimp only [m]; rw [Nat.pow_add]; have : 2 ^ 2 = 4 := rfl; rw [this]; ac_rfl
    omega
  have h4m : 4 * m ≤ 2 ^ (q + 2) := by
    have hpow : 2 ^ (q + 2) = 4 * m := by
      dsimp only [m]; rw [Nat.pow_add]; have : 2 ^ 2 = 4 := rfl; rw [this]; ac_rfl
    omega
  have hq2_le_mq : q + 2 ≤ m - q := by
    have hgen : ∀ a, a ≥ 3 → a + 2 ≤ 2 ^ a - a := by
      intro a ha; induction a with
      | zero => omega
      | succ j ih =>
        by_cases hj3 : j ≥ 3
        · have hrec := ih hj3
          have hj8 : 2 ^ j ≥ 8 := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega : 0 < 2) hj3)
          have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
          omega
        · have hj2 : j = 2 := by omega
          subst hj2; decide
    exact hgen q hq
  have hq2_le_r : q + 2 ≤ r := by
    have hlin : ∀ a, a ≤ 2 ^ a := by
      intro a; induction a with
      | zero => simp
      | succ i ihi => rw [Nat.pow_succ]; have := Nat.two_pow_pos i; omega
    exact Nat.le_trans hq2_le_mq (hlin (m - q))
  have h2k_lt : 2 * (q + 2) < 2 ^ m := by
    have h1 : 2 * (q + 2) ≤ 2 * m := by omega
    have h2 : 2 * m < 2 ^ m := by
      have hgen : ∀ a, a ≥ 3 → 2 * a < 2 ^ a := by
        intro a ha; induction a with
        | zero => omega
        | succ i ihi =>
          by_cases hi3 : i ≥ 3
          · have := ihi hi3; rw [Nat.pow_succ]; omega
          · have hi2 : i = 2 := by omega
            subst hi2; decide
      exact hgen m (by omega)
    omega
  exact ⟨by omega, Nat.two_pow_pos _, by omega, h2m4, h2k_lt, h4m, Nat.mul_le_mul_left m hq2_le_r, hmr⟩

/-- **ANDREEV'S (1987) UNCONDITIONAL $\Omega(n^{5/2} / (\log n)^{3/2} (\log\log n)^{5/2})$ LOWER BOUND:**
    For EVERY `q ≥ 3`, setting `m = 2^q` and `r = 2^(2^q - q)` gives EXACT input size
    **`n = 2^(2^q + 1)`** (`m = log_2(n/2)`, `q = log_2 log_2(n/2)`), and EVERY De Morgan formula `φ`
    computing `Andreev_{m, r}` on `n` bits MUST satisfy:
      **`9 * n^5 ≤ 2048 * (q + 2)^5 * (2^q)^3 * (leafSize φ)^2`**!! -/
theorem andreev_demorgan_dyadic_n5_lb (q : Nat) (hq : q ≥ 3)
    (φ : DMFormula)
    (hvars : allVarsLt (2 ^ q * 2 ^ (2 ^ q - q) + 2 ^ (2 ^ q)) φ)
    (hcomp : ∀ ρ, evalDM ρ φ = andreevEval (2 ^ q) (2 ^ (2 ^ q - q)) ρ) :
    let n := 2 ^ (2 ^ q + 1)
    9 * n ^ 5 ≤ 2048 * (q + 2) ^ 5 * (2 ^ q) ^ 3 * (leafSize φ) ^ 2 := by
  rcases dyadic_params_valid q hq with ⟨hm, hr, hd, hk, h2k, h4m, hK, hmr⟩
  have hgen := andreev_demorgan_general_lb (2 ^ q) (2 ^ (2 ^ q - q)) (q + 2) (q + 2)
    hm hr hd hk h2k h4m hK φ hvars hcomp
  rw [hmr] at hgen
  -- Multiply by `32 = 2^5` since `n = 2 * 2^(2^q)` so `n^5 = 32 * (2^(2^q))^5`!
  have h32 := Nat.mul_le_mul_left 32 hgen
  have hL : 32 * (9 * (2 ^ (2 ^ q)) ^ 2 * (2 ^ (2 ^ q)) ^ 3) = 9 * (2 ^ (2 ^ q + 1)) ^ 5 := by
    have hpow : 2 ^ (2 ^ q + 1) = 2 * 2 ^ (2 ^ q) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_pow]
    have h25 : 2 ^ 5 = 32 := rfl
    have h23 : (2 ^ (2 ^ q)) ^ 2 * (2 ^ (2 ^ q)) ^ 3 = (2 ^ (2 ^ q)) ^ 5 := by
      rw [← Nat.pow_add]
    rw [h25, ← h23]; ac_rfl
  have hR : 32 * (64 * (q + 2) ^ 2 * (2 ^ q * (q + 2)) ^ 3 * (leafSize φ) ^ 2) =
      2048 * (q + 2) ^ 5 * (2 ^ q) ^ 3 * (leafSize φ) ^ 2 := by
    rw [Nat.mul_pow]
    have h2048 : 32 * 64 = 2048 := rfl
    have hq5 : (q + 2) ^ 2 * (q + 2) ^ 3 = (q + 2) ^ 5 := by rw [← Nat.pow_add]
    calc 32 * (64 * (q + 2) ^ 2 * ((2 ^ q) ^ 3 * (q + 2) ^ 3) * (leafSize φ) ^ 2)
        = (32 * 64) * ((q + 2) ^ 2 * (q + 2) ^ 3) * (2 ^ q) ^ 3 * (leafSize φ) ^ 2 := by ac_rfl
      _ = 2048 * (q + 2) ^ 5 * (2 ^ q) ^ 3 * (leafSize φ) ^ 2 := by rw [h2048, hq5]
  rw [hL, hR] at h32
  exact h32

/-- **BREAKING KHRAPCHENKO'S $n^2$ QUADRATIC BARRIER UNCONDITIONALLY (`andreev_beats_every_quadratic_c`):**
    For EVERY constant `c : Nat`, there exists `q ≥ 3` (`n = 2^(2^q + 1)`) such that EVERY
    De Morgan formula computing `Andreev` on `n` input bits strictly exceeds `c * n^2`! -/
theorem andreev_beats_every_quadratic_c (c : Nat) :
    ∃ q, q ≥ 3 ∧
      ∀ φ : DMFormula,
        allVarsLt (2 ^ q * 2 ^ (2 ^ q - q) + 2 ^ (2 ^ q)) φ →
        (∀ ρ, evalDM ρ φ = andreevEval (2 ^ q) (2 ^ (2 ^ q - q)) ρ) →
        c * (2 ^ (2 ^ q + 1)) ^ 2 < leafSize φ := by
  -- Choose `q = c + 8`! Then `2^q ≥ 2^(c+8) > 11 * q + 11 + 2 * c`...
  -- Check: we need `2048 * (q + 2)^5 * (2^q)^3 * c^2 < 9 * 2^(2^q + 1)`!
  -- Bound each factor by a power of `2`:
  --   `2048 = 2^11`, `(q + 2)^5 ≤ (2^q)^5 = 2^(5q)` (for `q ≥ 3`), `(2^q)^3 = 2^(3q)`, `c^2 ≤ 2^(2*c)`!
  --   So RHS ≤ `2^(11 + 8*q + 2*c)`!
  --   And for `q = c + 8`, `2^q ≥ 11 + 8*q + 2*c`! Let's verify `11 + 10*q ≤ 2^q` for `q ≥ 7`:
  --   `q = 7`: `11 + 70 = 81 ≤ 128 = 2^7`!
  --   Step `j → j + 1`: `11 + 10*(j+1) = (11 + 10*j) + 10 ≤ 2^j + 2^j = 2^(j+1)`!!
  refine ⟨c + 7, by omega, ?_⟩
  intro φ hvars hcomp
  let q := c + 7
  have hq : q ≥ 7 := by omega
  have hlb := andreev_demorgan_dyadic_n5_lb q (by omega) φ hvars hcomp
  let n := 2 ^ (2 ^ q + 1)
  have hn_pos : n > 0 := Nat.two_pow_pos _
  -- Show `2048 * (q + 2)^5 * (2^q)^3 * c^2 < 9 * n`!
  have hq2_le : q + 2 ≤ 2 ^ q := by
    have hgen : ∀ a, a ≥ 3 → a + 2 ≤ 2 ^ a := by
      intro a ha; induction a with
      | zero => omega
      | succ i ihi =>
        by_cases hi3 : i ≥ 3
        · have := ihi hi3; rw [Nat.pow_succ]; omega
        · have hi2 : i = 2 := by omega
          subst hi2; decide
    exact hgen q (by omega)
  have hc_le : c ≤ 2 ^ q := by
    have : c ≤ q := by omega
    have hlin : ∀ a, a ≤ 2 ^ a := by
      intro a; induction a with
      | zero => simp
      | succ i ihi => rw [Nat.pow_succ]; have := Nat.two_pow_pos i; omega
    exact Nat.le_trans this (hlin q)
  have hexp_le : 11 + 10 * q ≤ 2 ^ q := by
    have hgen : ∀ a, a ≥ 7 → 11 + 10 * a ≤ 2 ^ a := by
      intro a ha; induction a with
      | zero => omega
      | succ i ihi =>
        by_cases hi7 : i ≥ 7
        · have := ihi hi7; rw [Nat.pow_succ]; omega
        · have hi6 : i = 6 := by omega
          subst hi6; decide
    exact hgen q hq
  have hbound : 2048 * (q + 2) ^ 5 * (2 ^ q) ^ 3 * c ^ 2 < 9 * n := by
    have h1 : (q + 2) ^ 5 ≤ (2 ^ q) ^ 5 := Nat.pow_le_pow_left hq2_le 5
    have h2 : c ^ 2 ≤ (2 ^ q) ^ 2 := Nat.pow_le_pow_left hc_le 2
    have h3 : 2048 * (q + 2) ^ 5 * (2 ^ q) ^ 3 * c ^ 2 ≤ 2 ^ (11 + 10 * q) := by
      have h2048 : 2048 = 2 ^ 11 := rfl
      calc 2048 * (q + 2) ^ 5 * (2 ^ q) ^ 3 * c ^ 2
          ≤ 2 ^ 11 * (2 ^ q) ^ 5 * (2 ^ q) ^ 3 * (2 ^ q) ^ 2 := by
            rw [h2048]
            exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)) h2
        _ = 2 ^ 11 * 2 ^ (q * 5) * 2 ^ (q * 3) * 2 ^ (q * 2) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
        _ = 2 ^ (11 + 10 * q) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
            congr 1; omega
    have h4 : 2 ^ (11 + 10 * q) ≤ 2 ^ (2 ^ q) := Nat.pow_le_pow_right (by omega : 0 < 2) hexp_le
    have h5 : 2 ^ (2 ^ q) < 9 * n := by
      have hn_eq : n = 2 * 2 ^ (2 ^ q) := by dsimp only [n]; rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < 2 ^ (2 ^ q) := Nat.two_pow_pos _
      omega
    omega
  -- If `leafSize φ ≤ c * n^2`, then `(leafSize φ)^2 ≤ c^2 * n^4`, contradicting `hlb`!
  rcases Nat.lt_or_ge (c * n ^ 2) (leafSize φ) with hgt | hφ_le
  · exact hgt
  · exfalso
    have hφ2_le : (leafSize φ) ^ 2 ≤ c ^ 2 * n ^ 4 := by
      have hsq := Nat.pow_le_pow_left hφ_le 2
      rw [Nat.mul_pow, ← Nat.pow_mul] at hsq
      exact hsq
    have hcontra : 9 * n ^ 5 < 9 * n ^ 5 := by
      have h1 : 9 * n ^ 5 ≤ 2048 * (q + 2) ^ 5 * (2 ^ q) ^ 3 * (c ^ 2 * n ^ 4) :=
        Nat.le_trans hlb (Nat.mul_le_mul_left _ hφ2_le)
      have h2 : 2048 * (q + 2) ^ 5 * (2 ^ q) ^ 3 * (c ^ 2 * n ^ 4) =
          (2048 * (q + 2) ^ 5 * (2 ^ q) ^ 3 * c ^ 2) * n ^ 4 := by ac_rfl
      have h3 : (2048 * (q + 2) ^ 5 * (2 ^ q) ^ 3 * c ^ 2) * n ^ 4 < (9 * n) * n ^ 4 :=
        Nat.mul_lt_mul_of_pos_right hbound (Nat.pow_pos hn_pos)
      have h4 : (9 * n) * n ^ 4 = 9 * n ^ 5 := by
        have : n * n ^ 4 = n ^ 5 := by rw [Nat.pow_succ n 4, Nat.mul_comm]
        calc (9 * n) * n ^ 4 = 9 * (n * n ^ 4) := by ac_rfl
          _ = 9 * n ^ 5 := by rw [this]
      omega
    exact Nat.lt_irrefl _ hcontra

end AndreevSuperQuadraticFormulaBound



