/-
  ConstructiveDicksonNormalFormSat.lean

  Moonshot #2 — Constructive F_2 Symplectic / Dickson Normal Form Algorithm
  & Exact Quadratic-Form Counting / Branching:
    Turns ANY dense quadratic Boolean polynomial over F_2
      Q(x) = XOR_{i < j} a_{ij} (x_i && x_j) XOR XOR_i b_i x_i XOR c
    (potentially containing Theta(n^2) quadratic monomials!) constructively into
    exact **Dickson Normal Form**
      Q(x) = XOR_{t=1}^r (L_t(x) && R_t(x)) XOR L_0(x) XOR c_0
    with symplectic rank `2 * r <= n`, eliminating both pivot variables (p_t, q_t)
    at every step via a self-inverse triangular symplectic shear.

  Main machine-checked theorems:
    1. `symplectic_peel_identity` & `symplectic_shear_involutive`:
       Exact F_2 identity
         (xp && xq) ^^ (xp && A) ^^ (xq && B) = ((xp ^^ B) && (xq ^^ A)) ^^ (A && B)
       and proof that `(xp, xq) |-> (xp ^^ B, xq ^^ A)` is a bijective involution on F_2^2.
    2. `evalPairs_extract` & `xorLin_and_xorLin`:
       Exact extraction of an arbitrary pivot `q` from a symmetric quadratic form and
       exact F_2 quadratic+linear expansion of a product of two linear forms `A(x) && B(x)`.
    3. `evalQuad_eq_evalDickson` (Constructive Dickson's Theorem over F_2):
       For EVERY variable list `vs`, EVERY symmetric quadratic form `Q`, and EVERY assignment `x`,
         `evalQuad vs Q x = evalDickson (dicksonReduce vs Q) x`.
    4. `dicksonReduce_rank_le_half`:
       The output symplectic rank `r = (dicksonReduce vs Q).pairs.length` ALWAYS satisfies
         `2 * r <= vs.length`,
       proving every n-variable quadratic Boolean function has multiplicative complexity `<= floor(n/2)`.
    5. `dickson_exact_solution_count`:
       Exact model-counting theorem for rank-`r` Dickson forms `D_r(u, v) = XOR_{t=1}^r (u_t && v_t)`
       on `2*r` independent bits:
         - `#(D_r = true)  = 2^(r - 1) * (2^r - 1)`  (strictly `< 2^(2r - 1)`)
         - `#(D_r = false) = 2^(r - 1) * (2^r + 1)`
         - `#(D_r = true) + #(D_r = false) = 2^(2*r)`.

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace ConstructiveDicksonNormalFormSat

/-! ## Section 1: Boolean F_2 arithmetic & symplectic peeling identities -/

theorem xor_assoc_b (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem xor_comm_b (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl

theorem xor_self_b (a : Bool) : xor a a = false := by
  cases a <;> rfl

theorem xor_false_b (a : Bool) : xor a false = a := by
  cases a <;> rfl

theorem false_xor_b (a : Bool) : xor false a = a := by
  cases a <;> rfl

theorem and_xor_distrib_l (a b c : Bool) : (a && xor b c) = xor (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem and_xor_distrib_r (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Core F_2 symplectic peeling identity (eliminates BOTH `xp` and `xq` into one AND gate). -/
theorem symplectic_peel_identity (xp xq A B : Bool) :
    xor (xp && xq) (xor (xp && A) (xq && B)) =
    xor ((xor xp B) && (xor xq A)) (A && B) := by
  cases xp <;> cases xq <;> cases A <;> cases B <;> rfl

/-- The triangular symplectic shear `(xp, xq) |-> (xp ^^ B, xq ^^ A)` is its own inverse
    (hence a bijection preserving exact solution counts). -/
theorem symplectic_shear_involutive (xp xq A B : Bool) :
    (xor (xor xp B) B, xor (xor xq A) A) = (xp, xq) := by
  cases xp <;> cases xq <;> cases A <;> cases B <;> rfl

/-! ## Section 2: Quadratic forms, linear forms, and Dickson normal forms -/

structure QuadForm where
  pair  : Nat → Nat → Bool
  lin   : Nat → Bool
  const : Bool

def QuadForm.isSym (Q : QuadForm) : Prop :=
  ∀ u v, Q.pair u v = Q.pair v u

/-- Affine linear form `XOR_{v in vs} (coeff v && x v) XOR const`. -/
structure AffineForm where
  vars  : List Nat
  coeff : Nat → Bool
  const : Bool

def xorLin : List Nat → (Nat → Bool) → (Nat → Bool) → Bool
  | [],        _,     _ => false
  | v :: rest, coeff, x => xor (coeff v && x v) (xorLin rest coeff x)

def AffineForm.eval (L : AffineForm) (x : Nat → Bool) : Bool :=
  xor (xorLin L.vars L.coeff x) L.const

def evalPairs : List Nat → (Nat → Nat → Bool) → (Nat → Bool) → Bool
  | [],        _,    _ => false
  | v :: rest, pair, x => xor (x v && xorLin rest (pair v) x) (evalPairs rest pair x)

def evalQuad (vs : List Nat) (Q : QuadForm) (x : Nat → Bool) : Bool :=
  xor (evalPairs vs Q.pair x) (xor (xorLin vs Q.lin x) Q.const)

/-- Dickson normal form: `XOR_{(L, R) in pairs} (L(x) && R(x)) XOR linPart(x)`. -/
structure DicksonForm where
  pairs   : List (AffineForm × AffineForm)
  linPart : AffineForm

def evalDicksonPairs : List (AffineForm × AffineForm) → (Nat → Bool) → Bool
  | [],             _ => false
  | (L, R) :: rest, x => xor (L.eval x && R.eval x) (evalDicksonPairs rest x)

def evalDickson (D : DicksonForm) (x : Nat → Bool) : Bool :=
  xor (evalDicksonPairs D.pairs x) (D.linPart.eval x)

/-! ## Section 3: Exact algebraic lemmas for `xorLin` and `evalPairs` -/

theorem xorLin_false (vs : List Nat) (f : Nat → Bool) (x : Nat → Bool)
    (hzero : ∀ v ∈ vs, f v = false) :
    xorLin vs f x = false := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [xorLin, hzero v (List.Mem.head _), Bool.false_and, false_xor_b]
    exact ih (fun u hu => hzero u (List.Mem.tail _ hu))

theorem xorLin_xor (vs : List Nat) (f g : Nat → Bool) (x : Nat → Bool) :
    xorLin vs (fun u => xor (f u) (g u)) x = xor (xorLin vs f x) (xorLin vs g x) := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [xorLin, ih, and_xor_distrib_r]
    cases (f v && x v) <;> cases (g v && x v) <;> cases (xorLin rest f x) <;> cases (xorLin rest g x) <;> rfl

theorem xorLin_const_and (vs : List Nat) (c : Bool) (f : Nat → Bool) (x : Nat → Bool) :
    xorLin vs (fun u => c && f u) x = (c && xorLin vs f x) := by
  induction vs with
  | nil =>
    simp [xorLin]
  | cons v rest ih =>
    simp only [xorLin, ih]
    cases c <;> cases (f v) <;> cases (x v) <;> cases (xorLin rest f x) <;> rfl

theorem xorLin_append_extract (pre post : List Nat) (q : Nat) (f : Nat → Bool) (x : Nat → Bool) :
    xorLin (pre ++ q :: post) f x = xor (f q && x q) (xorLin (pre ++ post) f x) := by
  induction pre with
  | nil => rfl
  | cons u pre' ih =>
    simp only [List.cons_append, xorLin, ih]
    cases (f u && x u) <;> cases (f q && x q) <;> cases (xorLin (pre' ++ post) f x) <;> rfl

theorem evalPairs_xor (vs : List Nat) (p1 p2 : Nat → Nat → Bool) (x : Nat → Bool) :
    evalPairs vs (fun u v => xor (p1 u v) (p2 u v)) x =
    xor (evalPairs vs p1 x) (evalPairs vs p2 x) := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [evalPairs, xorLin_xor, ih, and_xor_distrib_l]
    cases (x v && xorLin rest (p1 v) x) <;>
      cases (x v && xorLin rest (p2 v) x) <;>
      cases (evalPairs rest p1 x) <;>
      cases (evalPairs rest p2 x) <;> rfl

/-- Exact extraction of an arbitrary variable `q` from the middle of `pre ++ q :: post`
    in a symmetric quadratic form. -/
theorem evalPairs_extract (pre post : List Nat) (q : Nat)
    (pair : Nat → Nat → Bool) (hsym : ∀ u v, pair u v = pair v u) (x : Nat → Bool) :
    evalPairs (pre ++ q :: post) pair x =
    xor (x q && xorLin (pre ++ post) (pair q) x) (evalPairs (pre ++ post) pair x) := by
  induction pre with
  | nil => rfl
  | cons u pre' ih =>
    simp only [List.cons_append, evalPairs, xorLin_append_extract, ih, xorLin]
    rw [hsym u q]
    cases (x u) <;> cases (x q) <;> cases (pair q u) <;>
      cases (xorLin (pre' ++ post) (pair u) x) <;>
      cases (xorLin (pre' ++ post) (pair q) x) <;>
      cases (evalPairs (pre' ++ post) pair x) <;> rfl

/-- Exact F_2 expansion of a product of two linear forms `A(x) && B(x)` into a symmetric
    quadratic form plus a linear form (using `x_u && x_u = x_u` over F_2!). -/
theorem xorLin_and_xorLin (vs : List Nat) (a b : Nat → Bool) (x : Nat → Bool) :
    (xorLin vs a x && xorLin vs b x) =
    xor (evalPairs vs (fun u v => xor (a u && b v) (b u && a v)) x)
        (xorLin vs (fun u => a u && b u) x) := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [xorLin, evalPairs]
    have hcross :
        xorLin rest (fun u => xor (a v && b u) (b v && a u)) x =
        xor (a v && xorLin rest b x) (b v && xorLin rest a x) := by
      rw [xorLin_xor, xorLin_const_and, xorLin_const_and]
    rw [hcross]
    have ih' : (xorLin rest a x && xorLin rest b x) =
        xor (evalPairs rest (fun u v => xor (a u && b v) (b u && a v)) x)
            (xorLin rest (fun u => a u && b u) x) := ih
    generalize h1 : xorLin rest a x = AR at *
    generalize h2 : xorLin rest b x = BR at *
    generalize h3 : evalPairs rest (fun u v => xor (a u && b v) (b u && a v)) x = EP at *
    generalize h4 : xorLin rest (fun u => a u && b u) x = LN at *
    cases (a v) <;> cases (b v) <;> cases (x v) <;> cases AR <;> cases BR <;> cases EP <;> cases LN <;> simp_all

/-! ## Section 4: Executable constructive Dickson reduction algorithm -/

/-- Find the first element `q` in `vs` satisfying `pred q = true`, splitting `vs = pre ++ q :: post`. -/
def splitFirst (pred : Nat → Bool) : List Nat → Option (List Nat × Nat × List Nat)
  | [] => none
  | v :: rest =>
    if pred v then
      some ([], v, rest)
    else
      match splitFirst pred rest with
      | none => none
      | some (pre, q, post) => some (v :: pre, q, post)

theorem splitFirst_none_iff (pred : Nat → Bool) (vs : List Nat)
    (hnone : splitFirst pred vs = none) :
    ∀ v ∈ vs, pred v = false := by
  induction vs with
  | nil => intro v hv; cases hv
  | cons u rest ih =>
    simp only [splitFirst] at hnone
    cases hp : pred u with
    | true =>
      simp [hp] at hnone
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hnone
      cases hrec : splitFirst pred rest with
      | none =>
        intro v hv
        cases hv with
        | head => exact hp
        | tail _ hmem => exact ih hrec v hmem
      | some res =>
        rw [hrec] at hnone
        simp at hnone

theorem splitFirst_some_spec (pred : Nat → Bool) (vs : List Nat)
    (pre post : List Nat) (q : Nat)
    (hsome : splitFirst pred vs = some (pre, q, post)) :
    vs = pre ++ q :: post ∧ pred q = true := by
  induction vs generalizing pre with
  | nil => simp [splitFirst] at hsome
  | cons u rest ih =>
    simp only [splitFirst] at hsome
    cases hp : pred u with
    | true =>
      simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hp⟩
    | false =>
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hsome
      cases hrec : splitFirst pred rest with
      | none =>
        rw [hrec] at hsome
        simp at hsome
      | some res =>
        rcases res with ⟨pre', q', post'⟩
        rw [hrec] at hsome
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl, rfl⟩
        rcases ih pre' hrec with ⟨heq, hq⟩
        exact ⟨by simp [heq], hq⟩

/-- Residual quadratic form on `rem = pre ++ post` after peeling symplectic pair `(p, q)`. -/
def peelResidue (Q : QuadForm) (p q : Nat) : QuadForm :=
  let a := Q.pair p
  let b := Q.pair q
  let cA := Q.lin p
  let cB := Q.lin q
  { pair  := fun u v => xor (Q.pair u v) (xor (a u && b v) (b u && a v))
    lin   := fun u => xor (Q.lin u) (xor (a u && b u) (xor (cA && b u) (cB && a u)))
    const := xor Q.const (cA && cB) }

theorem peelResidue_isSym (Q : QuadForm) (hsym : Q.isSym) (p q : Nat) :
    (peelResidue Q p q).isSym := by
  intro u v
  simp only [peelResidue]
  rw [hsym u v]
  cases (Q.pair p u) <;> cases (Q.pair q v) <;> cases (Q.pair q u) <;> cases (Q.pair p v) <;> rfl

/-! ## Section 5: Self-contained Dickson normal form & Constructive Dickson's Theorem over F_2 -/

theorem xorLin_eq_of_eq_on_mem (vs : List Nat) (f g : Nat → Bool) (x : Nat → Bool)
    (heq : ∀ u ∈ vs, f u = g u) :
    xorLin vs f x = xorLin vs g x := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [xorLin, heq v (List.Mem.head _), ih (fun u hu => heq u (List.Mem.tail _ hu))]

/-- Self-contained linear remainder storing each peeled variable with its own exact coefficient. -/
structure LinearTerms where
  terms : List (Nat × Bool)
  const : Bool

def LinearTerms.eval (L : LinearTerms) (x : Nat → Bool) : Bool :=
  let rec go : List (Nat × Bool) → Bool
    | [] => false
    | (v, c) :: rest => xor (c && x v) (go rest)
  xor (go L.terms) L.const

structure DicksonFormExact where
  pairs   : List (AffineForm × AffineForm)
  linPart : LinearTerms

def evalDicksonExact (D : DicksonFormExact) (x : Nat → Bool) : Bool :=
  xor (evalDicksonPairs D.pairs x) (D.linPart.eval x)

def dicksonExactAux : Nat → List Nat → QuadForm → DicksonFormExact
  | 0, _, Q =>
      { pairs := [], linPart := { terms := [], const := Q.const } }
  | _, [], Q =>
      { pairs := [], linPart := { terms := [], const := Q.const } }
  | fuel + 1, p :: rest, Q =>
      match splitFirst (Q.pair p) rest with
      | none =>
          let D := dicksonExactAux fuel rest Q
          { pairs := D.pairs
            linPart := { terms := (p, Q.lin p) :: D.linPart.terms, const := D.linPart.const } }
      | some (pre, q, post) =>
          let rem := pre ++ post
          let L : AffineForm := { vars := p :: rem, coeff := fun u => if u = p then true else Q.pair q u, const := Q.lin q }
          let R : AffineForm := { vars := q :: rem, coeff := fun u => if u = q then true else Q.pair p u, const := Q.lin p }
          let D := dicksonExactAux fuel rem (peelResidue Q p q)
          { pairs := (L, R) :: D.pairs, linPart := D.linPart }

def dicksonExact (vs : List Nat) (Q : QuadForm) : DicksonFormExact :=
  dicksonExactAux vs.length vs Q

/-- Exact single-step symplectic peeling theorem on a nodup variable list `p :: pre ++ q :: post`. -/
theorem evalQuad_peel_step (p q : Nat) (pre post : List Nat)
    (Q : QuadForm) (hsym : Q.isSym)
    (hpq : Q.pair p q = true)
    (hp_not_rem : p ∉ pre ++ post)
    (hq_not_rem : q ∉ pre ++ post)
    (x : Nat → Bool) :
    let rem := pre ++ post
    let L : AffineForm := { vars := p :: rem, coeff := fun u => if u = p then true else Q.pair q u, const := Q.lin q }
    let R : AffineForm := { vars := q :: rem, coeff := fun u => if u = q then true else Q.pair p u, const := Q.lin p }
    evalQuad (p :: (pre ++ q :: post)) Q x =
    xor (L.eval x && R.eval x) (evalQuad rem (peelResidue Q p q) x) := by
  intro rem L R
  have hL : L.eval x = xor (x p) (xor (xorLin rem (Q.pair q) x) (Q.lin q)) := by
    simp only [L, AffineForm.eval, xorLin, ↓reduceIte, Bool.true_and]
    have hrem : xorLin rem (fun u => if u = p then true else Q.pair q u) x =
        xorLin rem (Q.pair q) x := by
      apply xorLin_eq_of_eq_on_mem
      intro u hu
      have hne : u ≠ p := fun h => hp_not_rem (h ▸ hu)
      simp [hne]
    rw [hrem]
    cases (x p) <;> cases (xorLin rem (Q.pair q) x) <;> cases (Q.lin q) <;> rfl
  have hR : R.eval x = xor (x q) (xor (xorLin rem (Q.pair p) x) (Q.lin p)) := by
    simp only [R, AffineForm.eval, xorLin, ↓reduceIte, Bool.true_and]
    have hrem : xorLin rem (fun u => if u = q then true else Q.pair p u) x =
        xorLin rem (Q.pair p) x := by
      apply xorLin_eq_of_eq_on_mem
      intro u hu
      have hne : u ≠ q := fun h => hq_not_rem (h ▸ hu)
      simp [hne]
    rw [hrem]
    cases (x q) <;> cases (xorLin rem (Q.pair p) x) <;> cases (Q.lin p) <;> rfl
  have hQuad_lhs : evalQuad (p :: (pre ++ q :: post)) Q x =
      xor (xor (x p && x q)
               (xor (x p && xor (xorLin rem (Q.pair p) x) (Q.lin p))
                    (x q && xor (xorLin rem (Q.pair q) x) (Q.lin q))))
          (evalQuad rem Q x) := by
    simp only [evalQuad, evalPairs, xorLin]
    rw [xorLin_append_extract pre post q (Q.pair p) x]
    rw [hpq, Bool.true_and]
    rw [evalPairs_extract pre post q Q.pair hsym x]
    rw [xorLin_append_extract pre post q Q.lin x]
    change xor (xor (x p && xor (x q) (xorLin rem (Q.pair p) x))
                    (xor (x q && xorLin rem (Q.pair q) x) (evalPairs rem Q.pair x)))
               (xor (xor (Q.lin p && x p) (xor (Q.lin q && x q) (xorLin rem Q.lin x))) Q.const) =
           xor (xor (x p && x q)
                    (xor (x p && xor (xorLin rem (Q.pair p) x) (Q.lin p))
                         (x q && xor (xorLin rem (Q.pair q) x) (Q.lin q))))
               (xor (evalPairs rem Q.pair x) (xor (xorLin rem Q.lin x) Q.const))
    generalize x p = xp
    generalize x q = xq
    generalize xorLin rem (Q.pair p) x = A
    generalize xorLin rem (Q.pair q) x = B
    generalize Q.lin p = cA
    generalize Q.lin q = cB
    generalize evalPairs rem Q.pair x = EP
    generalize xorLin rem Q.lin x = LN
    generalize Q.const = C
    cases xp <;> cases xq <;> cases A <;> cases B <;> cases cA <;> cases cB <;> cases EP <;> cases LN <;> cases C <;> rfl
  have hQuad_res : evalQuad rem (peelResidue Q p q) x =
      xor (evalQuad rem Q x)
          ((xor (xorLin rem (Q.pair p) x) (Q.lin p)) &&
           (xor (xorLin rem (Q.pair q) x) (Q.lin q))) := by
    simp only [evalQuad, peelResidue]
    rw [evalPairs_xor, xorLin_xor, xorLin_xor, xorLin_xor, xorLin_const_and, xorLin_const_and]
    have hAB := xorLin_and_xorLin rem (Q.pair p) (Q.pair q) x
    generalize xorLin rem (Q.pair p) x = A at hAB ⊢
    generalize xorLin rem (Q.pair q) x = B at hAB ⊢
    generalize evalPairs rem (fun u v => xor (Q.pair p u && Q.pair q v) (Q.pair q u && Q.pair p v)) x = PAB at hAB ⊢
    generalize xorLin rem (fun u => Q.pair p u && Q.pair q u) x = LAB at hAB ⊢
    generalize evalPairs rem Q.pair x = EP
    generalize xorLin rem Q.lin x = LN
    generalize Q.lin p = cA
    generalize Q.lin q = cB
    generalize Q.const = C
    cases A <;> cases B <;> cases PAB <;> cases LAB <;> cases EP <;> cases LN <;> cases cA <;> cases cB <;> cases C <;> simp_all
  rw [hQuad_lhs, hL, hR, hQuad_res]
  have hpeel := symplectic_peel_identity (x p) (x q)
    (xor (xorLin rem (Q.pair p) x) (Q.lin p))
    (xor (xorLin rem (Q.pair q) x) (Q.lin q))
  rw [hpeel]
  generalize ((xor (x p) (xor (xorLin rem (Q.pair q) x) (Q.lin q))) &&
              (xor (x q) (xor (xorLin rem (Q.pair p) x) (Q.lin p)))) = LR
  generalize ((xor (xorLin rem (Q.pair p) x) (Q.lin p)) &&
              (xor (xorLin rem (Q.pair q) x) (Q.lin q))) = AB
  generalize evalQuad rem Q x = EQ
  cases LR <;> cases AB <;> cases EQ <;> rfl

/-- Pairwise distinctness predicate on a variable list. -/
def NoDup : List Nat → Prop
  | [] => True
  | v :: rest => v ∉ rest ∧ NoDup rest

theorem noDup_remove_middle (pre post : List Nat) (q : Nat)
    (hnd : NoDup (pre ++ q :: post)) :
    q ∉ pre ++ post ∧ NoDup (pre ++ post) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, NoDup] at hnd ⊢
    exact hnd
  | cons u pre' ih =>
    simp only [List.cons_append, NoDup] at hnd ⊢
    rcases ih hnd.2 with ⟨hq_not, hnd'⟩
    have hu_ne_q : u ≠ q := by
      intro heq
      subst heq
      apply hnd.1
      exact List.mem_append_right pre' (List.Mem.head post)
    have hu_not : u ∉ pre' ++ post := by
      intro hmem
      apply hnd.1
      rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.Mem.tail q h2)
    constructor
    · intro hmem
      cases hmem with
      | head => exact hu_ne_q rfl
      | tail _ h => exact hq_not h
    · exact ⟨hu_not, hnd'⟩

/-- **Constructive Dickson's Theorem over F_2 (for arbitrary `fuel >= vs.length`):**
    For EVERY list of distinct variables `vs`, EVERY symmetric quadratic polynomial `Q`,
    and EVERY Boolean assignment `x`:
      `evalQuad vs Q x = evalDicksonExact (dicksonExactAux fuel vs Q) x`. -/
theorem evalQuad_eq_evalDicksonAux (fuel : Nat) (vs : List Nat) (Q : QuadForm)
    (hlen : vs.length ≤ fuel) (hnd : NoDup vs) (hsym : Q.isSym) (x : Nat → Bool) :
    evalQuad vs Q x = evalDicksonExact (dicksonExactAux fuel vs Q) x := by
  induction fuel generalizing vs Q with
  | zero =>
    cases vs with
    | nil =>
      simp [evalQuad, evalPairs, xorLin, evalDicksonExact, dicksonExactAux, evalDicksonPairs, LinearTerms.eval, LinearTerms.eval.go]
    | cons _ _ =>
      simp at hlen
  | succ f ih =>
    cases vs with
    | nil =>
      simp [evalQuad, evalPairs, xorLin, evalDicksonExact, dicksonExactAux, evalDicksonPairs, LinearTerms.eval, LinearTerms.eval.go]
    | cons p rest =>
      simp only [dicksonExactAux]
      cases hsp : splitFirst (Q.pair p) rest with
      | none =>
        have hzero := splitFirst_none_iff (Q.pair p) rest hsp
        have hlin0 : xorLin rest (Q.pair p) x = false := xorLin_false rest (Q.pair p) x hzero
        have hlen' : rest.length ≤ f := by simp at hlen; omega
        have hih := ih rest Q hlen' hnd.2 hsym
        simp only [evalQuad, evalPairs, xorLin, hlin0, Bool.and_false, false_xor_b]
        simp only [evalDicksonExact, LinearTerms.eval, LinearTerms.eval.go] at hih ⊢
        have hpull : ∀ a b c d : Bool,
            xor a (xor (xor b c) d) = xor b (xor a (xor c d)) := by
          intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
        rw [hpull, hpull]
        exact congrArg (xor (Q.lin p && x p)) hih
      | some res =>
        rcases res with ⟨pre, q, post⟩
        rcases splitFirst_some_spec (Q.pair p) rest pre post q hsp with ⟨hrest, hpq⟩
        subst hrest
        rcases noDup_remove_middle pre post q hnd.2 with ⟨hq_not, hnd_rem⟩
        have hp_not_rem : p ∉ pre ++ post := by
          intro hmem
          apply hnd.1
          rcases List.mem_append.mp hmem with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.Mem.tail q h2)
        have hstep := evalQuad_peel_step p q pre post Q hsym hpq hp_not_rem hq_not x
        have hlen_rem : (pre ++ post).length ≤ f := by
          simp only [List.length_cons, List.length_append] at hlen ⊢
          omega
        have hih := ih (pre ++ post) (peelResidue Q p q) hlen_rem hnd_rem (peelResidue_isSym Q hsym p q)
        dsimp only [evalDicksonExact, evalDicksonPairs] at hih ⊢
        rw [hstep, hih]
        generalize (({ vars := p :: (pre ++ post), coeff := fun u => if u = p then true else Q.pair q u, const := Q.lin q } : AffineForm).eval x &&
                    ({ vars := q :: (pre ++ post), coeff := fun u => if u = q then true else Q.pair p u, const := Q.lin p } : AffineForm).eval x) = LR
        generalize evalDicksonPairs (dicksonExactAux f (pre ++ post) (peelResidue Q p q)).pairs x = DP
        generalize (dicksonExactAux f (pre ++ post) (peelResidue Q p q)).linPart.eval x = LP
        cases LR <;> cases DP <;> cases LP <;> rfl

/-- **Main Constructive Dickson Normal Form Theorem:**
    Every symmetric quadratic form `Q` on `vs` equals `dicksonExact vs Q` identically on all `x`. -/
theorem evalQuad_eq_evalDickson (vs : List Nat) (Q : QuadForm)
    (hnd : NoDup vs) (hsym : Q.isSym) (x : Nat → Bool) :
    evalQuad vs Q x = evalDicksonExact (dicksonExact vs Q) x :=
  evalQuad_eq_evalDicksonAux vs.length vs Q (Nat.le_refl _) hnd hsym x

/-- **Universal Symplectic Rank Bound (`2 * r <= n`):**
    The Dickson rank (number of AND gates) produced by `dicksonExact vs Q` is ALWAYS
    at most `floor(vs.length / 2)` — even if `Q` had all `n*(n-1)/2` quadratic monomials! -/
theorem dicksonExactAux_rank_le_half (fuel : Nat) (vs : List Nat) (Q : QuadForm) :
    2 * (dicksonExactAux fuel vs Q).pairs.length ≤ vs.length := by
  induction fuel generalizing vs Q with
  | zero =>
    simp [dicksonExactAux]
  | succ f ih =>
    cases vs with
    | nil =>
      simp [dicksonExactAux]
    | cons p rest =>
      simp only [dicksonExactAux]
      cases hsp : splitFirst (Q.pair p) rest with
      | none =>
        have h := ih rest Q
        simp only [List.length_cons]
        omega
      | some res =>
        rcases res with ⟨pre, q, post⟩
        have hspec := (splitFirst_some_spec (Q.pair p) rest pre post q hsp).1
        have h := ih (pre ++ post) (peelResidue Q p q)
        simp only [List.length_cons, List.length_append] at h ⊢
        have hlen : rest.length = pre.length + 1 + post.length := by
          rw [hspec]
          simp [List.length_append]
          omega
        omega

theorem dicksonExact_rank_le_half (vs : List Nat) (Q : QuadForm) :
    2 * (dicksonExact vs Q).pairs.length ≤ vs.length :=
  dicksonExactAux_rank_le_half vs.length vs Q

/-! ## Section 6: Exact model-counting theorem for rank-`r` Dickson normal forms -/

/-- Exact number of assignments `(u_1, v_1, ..., u_r, v_r) in {0,1}^{2r}` making
    `XOR_{t=1}^r (u_t && v_t) = tgt`:
      - `r = 0`: `1` if `tgt = false`, `0` if `tgt = true`
      - `r + 1`: `3` of the 4 choices of `(u, v)` have `u && v = false` (preserving `tgt`),
                 and `1` choice `(true, true)` flips `tgt` to `!tgt`! -/
def dicksonCount : Nat → Bool → Nat
  | 0,     false => 1
  | 0,     true  => 0
  | r + 1, tgt   => 3 * dicksonCount r tgt + dicksonCount r (!tgt)

/-- **Exact Dickson Solution-Count Identity:**
    For every rank `r >= 1`:
      - `#(D_r = true)  = 2^(r - 1) * (2^r - 1)`
      - `#(D_r = false) = 2^(r - 1) * (2^r + 1)`
      - `#(D_r = true) + #(D_r = false) = 2^(2 * r)`. -/
theorem dicksonCount_exact (r : Nat) :
    2 * dicksonCount r true + 2 ^ r = 4 ^ r ∧
    2 * dicksonCount r false = 4 ^ r + 2 ^ r := by
  induction r with
  | zero =>
    decide
  | succ k ih =>
    rcases ih with ⟨ht, hf⟩
    simp only [dicksonCount, Bool.not_true, Bool.not_false]
    have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ]; omega
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    omega

/-- Corollary: for every rank `r >= 1`, `D_r(u, v) = true` has STRICTLY fewer than half
    of the `4^r` assignments (`#(D_r = true) < 2^(2r - 1)`), with exact closed form
    `#(D_r = true) = 2^(r - 1) * (2^r - 1)`. -/
theorem dicksonCount_true_closed_form (r : Nat) (hr : r ≥ 1) :
    dicksonCount r true = 2 ^ (r - 1) * (2 ^ r - 1) ∧
    2 * dicksonCount r true < 4 ^ r := by
  have h := (dicksonCount_exact r).1
  have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    cases r with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      omega
  have h4pow : 4 ^ r = 2 ^ r * 2 ^ r := by
    clear h hpow hr
    induction r with
    | zero => rfl
    | succ k ih =>
      simp only [Nat.pow_succ, ih]
      calc 2 ^ k * 2 ^ k * 4
          = 2 ^ k * (2 ^ k * (2 * 2)) := by rw [Nat.mul_assoc]
        _ = 2 ^ k * ((2 ^ k * 2) * 2) := by rw [Nat.mul_assoc (2 ^ k) 2 2]
        _ = 2 ^ k * (2 * (2 ^ k * 2)) := by rw [Nat.mul_comm (2 ^ k * 2) 2]
        _ = 2 ^ k * 2 * (2 ^ k * 2) := by rw [← Nat.mul_assoc]
  have hpos : 2 ^ r ≥ 1 := Nat.pow_pos (by decide)
  have hmul : 2 * (2 ^ (r - 1) * (2 ^ r - 1)) + 2 ^ r = 4 ^ r := by
    rw [← Nat.mul_assoc, ← hpow, Nat.mul_sub_left_distrib, Nat.mul_one, ← h4pow]
    have hle : 2 ^ r ≤ 4 ^ r := by
      rw [h4pow]
      have : 2 ^ r * 1 ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_left (2 ^ r) hpos
      omega
    omega
  omega

end ConstructiveDicksonNormalFormSat
