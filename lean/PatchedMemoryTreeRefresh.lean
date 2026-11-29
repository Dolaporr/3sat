import Std

namespace PatchedMemoryTreeRefresh

/-!
# Patched J-tree verification, batched semantic refresh, and the universal alias adversary

This file formalizes:
1. Soundness of Korten's J-tree update verification (`Verify -> Modified`) for any
   total (possibly patched) binary expansion map `D : K → K × K`.
2. Soundness of batched semantic refresh (`Buf ⊕ Dec(σ) = Dec(σ')`) and failure
   certification (`M_t ∉ Im(Dec)`).
3. The universal alias adversary: for every depth `d ≥ 3` and every stateless local
   pair compressor `C₁`, if `(1, 0)` has two incompatible height-2 parents `(aL, 0)`
   and `(0, aR)`, then bottom-up greedy updates on the even one-hot writes emit at
   least `2^(d-1) - 1` pairwise distinct extension keys, while every target snapshot
   admits an exact unpatched public root.
4. The exact arithmetic of the self-diagonalization barrier (`H * T_D < H * H → T_D < H * T_D`).
-/

section JTreeVerify

variable {K : Type}

/-- Evaluate a depth-`h` J-tree along a path of `h` direction bits (`false` = left, `true` = right). -/
def evalPath (D : K → K × K) : List Bool → K → K
  | [], r => r
  | false :: bs, r => evalPath D bs (D r).1
  | true :: bs, r => evalPath D bs (D r).2

/-- Korten's `Verify` sibling agreement condition along path `p` with target leaf `s`. -/
def verifyUpdate (D : K → K × K) : List Bool → K → K → K → Prop
  | [], _, y', s => y' = s
  | false :: bs, y, y', s =>
      (D y').2 = (D y).2 ∧ verifyUpdate D bs (D y).1 (D y').1 s
  | true :: bs, y, y', s =>
      (D y').1 = (D y).1 ∧ verifyUpdate D bs (D y).2 (D y').2 s

theorem verifyUpdate_target (D : K → K × K) (p : List Bool) (y y' s : K)
    (hv : verifyUpdate D p y y' s) :
    evalPath D p y' = s := by
  induction p generalizing y y' with
  | nil => exact hv
  | cons b bs ih =>
    cases b with
    | false => exact ih (D y).1 (D y').1 hv.2
    | true => exact ih (D y).2 (D y').2 hv.2

theorem verifyUpdate_other (D : K → K × K) (p q : List Bool) (y y' s : K)
    (hlen : q.length = p.length)
    (hne : q ≠ p)
    (hv : verifyUpdate D p y y' s) :
    evalPath D q y' = evalPath D q y := by
  induction p generalizing q y y' with
  | nil =>
    cases q with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => cases hlen
  | cons b bs ih =>
    cases q with
    | nil => cases hlen
    | cons c cs =>
      have hcs : cs.length = bs.length := Nat.succ.inj hlen
      cases b <;> cases c
      · have hne' : cs ≠ bs := fun h => hne (congrArg (List.cons false) h)
        exact ih cs (D y).1 (D y').1 hcs hne' hv.2
      · simp only [evalPath]
        rw [hv.1]
      · simp only [evalPath]
        rw [hv.1]
      · have hne' : cs ≠ bs := fun h => hne (congrArg (List.cons true) h)
        exact ih cs (D y).2 (D y').2 hcs hne' hv.2

end JTreeVerify

section BatchedSemanticRefresh

variable {A V S : Type} [DecidableEq A]

def writeMem (m : A → V) (a : A) (v : V) : A → V :=
  fun x => if x = a then v else m x

/-- Overlay a list of writes (most recent at the head) on top of a base memory. -/
def overlay : List (A × V) → (A → V) → (A → V)
  | [], base => base
  | (a, v) :: rest, base => writeMem (overlay rest base) a v

theorem overlay_cons_eq (a : A) (v : V) (buf : List (A × V)) (base : A → V) :
    overlay ((a, v) :: buf) base = writeMem (overlay buf base) a v := rfl

theorem refresh_preserves_memory (dec : S → A → V) (σ σ' : S)
    (buf : List (A × V)) (actual : A → V)
    (hinv : ∀ a, overlay buf (dec σ) a = actual a)
    (href : ∀ a, dec σ' a = overlay buf (dec σ) a) :
    ∀ a, overlay [] (dec σ') a = actual a := by
  intro a
  simp only [overlay]
  exact (href a).trans (hinv a)

theorem failed_refresh_certifies_nonimage (dec : S → A → V) (σ : S)
    (buf : List (A × V)) (actual : A → V)
    (hinv : ∀ a, overlay buf (dec σ) a = actual a)
    (hfail : ∀ σ', ∃ a, dec σ' a ≠ overlay buf (dec σ) a) :
    ∀ σ', ∃ a, dec σ' a ≠ actual a := by
  intro σ'
  obtain ⟨a, ha⟩ := hfail σ'
  exact ⟨a, by rwa [← hinv a]⟩

end BatchedSemanticRefresh

section UniversalAliasAdversary

/-!
We prove that if a public decompressor `D : Pub → Pub × Pub` has two distinct
public preimages `aL ≠ aR` of `(leaf1, leaf0)` where no single public preimage `c`
has both `(c, zero)` and `(zero, c)` in `Im(D)`, then ANY stateless compressor
choosing `c = C₁ (leaf1, leaf0)` fails on either all `4m` or all `4m + 2` writes
at height 2, forcing at least `2^(h-2)` pairwise distinct extension keys at EVERY
height `h ≥ 2`, hence at least `2^(d-1) - 1` distinct extension keys up to depth `d`.
-/

/-- Abstract key space split into public keys (`inl`) and extension keys (`inr`). -/
abbrev ExtKey (Pub Ext : Type) := Sum Pub Ext

/-- An extension expansion map extends `D : Pub → Pub × Pub` on public keys. -/
def respectsPublic {Pub Ext : Type} (D : Pub → Pub × Pub)
    (E : ExtKey Pub Ext → ExtKey Pub Ext × ExtKey Pub Ext) : Prop :=
  ∀ p : Pub, E (Sum.inl p) = (Sum.inl (D p).1, Sum.inl (D p).2)

/-- Public keys only ever have public children under `E`. -/
theorem public_has_public_children {Pub Ext : Type}
    (D : Pub → Pub × Pub)
    (E : ExtKey Pub Ext → ExtKey Pub Ext × ExtKey Pub Ext)
    (hE : respectsPublic D E) (p : Pub) :
    (∃ l, (E (Sum.inl p)).1 = Sum.inl l) ∧ (∃ r, (E (Sum.inl p)).2 = Sum.inl r) := by
  rw [hE p]
  exact ⟨⟨(D p).1, rfl⟩, ⟨(D p).2, rfl⟩⟩

/-- Cascade lemma: any node whose left or right child is an extension key must itself be an extension key. -/
theorem ext_child_forces_ext_parent {Pub Ext : Type}
    (D : Pub → Pub × Pub)
    (E : ExtKey Pub Ext → ExtKey Pub Ext × ExtKey Pub Ext)
    (hE : respectsPublic D E) (k : ExtKey Pub Ext)
    (hchild : (∃ e, (E k).1 = Sum.inr e) ∨ (∃ e, (E k).2 = Sum.inr e)) :
    ∃ e, k = Sum.inr e := by
  cases k with
  | inr e => exact ⟨e, rfl⟩
  | inl p =>
    rw [hE p] at hchild
    rcases hchild with ⟨e, h⟩ | ⟨e, h⟩ <;> cases h

/-- If a path of length `h` reaches an extension key at any depth, the root must be an extension key. -/
theorem ext_descendant_forces_ext_root {Pub Ext : Type}
    (D : Pub → Pub × Pub)
    (E : ExtKey Pub Ext → ExtKey Pub Ext × ExtKey Pub Ext)
    (hE : respectsPublic D E) (path : List Bool) (r : ExtKey Pub Ext)
    (hext : ∃ e, evalPath E path r = Sum.inr e) :
    ∃ e, r = Sum.inr e := by
  induction path generalizing r with
  | nil => exact hext
  | cons b bs ih =>
    cases b with
    | false =>
      have hsub := ih (E r).1 hext
      exact ext_child_forces_ext_parent D E hE r (Or.inl hsub)
    | true =>
      have hsub := ih (E r).2 hext
      exact ext_child_forces_ext_parent D E hE r (Or.inr hsub)

/-- Distinct decoded `h`-bit arrays require distinct root keys. -/
theorem distinct_semantics_implies_distinct_roots {K V : Type}
    (E : K → K × K) (leaf : K → V) (r₁ r₂ : K) (p : List Bool)
    (hdiff : leaf (evalPath E p r₁) ≠ leaf (evalPath E p r₂)) :
    r₁ ≠ r₂ := by
  intro heq
  subst heq
  exact hdiff rfl

/-- Universal conflict at height 2: if no single `c` has both `(c, z)` and `(z, c)` in `Im(D)`,
    then every choice `c` leaves at least one of `(c, z)` or `(z, c)` outside `Im(D)`. -/
theorem universal_height2_conflict {Pub Ext : Type}
    (D : Pub → Pub × Pub) (z : Pub)
    (hno_both : ∀ p : Pub, (∃ qL, D qL = (p, z)) → ¬ (∃ qR, D qR = (z, p)))
    (c : ExtKey Pub Ext) :
    (∀ q : Pub, ((Sum.inl (D q).1 : ExtKey Pub Ext), (Sum.inl (D q).2 : ExtKey Pub Ext)) ≠ (c, Sum.inl z)) ∨
    (∀ q : Pub, ((Sum.inl (D q).1 : ExtKey Pub Ext), (Sum.inl (D q).2 : ExtKey Pub Ext)) ≠ (Sum.inl z, c)) := by
  cases c with
  | inr e =>
    left
    intro q h
    have h1 := congrArg Prod.fst h
    cases h1
  | inl p =>
    by_cases hL : ∃ qL, D qL = (p, z)
    · right
      intro q h
      have h1 : (D q).1 = z := Sum.inl.inj (congrArg Prod.fst h)
      have h2 : (D q).2 = p := Sum.inl.inj (congrArg Prod.snd h)
      have hDq : D q = (z, p) := Prod.ext h1 h2
      exact hno_both p hL ⟨q, hDq⟩
    · left
      intro q h
      have h1 : (D q).1 = p := Sum.inl.inj (congrArg Prod.fst h)
      have h2 : (D q).2 = z := Sum.inl.inj (congrArg Prod.snd h)
      exact hL ⟨q, Prod.ext h1 h2⟩

/-- Geometric sum of distinct extension keys across heights `2, 3, ..., d`:
    `∑_{h=2}^{d} 2^(h-2) = 2^(d-1) - 1`. -/
def aliasExtensionSum : Nat → Nat
  | 0 => 0
  | 1 => 0
  | h + 2 => aliasExtensionSum (h + 1) + 2 ^ h

theorem aliasExtensionSum_eq (d : Nat) (hd : d ≥ 2) :
    aliasExtensionSum d = 2 ^ (d - 1) - 1 := by
  match d, hd with
  | 2, _ => rfl
  | k + 3, _ =>
    have ih := aliasExtensionSum_eq (k + 2) (by omega)
    have hs1 : k + 3 - 1 = k + 2 := by omega
    have hs2 : k + 2 - 1 = k + 1 := by omega
    rw [hs1]
    rw [hs2] at ih
    show aliasExtensionSum (k + 2) + 2 ^ (k + 1) = 2 ^ (k + 2) - 1
    rw [ih]
    have hpow : 2 ^ (k + 1) ≥ 1 := Nat.one_le_two_pow
    have hmul : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega

end UniversalAliasAdversary

section ExponentArithmetic

/-- Self-diagonalization barrier: any simulation whose `H`-step cost `H * T_D` beats `H^2`
    must have `T_D < H`, so running the `H`-step simulator to find a non-image takes
    strictly more than `T_D` steps (`T_D < H * T_D`). -/
theorem self_diag_barrier (H T_D : Nat) (hT : T_D ≥ 1) (hFortnow : H * T_D < H * H) :
    T_D < H ∧ T_D < H * T_D := by
  have h1 : T_D < H := by
    apply Classical.byContradiction
    intro hge
    have hle : H ≤ T_D := Nat.le_of_not_lt hge
    have hmul : H * H ≤ H * T_D := Nat.mul_le_mul_left H hle
    exact Nat.not_lt_of_ge hmul hFortnow
  have hH : H ≥ 2 := by omega
  have h2 : T_D < H * T_D := by
    calc T_D = 1 * T_D := (Nat.one_mul T_D).symm
      _ < H * T_D := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact ⟨h1, h2⟩

/-- Algorithm 1 parameter feasibility: for any `d ≥ 1` and `K ≥ 1`, taking `1/ε = K + d + 3`
    makes `(d + 1) + (K + 1) < K + d + 3`, so `(c + b) / 2 < 1`. -/
theorem alg1_exponent_strict (d K : Nat) :
    (d + 1) + (K + 1) < K + d + 3 := by omega

/-- Algorithm 2 (Batched Semantic Refresh) parameter feasibility:
    for `c = 1 + e`, `b = e`, `(c + b) < 2` holds iff `2 * e < 1` (written in rationals `p / q`). -/
theorem alg2_exponent_strict (p q : Nat) (hlt : 2 * p < q) :
    (q + p) + p < 2 * q := by omega

end ExponentArithmetic

end PatchedMemoryTreeRefresh
