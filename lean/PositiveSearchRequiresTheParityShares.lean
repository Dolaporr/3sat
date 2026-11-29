import Std

namespace PositiveSearchRequiresTheParityShares

def parity {I} (x : I → Bool) : List I → Bool
  | [] => false
  | i :: is => x i ^^ parity x is

theorem parityAgree {I} (x y : I → Bool) (L : List I) (eq : ∀i∈L,x i=y i) :
    parity x L=parity y L := by
  induction L with
  | nil => rfl
  | cons i is ih =>
    simp only [parity]; rw [eq i (by simp),ih (fun j h => eq j (by simp [h]))]

def toggle {I} [DecidableEq I] (x : I → Bool) (j : I) (i : I) : Bool :=
  if i=j then !(x i) else x i

theorem oneFlip {I} [DecidableEq I] (L : List I) (x : I → Bool) (j : I)
    (nd : L.Nodup) (mem : j∈L) : parity (toggle x j) L= !(parity x L) := by
  induction L with
  | nil => simp at mem
  | cons i is ih =>
    obtain ⟨away,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | inside
    · have same := parityAgree (toggle x j) x is (fun a ha => by
        have h : a≠j := fun e => away (e ▸ ha)
        simp [toggle,h])
      simp only [parity]; rw [same]; simp [toggle]
    · have ne : i≠j := fun e => away (e ▸ inside)
      simp only [parity]; rw [ih tail inside]; simp [toggle,ne]

theorem twoFlips {I} [DecidableEq I] (L : List I) (x : I → Bool) (a b : I)
    (nd : L.Nodup) (ha : a∈L) (hb : b∈L) : parity (toggle (toggle x a) b) L=parity x L := by
  rw [oneFlip L _ b nd hb,oneFlip L x a nd ha,Bool.not_not]

inductive Tree (Cmd Output : Type) where
  | done (v : Output)
  | step (c : Cmd) (yes no : Tree Cmd Output)

def run {C V} : Tree C V → (C → Bool) → V
  | .done v,_ => v
  | .step c y n,o => if o c then run y o else run n o

def path {C V} : Tree C V → (C → Bool) → List C
  | .done _,_ => []
  | .step c y n,o => c :: (if o c then path y o else path n o)

theorem sameOutput {C V} (t : Tree C V) (o r : C → Bool)
    (same : ∀c∈path t o,o c=r c) : run t o=run t r := by
  induction t with
  | done _ => rfl
  | step c y n hy hn =>
    have e := same c (by simp [path])
    cases h : o c
    · have v : r c=false := e.symm.trans h
      simp only [run,h,v,Bool.false_eq_true,if_false]
      exact hn (fun a ha => same a (by simp [path,h,ha]))
    · have v : r c=true := e.symm.trans h
      simp only [run,h,v,if_true]
      exact hy (fun a ha => same a (by simp [path,h,ha]))

inductive Cmd (I Q : Type) where
  | read (i : I)
  | ask (q : Q)

def signature {G I} (blocks : G → List I) (x : I → Bool) (g : G) := parity x (blocks g)

def answers {I G Q : Type} (blocks : G → List I) (cofactor : (G → Bool) → Q → Bool)
    (x : I → Bool) : Cmd I Q → Bool
  | .read i => x i
  | .ask q => cofactor (signature blocks x) q

/-- The query alphabet and cofactor computation are unrestricted functions of all group parities.
    Even knowing the original complete witness as a constant cannot distinguish two missing shares. -/
theorem noTwoMissing {I G Q : Type} [DecidableEq I] (blocks : G → List I)
    (separate : ∀ g h i, i∈blocks g → i∈blocks h → g=h)
    (nd : ∀g,(blocks g).Nodup) (cofactor : (G → Bool) → Q → Bool)
    (x : I → Bool) (t : Tree (Cmd I Q) (I → Bool))
    (correct : ∀y, signature blocks y=signature blocks x → run t (answers blocks cofactor y)=y)
    (g : G) (a b : I) (ha : a∈blocks g) (hb : b∈blocks g) (ne : a≠b) :
    Cmd.read a∈path t (answers blocks cofactor x) ∨ Cmd.read b∈path t (answers blocks cofactor x) := by
  classical
  apply Classical.byContradiction
  intro missing
  let y := toggle (toggle x a) b
  have sameSignature : signature blocks y=signature blocks x := by
    funext h
    by_cases eq : g=h
    · subst h; exact twoFlips (blocks g) x a b (nd g) ha hb
    · apply parityAgree
      intro i hi
      have na : i≠a := fun e => eq (separate g h a ha (e ▸ hi))
      have nb : i≠b := fun e => eq (separate g h b hb (e ▸ hi))
      simp [y,toggle,na,nb]
  have trace : run t (answers blocks cofactor x)=run t (answers blocks cofactor y) := by
    apply sameOutput; intro c cp
    cases c with
    | ask q => simp [answers,sameSignature]
    | read i =>
      have na : i≠a := fun e => missing (Or.inl (e ▸ cp))
      have nb : i≠b := fun e => missing (Or.inr (e ▸ cp))
      simp [answers,y,toggle,na,nb]
  rw [correct x rfl,correct y sameSignature] at trace
  have bit := congrFun trace a
  simp [y,toggle,ne] at bit

end PositiveSearchRequiresTheParityShares
