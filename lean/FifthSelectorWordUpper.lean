import Std.Tactic.BVDecide

namespace FifthSelectorWordUpper

abbrev W := BitVec 5

/-- The last bit is either a negative-unit selector or a selector enabling
an extra disjunct. The two meanings use opposite physical bits on the old slice. -/
inductive Flag where
  | negativeUnit
  | enableDisjunct

structure File where
  p : W
  q : W
  m : W
  n : W
  z : Bool

def bitWord (z : Bool) : W := if z then 1 else 0

def freeFlag : Flag → Bool → Bool
  | .negativeUnit, z => !z
  | .enableDisjunct, z => z

def fits (kind : Flag) (f : File) : Prop :=
  f.p &&& f.m = 0 ∧ f.q &&& f.n = 0 ∧
  (f.m ≠ 31 ∨ f.n ≠ 31 ∨ freeFlag kind f.z = true)

/-- `u` may satisfy the fixed final disjunction exactly when the new variable
is free, or equivalently when its extra disjunct has been enabled. -/
def hasModel (kind : Flag) (f : File) : Prop :=
  ∃ (x y : W) (u : Bool), f.p &&& x = f.p ∧ f.q &&& y = f.q ∧
    f.m &&& x = 0 ∧ f.n &&& y = 0 ∧ (u = false ∨ freeFlag kind f.z = true) ∧
    (x ≠ 0 ∨ y ≠ 0 ∨ u = true)

theorem semantic (kind : Flag) (f : File) : hasModel kind f ↔ fits kind f := by
  rcases f with ⟨p,q,m,n,z⟩
  constructor
  · rintro ⟨x,y,u,hp,hq,hm,hn,hu,hs⟩
    cases kind <;> cases z <;> cases u <;> simp_all [fits, freeFlag] <;> bv_decide
  · intro h
    refine ⟨~~~m, ~~~n, freeFlag kind z, ?_⟩
    cases kind <;> cases z <;> simp_all [fits, freeFlag] <;> bv_decide

/-- The same instruction is used for literal and register-indirect loads. -/
inductive Code where
  | halt (v : Bool)
  | load (address : W) (next : W → Code)
  | band (a b : W) (next : W → Code)
  | eq (a b : W) (yes no : Code)
  | ult (a b : W) (yes no : Code)

def memory (f : File) (a : W) : W :=
  if a = 0 then f.p else if a = 1 then f.q else if a = 2 then f.m else
  if a = 3 then f.n else if a = 4 then bitWord f.z else 0

def run (f : File) : Code → Bool × Nat
  | .halt v => (v,0)
  | .load a k => let r := run f (k (memory f a)); (r.1,r.2+1)
  | .band a b k => let r := run f (k (a &&& b)); (r.1,r.2+1)
  | .eq a b yes no => let r := if a=b then run f yes else run f no; (r.1,r.2+1)
  | .ult a b yes no => let r := if a<b then run f yes else run f no; (r.1,r.2+1)

def disjoint (a b : W) : Code :=
  .band a b fun r => .eq r 0 (.halt true) (.halt false)

def lastThree : Flag → Code
  | .negativeUnit => .load 4 fun z => .load z fun x => .eq x z (.halt true) (.halt false)
  | .enableDisjunct => .load 0 fun p => .load 4 fun z => .ult p z (.halt true) (.halt false)

/-- This is a single fixed-label instruction tree at each meaning of `kind`.
No instruction labels are chosen from a loaded word except by a charged comparison. -/
def program (kind : Flag) : Code := .load 3 fun n =>
  .eq n 31
    (.load 1 fun q => .eq q 0
      (.load 2 fun m => .eq m 31 (lastThree kind) (.load 0 fun p => disjoint p m))
      (.halt false))
    (.load 1 fun q => .band q n fun v => .eq v 0
      (.load 0 fun p => .load 2 fun m => disjoint p m) (.halt false))

private theorem runSpec (kind : Flag) (f : File) :
    ((run f (program kind)).1 = true ↔ fits kind f) ∧ (run f (program kind)).2 ≤ 9 := by
  rcases f with ⟨p,q,m,n,z⟩
  by_cases hn : n = 31 <;> by_cases hq : q = 0 <;>
    by_cases hm : m = 31 <;> by_cases hqn : q &&& n = 0 <;>
    by_cases hpm : p &&& m = 0 <;> cases z <;> cases kind <;>
    simp_all [program, lastThree, disjoint, run, memory, bitWord, fits, freeFlag] <;>
    first | bv_decide | (split <;> simp_all <;> bv_decide)

theorem correct_and_bounded (kind : Flag) (f : File) :
    ((run f (program kind)).1 = true ↔ hasModel kind f) ∧ (run f (program kind)).2 ≤ 9 :=
  ⟨(runSpec kind f).1.trans (semantic kind f).symm, (runSpec kind f).2⟩

theorem attained (kind : Flag) : run ⟨4,4,11,11,false⟩ (program kind) = (true,9) := by
  cases kind <;> decide

/-- A finite chain of worst-case optima cannot increase at every successor
between these two endpoint clocks. -/
theorem no_strict_chain (T : Nat → Nat) (left : T 16 = 9) (right : T 21 ≤ 9) :
    ∃ n, 16 ≤ n ∧ n < 21 ∧ T (n+1) ≤ T n := by
  apply Classical.byContradiction
  intro h
  have rise (n : Nat) (lo : 16 ≤ n) (hi : n < 21) : T n < T (n+1) := by
    by_cases hr : T n < T (n+1)
    · exact hr
    · exact (h ⟨n, lo, hi, by omega⟩).elim
  have a : T 16 < T 17 := rise 16 (by decide) (by decide)
  have b : T 17 < T 18 := rise 17 (by decide) (by decide)
  have c : T 18 < T 19 := rise 18 (by decide) (by decide)
  have d : T 19 < T 20 := rise 19 (by decide) (by decide)
  have e : T 20 < T 21 := rise 20 (by decide) (by decide)
  omega

end FifthSelectorWordUpper

#print axioms FifthSelectorWordUpper.correct_and_bounded
#print axioms FifthSelectorWordUpper.no_strict_chain


namespace FiveOriginalWordsOnTheExceptionalCube

abbrev W := BitVec 5
abbrev Address := Fin 5

/-- Bits zero through four select the two possible values of P,Q,M,N,z. -/
def file (x : W) : FifthSelectorWordUpper.File :=
  ⟨if x.getLsbD 0 then 1 else 0, if x.getLsbD 1 then 1 else 0,
   if x.getLsbD 2 then 31 else 30, if x.getLsbD 3 then 31 else 30, x.getLsbD 4⟩

/-- At a given original address the actual native word is one of two public
    values, and its low bit is precisely the corresponding cube coordinate. -/
theorem physical_read : ∀ (x : W) (i : Address),
    FifthSelectorWordUpper.memory (file x) (BitVec.ofNat 5 i.val) =
      (if i.val = 2 ∨ i.val = 3 then 30 else 0) + (if x.getLsbD i then 1 else 0) := by
  decide

def verdict (x : W) : Bool :=
  !(x.getLsbD 0 && x.getLsbD 2) && !(x.getLsbD 1 && x.getLsbD 3) &&
    !(x.getLsbD 2 && x.getLsbD 3 && x.getLsbD 4)

theorem semantic (x : W) :
    verdict x = true ↔ FifthSelectorWordUpper.hasModel .negativeUnit (file x) := by
  rw [FifthSelectorWordUpper.semantic]
  simp [verdict, file, FifthSelectorWordUpper.fits, FifthSelectorWordUpper.freeFlag]
  bv_decide

def rows : List W := (List.finRange 32).map BitVec.ofFin

def compatible (ones zeros x : W) : Bool := (x &&& ones == ones) && (x &&& zeros == 0)

def countVerdict (want : Bool) (ones zeros : W) : Nat :=
  (rows.filter fun x => compatible ones zeros x && (verdict x == want)).length

def add (mask : W) (i : Address) : W := mask ||| (1 <<< i.val)

theorem seventeen : countVerdict true 0 0 = 17 := by decide

theorem fifteen : countVerdict false 0 0 = 15 := by decide

inductive Tree where
  | leaf (answer : Bool)
  | read (address : Address) (whenOne whenZero : Tree)

def Tree.run : Tree → W → Bool
  | .leaf v, _ => v
  | .read i t e, x => if x.getLsbD i then t.run x else e.run x

/-- The terminal union records all distinct observed addresses, including the
    observations supplied at entry. Repeated reads set the same bit. -/
def Tree.observed : Tree → W → W → W → W
  | .leaf _, _, ones, zeros => ones ||| zeros
  | .read i t e, x, ones, zeros =>
    if x.getLsbD i then t.observed x (add ones i) zeros
    else e.observed x ones (add zeros i)

private theorem split_odd : ∀ (want : Bool) (a b : W) (i : Address),
    countVerdict want a b % 2 = 1 →
      countVerdict want (add a i) b % 2 = 1 ∨ countVerdict want a (add b i) % 2 = 1 := by
  native_decide

private theorem hit_one : ∀ (a b x : W) (i : Address),
    compatible (add a i) b x = true → compatible a b x = true ∧ x.getLsbD i = true := by
  native_decide

private theorem hit_zero : ∀ (a b x : W) (i : Address),
    compatible a (add b i) x = true → compatible a b x = true ∧ x.getLsbD i = false := by
  native_decide

private theorem odd_leaf : ∀ (want : Bool) (a b : W) (v : Bool),
    (∀ x, compatible a b x = true → v = verdict x) →
    countVerdict want a b % 2 = 1 →
    ∃ x, compatible a b x = true ∧ verdict x = want ∧ a ||| b = 31 := by
  native_decide

private theorem descend (rule : W → Bool → Prop) (target : W → Prop) (good : W → W → Prop)
    (branch : ∀ a b i, good a b → good (add a i) b ∨ good a (add b i))
    (finish : ∀ a b v, (∀ x, compatible a b x = true → rule x v) → good a b →
      ∃ x, compatible a b x = true ∧ target x ∧ a ||| b = 31)
    (tree : Tree) (a b : W)
    (correct : ∀ x, compatible a b x = true → rule x (tree.run x)) (hg : good a b) :
    ∃ x, compatible a b x = true ∧ target x ∧ tree.observed x a b = 31 := by
  induction tree generalizing a b with
  | leaf v => exact finish a b v correct hg
  | read i t e ht he =>
    rcases branch a b i hg with left | right
    · have c x (hx : compatible (add a i) b x = true) : rule x (t.run x) := by
        obtain ⟨old, one⟩ := hit_one a b x i hx
        simpa [Tree.run, one] using correct x old
      obtain ⟨x,hx,hy,full⟩ := ht (add a i) b c left
      obtain ⟨old, one⟩ := hit_one a b x i hx
      exact ⟨x,old,hy,by simpa [Tree.observed, one] using full⟩
    · have c x (hx : compatible a (add b i) x = true) : rule x (e.run x) := by
        obtain ⟨old, zero⟩ := hit_zero a b x i hx
        simpa only [Tree.run, zero, Bool.false_eq_true, if_false] using correct x old
      obtain ⟨x,hx,hy,full⟩ := he a (add b i) c right
      obtain ⟨old, zero⟩ := hit_zero a b x i hx
      exact ⟨x,old,hy,by simpa only [Tree.observed, zero, Bool.false_eq_true, if_false] using full⟩

theorem all_five_of_either_verdict (want : Bool) (tree : Tree)
    (correct : ∀ x, tree.run x = true ↔ FifthSelectorWordUpper.hasModel .negativeUnit (file x)) :
    ∃ x, verdict x = want ∧ tree.observed x 0 0 = 31 := by
  have c (x : W) (_ : compatible 0 0 x = true) : tree.run x = verdict x := by
    have h := (correct x).trans (semantic x).symm
    cases a : tree.run x <;> cases b : verdict x <;> simp_all
  have odd : countVerdict want 0 0 % 2 = 1 := by
    cases want <;> first | rw [fifteen] | rw [seventeen]
  obtain ⟨x,_,value,all⟩ := descend (fun x v => v = verdict x) (fun x => verdict x = want)
    (fun a b => countVerdict want a b % 2 = 1) (split_odd want) (odd_leaf want) tree 0 0 c odd
  exact ⟨x,value,all⟩

theorem all_five_on_an_accepting_path (tree : Tree)
    (correct : ∀ x, tree.run x = true ↔ FifthSelectorWordUpper.hasModel .negativeUnit (file x)) :
    ∃ x, FifthSelectorWordUpper.hasModel .negativeUnit (file x) ∧
      tree.observed x 0 0 = 31 := by
  obtain ⟨x,yes,all⟩ := all_five_of_either_verdict true tree correct
  exact ⟨x,(semantic x).mp yes,all⟩

/-- In the neighboring cube, bits 0 and 1 switch the corresponding positive
    mask from 0 to 31. The other three words retain their first-cube encodings. -/
def neighborFile (x : W) : FifthSelectorWordUpper.File :=
  {file x with p := if x.getLsbD 0 then 31 else 0, q := if x.getLsbD 1 then 31 else 0}

def neighborVerdict (x : W) : Bool :=
  !(x.getLsbD 0 || x.getLsbD 1 || (x.getLsbD 2 && x.getLsbD 3 && x.getLsbD 4))

theorem neighbor_semantic (x : W) :
    neighborVerdict x = true ↔ FifthSelectorWordUpper.hasModel .negativeUnit (neighborFile x) := by
  rw [FifthSelectorWordUpper.semantic]
  simp [neighborVerdict, neighborFile, file, FifthSelectorWordUpper.fits,
    FifthSelectorWordUpper.freeFlag]
  bv_decide

/-- The center is 28. Its three one-word changes set M to 30, N to 30, or z to 0. -/
def marked (x : W) : Bool := x == 24 || x == 20 || x == 12

private def neighborRule (x : W) (v : Bool) : Prop :=
  (marked x = true → v = true) ∧ (v = true → neighborVerdict x = true)

instance (x : W) (v : Bool) : Decidable (neighborRule x v) :=
  inferInstanceAs (Decidable ((_ → _) ∧ (_ → _)))

/-- Before the last new read among M,N,z, retain the center. At that read
    follow its positive neighbor and use the pivotal P,Q words to finish. -/
private def promising (a b : W) : Bool :=
  if ((a ||| b) &&& 28) == 28 then
    compatible a b 24 || compatible a b 20 || compatible a b 12
  else compatible a b 28

private theorem neighbor_split : ∀ (a b : W) (i : Address), promising a b = true →
    promising (add a i) b = true ∨ promising a (add b i) = true := by
  native_decide

private theorem neighbor_leaf : ∀ (a b : W) (v : Bool),
    (∀ x, compatible a b x = true → neighborRule x v) → promising a b = true →
    ∃ x, compatible a b x = true ∧ marked x = true ∧ a ||| b = 31 := by
  native_decide

theorem one_of_three_positive_neighbors (tree : Tree)
    (cover : ∀ x, marked x = true → tree.run x = true)
    (sound : ∀ x, tree.run x = true → FifthSelectorWordUpper.hasModel .negativeUnit (neighborFile x)) :
    ∃ x, marked x = true ∧ tree.run x = true ∧
      FifthSelectorWordUpper.hasModel .negativeUnit (neighborFile x) ∧ tree.observed x 0 0 = 31 := by
  have c (x : W) (_ : compatible 0 0 x = true) : neighborRule x (tree.run x) :=
    ⟨cover x,fun yes => (neighbor_semantic x).mpr (sound x yes)⟩
  obtain ⟨x,_,mark,all⟩ := descend neighborRule (fun x => marked x = true)
    (fun a b => promising a b = true) neighbor_split neighbor_leaf tree 0 0 c (by decide)
  exact ⟨x,mark,cover x mark,sound x (cover x mark),all⟩

#print axioms all_five_on_an_accepting_path
#print axioms one_of_three_positive_neighbors

end FiveOriginalWordsOnTheExceptionalCube
