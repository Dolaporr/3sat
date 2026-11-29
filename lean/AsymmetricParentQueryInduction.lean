import Std

namespace AsymmetricParentQueryInduction

inductive Tree (Q : Type) where
  | endAt (b : Bool)
  | ask (q : Q) (yes no : Tree Q)

def run {Q} : Tree Q → (Q → Bool) → Bool
  | .endAt b,_ => b
  | .ask q yes no,o => if o q then run yes o else run no o

def path {Q} : Tree Q → (Q → Bool) → List Q
  | .endAt _,_ => []
  | .ask q yes no,o => q :: (if o q then path yes o else path no o)

theorem agreesOnPath {Q} (t : Tree Q) (o r : Q → Bool)
    (onPath : ∀ q ∈ path t o, o q=r q) : run t o=run t r := by
  induction t with
  | endAt b => rfl
  | ask q y n hy hn =>
    have eq := onPath q (by simp [path])
    cases e : o q
    · have er : r q=false := eq.symm.trans e
      simp only [run,e,er,Bool.false_eq_true,if_false]
      exact hn (fun j h => onPath j (by simp [path,e,h]))
    · have er : r q=true := eq.symm.trans e
      simp only [run,e,er,if_true]
      exact hy (fun j h => onPath j (by simp [path,e,h]))

noncomputable def reply {A Q : Type} (query : Q → A → Prop) (set : A → Prop) (q : Q) : Bool := by
  classical
  exact decide (∃ x, set x ∧ query q x)

theorem replyYes {A Q : Type} (c : Q → A → Prop) (s : A → Prop) (q) :
    reply c s q=true ↔ ∃x, s x ∧ c q x := by
  classical
  simp [reply]

/-- Every member of R has a distinguishing NO query on the one maximal-negative path. -/
theorem negativeCover {A Q : Type} (q : Q → A → Prop) (bad : A → Prop)
    (t : Tree Q) (a : A)
    (miss : run t (reply q bad) = false)
    (accept : run t (reply q (fun x => bad x ∨ x=a))=true) :
    ∃ c ∈ path t (reply q bad), q c a ∧ ∀x, q c x → ¬bad x := by
  classical
  apply Classical.byContradiction
  intro h
  have same (c) (hc : c ∈ path t (reply q bad)) :
      reply q bad c=reply q (fun x => bad x ∨ x=a) c := by
    cases e : reply q bad c
    · cases f : reply q (fun x => bad x ∨ x=a) c
      · rfl
      · obtain ⟨x,hx,hit⟩ := (replyYes _ _ _).mp f
        have safe u (hu : q c u) (bu : bad u) : False := by
          have yes := (replyYes q bad c).mpr ⟨u,bu,hu⟩
          rw [e] at yes; contradiction
        rcases hx with hb | rfl
        · exact (safe x hit hb).elim
        · exact (h ⟨c,hc,hit,safe⟩).elim
    · obtain ⟨x,bx,hit⟩ := (replyYes _ _ _).mp e
      exact ((replyYes _ _ _).mpr ⟨x,Or.inl bx,hit⟩).symm
  have eq := agreesOnPath t _ _ same
  rw [miss,accept] at eq
  contradiction

abbrev Public (k : Nat) := Fin k × Bool → Bool
abbrev Pin (k : Nat) := Fin k × Bool → Option Bool

def extendsPin {k} (q : Pin k) (x : Public k) := ∀i b, q i=some b → x i=b
def active {k} (x : Public k) := ∀i : Fin k, x (i,false) = true ∨ x (i,true) = true
def minimal {k} (s : Fin (2^k)) : Public k := fun t => s.val.testBit t.1.val == t.2

theorem meetPreserves {k} {q : Pin k} {a b : Public k} (ha : extendsPin q a) (hb : extendsPin q b) :
    extendsPin q (fun i => a i && b i) := by
  intro i z hz; change (a i && b i) = z; rw [ha i z hz, hb i z hz]; cases z <;> rfl

theorem minimalUnique {k} (q : Pin k) (s t : Fin (2^k))
    (hs : extendsPin q (minimal s)) (ht : extendsPin q (minimal t)) (safe : ∀x, extendsPin q x → active x) :
    s=t := by
  have hp := safe _ (meetPreserves hs ht)
  have bits (i : Fin k) : s.val.testBit i.val = t.val.testBit i.val := by
    have h := hp i
    cases es : s.val.testBit i.val <;> cases et : t.val.testBit i.val <;> simp_all [minimal]
  have eq : BitVec.ofFin s = BitVec.ofFin t := by
    apply BitVec.eq_of_getElem_eq
    intro i hi; exact bits ⟨i,hi⟩
  exact congrArg BitVec.toFin eq

theorem noDupValues {A : Type} {n} (f : Fin n → A) (inj : ∀ i j, f i=f j → i=j) :
    (List.ofFn f).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.nodup_cons]; constructor
    · intro h; obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
      have e := congrArg Fin.val (inj _ _ hj); simp at e
    · exact ih (fun i => f i.succ) (fun i j eq => by
        apply Fin.ext; simpa using congrArg Fin.val (inj i.succ j.succ eq))

theorem countSubset {A : Type} [DecidableEq A] (a b : List A)
    (h : a.Nodup) (inc : ∀x∈a,x∈b) : a.length≤b.length := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    have inb := inc x (by simp)
    have l := ih (b.erase x) tail (fun y hy => (List.mem_erase_of_ne (by
        rintro rfl; exact fresh hy)).mpr (inc y (by simp [hy])))
    have positive := List.length_pos_of_mem inb
    rw [List.length_erase_of_mem inb] at l
    simp only [List.length_cons]; omega

theorem exponentialNegativePath {k} (t : Tree (Pin k))
    (no : run t (reply extendsPin (fun x => ¬active x))=false)
    (yes : ∀s : Fin (2^k), run t (reply extendsPin (fun x => ¬active x ∨ x=minimal s))=true) :
    2^k ≤ (path t (reply extendsPin (fun x => ¬active x))).length := by
  classical
  let get := fun s => negativeCover extendsPin (fun x : Public k => ¬active x) t (minimal s) no (yes s)
  let f : Fin (2^k) → Pin k := fun s => Classical.choose (get s)
  have spec s := Classical.choose_spec (get s)
  have inj (s u) (eq : f s=f u) : s=u := by
    apply minimalUnique (f s) s u (spec s).2.1
    · rw [eq]; exact (spec u).2.1
    · intro x h
      exact Classical.byContradiction ((spec s).2.2 x h)
  have h := countSubset (List.ofFn f) _ (noDupValues f inj) (fun x hx => by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx
    rw [←hi]; exact (spec i).1)
  simpa using h

theorem activatedSplit (edit p x y : Bool) :
    (((p != edit || x || false) && (true || x || y)) ||
     ((p != edit || x || true) && (false || x || y))) = (p != edit || x || y) := by
  cases edit <;> cases p <;> cases x <;> cases y <;> rfl

/-- The possible extra public restriction from one selection of up to two private clone literals. -/
inductive Restriction (I : Type) where
  | empty
  | full
  | literal (i : I) (value : Bool)

def admits {I} (x : I → Bool) : Restriction I → Prop
  | .empty => False
  | .full => True
  | .literal i b => x i = b

/-- If pairs of demands form a rectangle, the whole disjunction still gives at most one literal. -/
theorem rectangleLeak {A B I : Type} (l : A → Option I) (r : B → Option I)
    (eff : A → B → Restriction I)
    (demand : ∀a b i z, eff a b = .literal i z → l a = some i ∧ r b = some i)
    (cross : ∀a b i j, l a = some i → r b = some j → i ≠ j → eff a b = .full) :
    ∃g : Restriction I, ∀x, (∃a b, admits x (eff a b)) ↔ admits x g := by
  classical
  by_cases all : ∃a b, eff a b = .full
  · obtain ⟨a,b,h⟩ := all
    exact ⟨.full, fun _ => ⟨fun _ => True.intro, fun _ => ⟨a,b,by simp [h,admits]⟩⟩⟩
  by_cases someDemand : ∃a b i z, eff a b = .literal i z
  · obtain ⟨a,b,i,z,h⟩ := someDemand
    have fixed c d j v (e : eff c d = .literal j v) : j=i := by
      apply Classical.byContradiction
      intro ne
      exact all ⟨a,d,cross a d i j (demand a b i z h).1 (demand c d j v e).2 (Ne.symm ne)⟩
    by_cases opposite : ∃c d, eff c d = .literal i (!z)
    · obtain ⟨c,d,e⟩ := opposite
      refine ⟨.full, fun x => ⟨fun _ => True.intro, fun _ => ?_⟩⟩
      by_cases same : x i=z
      · exact ⟨a,b,by simpa [h,admits] using same⟩
      · exact ⟨c,d,by rw [e]; change x i = !z; cases z <;> cases val : x i <;> simp_all⟩
    · refine ⟨.literal i z, fun x => ⟨?_, fun pass => ⟨a,b,by simpa [h] using pass⟩⟩⟩
      rintro ⟨c,d,ok⟩
      cases e : eff c d with
      | empty => simp [e,admits] at ok
      | full => exact (all ⟨c,d,e⟩).elim
      | literal j v =>
        obtain rfl := fixed c d j v e
        have same : v=z := by
          cases v <;> cases z <;> first | rfl | exact (opposite ⟨c,d,e⟩).elim
        simpa [e,same] using ok
  · refine ⟨.empty, fun x => ⟨?_, fun h => h.elim⟩⟩
    rintro ⟨a,b,h⟩
    cases e : eff a b with
    | empty => simpa [e] using h
    | full => exact (all ⟨a,b,e⟩).elim
    | literal i z => exact (someDemand ⟨a,b,i,z,e⟩).elim

/-- One fresh label per clone inside a public block. Private blocks may be pooled
    here since they leak no public literal, but every clone has a distinct label. -/
abbrev Clone (I : Type) := Option I × Nat
abbrev Obligation (I : Type) := Clone I × Bool

def owner {I} (a : Obligation I) := a.1.1

noncomputable def clonePair {I : Type} (a b : Obligation I) : Restriction I := by
  classical
  exact if a.1=b.1 then (if a.2=b.2 then .full else .empty)
    else match owner a, owner b with
      | some i, some j => if i=j ∧ a.2=b.2 then .literal i a.2 else .full
      | _,_ => .full

theorem cloneDemand {I : Type} (a b : Obligation I) (i : I) (z : Bool)
    (h : clonePair a b = .literal i z) : owner a = some i ∧ owner b = some i := by
  classical
  unfold clonePair at h
  split at h
  · split at h <;> contradiction
  · cases l : owner a <;> cases r : owner b <;> simp [l,r] at h
    rename_i p q
    split at h
    · rename_i k
      cases h
      exact ⟨rfl,congrArg some k.1.symm⟩
    · contradiction

theorem cloneCross {I : Type} (a b : Obligation I) (i j : I)
    (l : owner a = some i) (r : owner b = some j) (ne : i≠j) : clonePair a b = .full := by
  classical
  have diff : a.1≠b.1 := by
    intro e
    have ea : owner a = owner b := congrArg Prod.fst e
    rw [l,r] at ea
    exact ne (Option.some.inj ea)
  simp [clonePair,diff,l,r,ne]

theorem twoObligationRectangle {A B I : Type} (left : A → Obligation I) (right : B → Obligation I) :
    ∃g : Restriction I, ∀x, (∃a b, admits x (clonePair (left a) (right b))) ↔ admits x g :=
  rectangleLeak (fun a => owner (left a)) (fun b => owner (right b)) _
    (fun a b => cloneDemand (left a) (right b)) (fun a b => cloneCross (left a) (right b))

end AsymmetricParentQueryInduction
