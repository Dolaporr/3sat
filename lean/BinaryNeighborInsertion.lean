import Std

namespace BinaryNeighborInsertion

/-- The Boolean parameter is the edge's initial vertex. -/
inductive Tag where
  | loop (b : Bool)
  | cross (b : Bool)
  deriving DecidableEq

open Tag
abbrev Word := List Tag

structure Rules where
  dup : Bool → Prop  -- insert the common endpoint of a loop
  opp : Bool → Prop  -- insert the opposite vertex in a loop
  pre : Bool → Prop  -- insert the left endpoint in a crossing
  post : Bool → Prop -- insert the right endpoint in a crossing

/-- A complete finite subdivision tree, read from left to right. -/
inductive Gen (r : Rules) : Tag → Word → Prop where
  | leaf (e) : Gen r e [e]
  | dup (b) : r.dup b → Gen r (loop b) x → Gen r (loop b) y → Gen r (loop b) (x ++ y)
  | opp (b) : r.opp b → Gen r (cross b) x → Gen r (cross (!b)) y → Gen r (loop b) (x ++ y)
  | pre (b) : r.pre b → Gen r (loop b) x → Gen r (cross b) y → Gen r (cross b) (x ++ y)
  | post (b) : r.post b → Gen r (cross b) x → Gen r (loop (!b)) y → Gen r (cross b) (x ++ y)

inductive Star (L : Word → Prop) : Word → Prop where
  | nil : Star L []
  | cons : L x → Star L y → Star L (x ++ y)

theorem Star.one (h : L x) : Star L x := by simpa using Star.cons h (.nil : Star L [])

theorem Star.join (hx : Star L x) (hy : Star L y) : Star L (x ++ y) := by
  induction hx with
  | nil => exact hy
  | cons h _ ih => simpa [List.append_assoc] using Star.cons h ih

theorem Star.bind (hx : Star L x) (f : ∀ {w}, L w → Star K w) : Star K x := by
  induction hx with
  | nil => exact .nil
  | cons h _ ih => exact (f h).join ih

def Opt (enabled : Prop) (L : Word → Prop) (x : Word) : Prop := x = [] ∨ (enabled ∧ L x)

theorem Opt.star (h : Opt enabled (Star L) x) : Star L x := by
  rcases h with rfl | ⟨_, hx⟩
  · exact .nil
  · exact hx

theorem Opt.both (hx : Opt i (Star L) x) (hy : Opt j (Star L) y) :
    Opt (i ∨ j) (Star L) (x ++ y) := by
  rcases hx with rfl | ⟨hi,hx⟩
  · rcases hy with rfl | ⟨hj,hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr hj,hy⟩
  · exact Or.inr ⟨Or.inl hi, hx.join hy.star⟩

inductive Walk : Bool → Word → Bool → Prop where
  | nil (b) : Walk b [] b
  | loop : Walk b x j → Walk b (Tag.loop b :: x) j
  | cross : Walk (!b) x j → Walk b (Tag.cross b :: x) j

theorem Walk.join (hx : Walk i x j) (hy : Walk j y k) : Walk i (x ++ y) k := by
  induction hx with
  | nil => exact hy
  | loop _ ih => exact .loop (ih hy)
  | cross _ ih => exact .cross (ih hy)

def Atom (r : Rules) (b : Bool) (w : Word) : Prop :=
  w = [loop b] ∨ (r.opp b ∧ ∃ k : Nat,
    (k = 0 ∨ r.post b ∨ r.pre (!b)) ∧ w = cross b :: (List.replicate k (loop (!b)) ++ [cross (!b)]))

abbrev NormalStar (r : Rules) (b : Bool) := Star (Atom r b)

theorem loops_walk (b : Bool) (k : Nat) : Walk b (List.replicate k (loop b)) b := by
  induction k with
  | zero => exact .nil b
  | succ _ ih => simpa [List.replicate_succ] using Walk.loop ih

theorem NormalStar.walk (h : NormalStar r b w) : Walk b w b := by
  induction h with
  | nil => exact .nil b
  | cons h _ ih =>
    apply Walk.join _ ih
    rcases h with rfl | ⟨_,k,_,rfl⟩
    · exact .loop (.nil _)
    · apply Walk.cross
      apply (loops_walk (!b) k).join
      exact .cross (by simpa using Walk.nil b)

/-- In the unrestricted excursion case, classify walks ending at the fixed
    vertex b. An opposite starting point has a unique initial run before its
    first crossing into b. -/
private theorem walk_parts (ho : r.opp b) (hi : r.post b ∨ r.pre (!b))
    (h : Walk i w j) : j = b →
    ((i = b → NormalStar r b w) ∧
     (i = !b → ∃ k v, NormalStar r b v ∧
       w = List.replicate k (loop (!b)) ++ cross (!b) :: v)) := by
  induction h with
  | nil p =>
    rintro rfl
    constructor
    · intro _; exact .nil
    · intro eq; cases p <;> contradiction
  | @loop i z j _ ih =>
    intro hj
    obtain ⟨same, other⟩ := ih hj
    constructor
    · rintro rfl
      exact Star.cons (x := [loop i]) (Or.inl rfl) (same rfl)
    · intro he
      obtain ⟨k,v,hv,eq⟩ := other he
      exact ⟨k+1,v,hv,by simp [eq,he,List.replicate_succ]⟩
  | @cross i z j _ ih =>
    intro hj
    obtain ⟨same, other⟩ := ih hj
    constructor
    · rintro rfl
      obtain ⟨k,v,hv,eq⟩ := other rfl
      subst z
      have hAtom : Atom r i (cross i :: (List.replicate k (loop (!i)) ++ [cross (!i)])) :=
        Or.inr ⟨ho,k,Or.inr hi,rfl⟩
      simpa [List.append_assoc] using Star.cons hAtom hv
    · intro he
      have hn : (!i) = b := by simp [he]
      exact ⟨0,z,same hn,by simp [he]⟩

theorem NormalStar.excursion (ho : r.opp b)
    (h : Opt (r.post b ∨ r.pre (!b)) (NormalStar r (!b)) middle) :
    NormalStar r b (cross b :: (middle ++ [cross (!b)])) := by
  rcases h with rfl | ⟨hi, hm⟩
  · exact Star.one (Or.inr ⟨ho,0,Or.inl rfl,rfl⟩)
  · have hw : Walk b (cross b :: (middle ++ [cross (!b)])) b := by
      apply Walk.cross
      apply hm.walk.join
      exact .cross (by simpa using Walk.nil b)
    exact ((walk_parts ho hi hw rfl).1 rfl)

/-- The actual grammar's loop words lie in the displayed normal star.
    Crossing words have the two optional loop-star factors. -/
def Shape (r : Rules) : Tag → Word → Prop
  | loop b, w => NormalStar r b w
  | cross b, w => ∃ p q, Opt (r.pre b) (NormalStar r b) p ∧
      Opt (r.post b) (NormalStar r (!b)) q ∧ w = p ++ cross b :: q

theorem sound (h : Gen r e w) : Shape r e w := by
  induction h with
  | leaf e =>
    cases e with
    | loop => exact Star.one (Or.inl rfl)
    | cross => exact ⟨[],[],Or.inl rfl,Or.inl rfl,rfl⟩
  | dup _ _ _ _ ih₁ ih₂ => exact ih₁.join ih₂
  | opp b ho _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨p,q,hp,hq,rfl⟩
    rcases ih₂ with ⟨v,t,hv,ht,rfl⟩
    have inner := NormalStar.excursion ho (Opt.both hq hv)
    have tail : NormalStar r b t := by simpa using ht.star
    simpa [List.append_assoc] using (hp.star.join inner).join tail
  | pre _ he _ _ ih₁ ih₂ =>
    rcases ih₂ with ⟨p,q,hp,hq,rfl⟩
    exact ⟨_,q,Or.inr ⟨he,ih₁.join hp.star⟩,hq,by simp [List.append_assoc]⟩
  | post _ he _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨p,q,hp,hq,rfl⟩
    exact ⟨p,_,hp,Or.inr ⟨he,hq.star.join ih₂⟩,by simp [List.append_assoc]⟩

theorem Star.before {L C : Word → Prop} (attach : ∀ {u v}, L u → C v → C (u ++ v))
    (hx : Star L x) (hy : C y) : C (x ++ y) := by
  induction hx with
  | nil => exact hy
  | cons h _ ih => simpa [List.append_assoc] using attach h ih

theorem Star.after {L C : Word → Prop} (attach : ∀ {u v}, C u → L v → C (u ++ v))
    (hx : C x) (hy : Star L y) : C (x ++ y) := by
  induction hy generalizing x with
  | nil => simpa using hx
  | cons h _ ih => simpa [List.append_assoc] using ih (attach hx h)

theorem cross_from_stars
    (hp : Opt (r.pre b) (Star (Gen r (loop b))) p)
    (hq : Opt (r.post b) (Star (Gen r (loop (!b)))) q) :
    Gen r (cross b) (p ++ cross b :: q) := by
  have head : Gen r (cross b) (p ++ [cross b]) := by
    rcases hp with rfl | ⟨he,hp⟩
    · exact .leaf _
    · exact hp.before (Gen.pre b he) (.leaf _)
  rcases hq with rfl | ⟨he,hq⟩
  · exact head
  · simpa [List.append_assoc] using Star.after (Gen.post b he) head hq

theorem repeat_leaves (r : Rules) (b : Bool) (k : Nat) :
    Star (Gen r (loop b)) (List.replicate k (loop b)) := by
  induction k with
  | zero => exact .nil
  | succ k ih => simpa [List.replicate_succ] using Star.cons (Gen.leaf (r := r) (loop b)) ih

/-- Every first-return atom in the regular expression is generated by one
    original loop. The opposite loops can attach to either permitted side. -/
theorem atom_generated (h : Atom r b w) : Gen r (loop b) w := by
  rcases h with rfl | ⟨ho,k,hk,rfl⟩
  · exact .leaf _
  rcases hk with rfl | post | pre
  · simpa using Gen.opp b ho (Gen.leaf _) (Gen.leaf _)
  · have left := cross_from_stars (p := []) (Or.inl rfl)
                          (Or.inr ⟨post, repeat_leaves r (!b) k⟩)
    simpa using Gen.opp b ho left (Gen.leaf _)
  · have right := cross_from_stars (Or.inr ⟨pre, repeat_leaves r (!b) k⟩) (q := []) (Or.inl rfl)
    simpa using Gen.opp b ho (Gen.leaf _) right

/-- Both loop-star identities, simultaneously for all 256 Boolean tables. -/
theorem loop_star (r : Rules) (b : Bool) (w : Word) :
    Star (Gen r (loop b)) w ↔ NormalStar r b w :=
  ⟨fun h => h.bind (fun g => sound g), fun h => h.bind (fun atom => Star.one (atom_generated atom))⟩

theorem opt_map (f : ∀ {w}, L w → K w) (h : Opt e L x) : Opt e K x := by
  rcases h with eq | ⟨he,hx⟩
  · exact Or.inl eq
  · exact Or.inr ⟨he,f hx⟩

/-- Exact expressions for both crossing languages in terms of normal stars. -/
theorem cross_iff : Gen r (cross b) w ↔ Shape r (cross b) w := by
  refine ⟨sound, ?_⟩
  rintro ⟨p,q,hp,hq,rfl⟩
  exact cross_from_stars (opt_map (fun h => (loop_star ..).2 h) hp)
                         (opt_map (fun h => (loop_star ..).2 h) hq)

theorem nonempty (h : Gen r e w) : w ≠ [] := by
  induction h with
  | leaf => simp
  | _ _ _ _ _ h _ => simp_all

/-- With loop duplication, exactly the nonempty words of the normal star occur. -/
theorem loop_with_dup (hd : r.dup b) : Gen r (loop b) w ↔ w ≠ [] ∧ NormalStar r b w := by
  refine ⟨fun h => ⟨nonempty h, sound h⟩, ?_⟩
  rintro ⟨hne,hw⟩
  cases (loop_star ..).2 hw with
  | nil => exact False.elim (hne rfl)
  | cons h rest => exact Star.after (Gen.dup b hd) h rest

/-- Without duplication, the only nonleaf alternative is the product of the
    two explicit crossing languages. -/
theorem loop_without_dup (hd : ¬r.dup b) : Gen r (loop b) w ↔
    w = [loop b] ∨ (r.opp b ∧ ∃ x y, Shape r (cross b) x ∧ Shape r (cross (!b)) y ∧ w = x ++ y) := by
  constructor
  · intro h
    cases h with
    | leaf => exact Or.inl rfl
    | dup _ perm _ _ => exact False.elim (hd perm)
    | opp _ perm left right => exact Or.inr ⟨perm,_,_,sound left,sound right,rfl⟩
  · rintro (rfl | ⟨ho,x,y,hx,hy,rfl⟩)
    · exact .leaf _
    · exact Gen.opp b ho (cross_iff.2 hx) (cross_iff.2 hy)

/-- The three alternatives in the table for P and Q. -/
theorem star_uncrossed (ho : ¬r.opp b) :
    Star (Gen r (loop b)) w ↔ Star (fun x => x = [loop b]) w := by
  rw [loop_star]
  have eq : Atom r b = fun x => x = [loop b] := by
    funext x; apply propext; simp [Atom, ho]
  change Star (Atom r b) w ↔ _
  rw [eq]

theorem star_short (ho : r.opp b) (hp : ¬r.post b) (hq : ¬r.pre (!b)) :
    Star (Gen r (loop b)) w ↔ Star (fun x => x = [loop b] ∨ x = [cross b,cross (!b)]) w := by
  rw [loop_star]
  have eq : Atom r b = fun x => x = [loop b] ∨ x = [cross b,cross (!b)] := by
    funext x; apply propext; simp [Atom, ho, hp, hq]
  change Star (Atom r b) w ↔ _
  rw [eq]

theorem star_all_walks (ho : r.opp b) (hi : r.post b ∨ r.pre (!b)) :
    Star (Gen r (loop b)) w ↔ Walk b w b := by
  rw [loop_star]
  exact ⟨NormalStar.walk, fun h => (walk_parts ho hi h rfl).1 rfl⟩

inductive Split (r : Rules) : Tag → Tag → Tag → Prop where
  | dup (b) : r.dup b → Split r (loop b) (loop b) (loop b)
  | opp (b) : r.opp b → Split r (loop b) (cross b) (cross (!b))
  | pre (b) : r.pre b → Split r (cross b) (loop b) (cross b)
  | post (b) : r.post b → Split r (cross b) (cross b) (loop (!b))

def ruleTable (R : Bool → Bool → Bool → Prop) : Rules where
  dup b := R b b b
  opp b := R b (!b) b
  pre b := R b b (!b)
  post b := R b (!b) (!b)

def tag (a b : Bool) : Tag := if a = b then loop a else cross a

theorem split_is_bit_insertion (R : Bool → Bool → Bool → Prop) (a x b : Bool) :
    Split (ruleTable R) (tag a b) (tag a x) (tag x b) ↔ R a x b := by
  cases a <;> cases x <;> cases b <;>
    constructor <;> intro h <;> first | cases h <;> assumption | constructor <;> exact h

/-- A chronological derivation may rewrite an edge after any prefix and before any suffix. -/
inductive Derives (r : Rules) : Word → Word → Prop where
  | refl (w) : Derives r w w
  | step : Derives r u (p ++ e :: q) → Split r e i j → Derives r u (p ++ i :: j :: q)

theorem Derives.trans (h : Derives r x y) (g : Derives r y z) : Derives r x z := by
  induction g with
  | refl => exact h
  | step _ s ih => exact .step ih s

theorem Derives.context (h : Derives r x y) (left right : Word) :
    Derives r (left ++ x ++ right) (left ++ y ++ right) := by
  induction h with
  | refl => exact .refl _
  | @step p e q i j _ s ih =>
    apply (show Derives r _ ((left ++ p) ++ i :: j :: (q ++ right)) → _ from by
      intro t; simpa [List.append_assoc] using t)
    exact .step (by simpa [List.append_assoc] using ih) s

theorem Derives.join (h : Derives r x y) (g : Derives r u v) : Derives r (x ++ u) (y ++ v) := by
  exact (show Derives r (x ++ u) (y ++ u) from by simpa using h.context [] u).trans
        (by simpa using g.context y [])

theorem Gen.sequential (h : Gen r e w) : Derives r [e] w := by
  have expand {e i j : Tag} {x y : Word} (h : Split r e i j)
      (a : Derives r [i] x) (b : Derives r [j] y) : Derives r [e] (x ++ y) := by
    apply Derives.trans (y := [i,j]) _ (a.join b)
    exact Derives.step (p := []) (q := []) (.refl [e]) h
  induction h with
  | leaf => exact .refl _
  | dup b perm _ _ h g => exact expand (.dup b perm) h g
  | opp b perm _ _ h g => exact expand (.opp b perm) h g
  | pre b perm _ _ h g => exact expand (.pre b perm) h g
  | post b perm _ _ h g => exact expand (.post b perm) h g

/-- Independent generated words for a row of source edges. -/
inductive Forest (r : Rules) : Word → Word → Prop where
  | nil : Forest r [] []
  | cons : Gen r e x → Forest r es y → Forest r (e :: es) (x ++ y)

theorem Forest.split (h : Forest r (x ++ y) z) :
    ∃ p q, Forest r x p ∧ Forest r y q ∧ z = p ++ q := by
  induction x generalizing z with
  | nil => exact ⟨[],z,.nil,h,rfl⟩
  | cons e es ih =>
    cases h with
    | cons g f =>
      obtain ⟨p,q,hp,hq,rfl⟩ := ih f
      exact ⟨_,q,.cons g hp,hq,by simp [List.append_assoc]⟩

theorem Forest.one (h : Forest r [e] z) : Gen r e z := by
  cases h with
  | cons g f => cases f with | nil => simpa using g

theorem Gen.subst (h : Gen r e w) (f : Forest r w z) : Gen r e z := by
  induction h generalizing z with
  | leaf => exact f.one
  | dup b p _ _ ix iy =>
    obtain ⟨_,_,fx,fy,rfl⟩ := f.split; exact .dup b p (ix fx) (iy fy)
  | opp b p _ _ ix iy =>
    obtain ⟨_,_,fx,fy,rfl⟩ := f.split; exact .opp b p (ix fx) (iy fy)
  | pre b p _ _ ix iy =>
    obtain ⟨_,_,fx,fy,rfl⟩ := f.split; exact .pre b p (ix fx) (iy fy)
  | post b p _ _ ix iy =>
    obtain ⟨_,_,fx,fy,rfl⟩ := f.split; exact .post b p (ix fx) (iy fy)

theorem Forest.trans (h : Forest r x y) (g : Forest r y z) : Forest r x z := by
  induction h generalizing z with
  | nil => cases g; exact .nil
  | cons hg _ ih =>
    obtain ⟨_,_,fx,fy,rfl⟩ := g.split; exact .cons (hg.subst fx) (ih fy)

theorem Forest.refl (r : Rules) (x : Word) : Forest r x x := by
  induction x with
  | nil => exact .nil
  | cons e _ ih => exact .cons (.leaf e) ih

theorem Forest.join (h : Forest r x y) (g : Forest r a b) : Forest r (x ++ a) (y ++ b) := by
  induction h with
  | nil => exact g
  | cons single _ ih => simpa [List.append_assoc] using Forest.cons single ih

theorem Split.generates (h : Split r e i j) : Gen r e [i,j] := by
  cases h with
  | dup b perm => exact .dup b perm (.leaf _) (.leaf _)
  | opp b perm => exact .opp b perm (.leaf _) (.leaf _)
  | pre b perm => exact .pre b perm (.leaf _) (.leaf _)
  | post b perm => exact .post b perm (.leaf _) (.leaf _)

theorem Derives.forest (h : Derives r x y) : Forest r x y := by
  induction h with
  | refl => exact Forest.refl r _
  | @step p _ q _ _ _ s ih =>
    exact ih.trans ((Forest.refl r p).join (Forest.cons s.generates (Forest.refl r q)))

theorem Forest.sequential (h : Forest r x y) : Derives r x y := by
  induction h with
  | nil => exact .refl []
  | cons single _ ih => exact single.sequential.join ih

theorem arbitrary_gaps_iff_forest : Derives r x y ↔ Forest r x y :=
  ⟨Derives.forest, Forest.sequential⟩

theorem arbitrary_gaps_iff_tree : Derives r [e] w ↔ Gen r e w :=
  ⟨fun h => h.forest.one, Gen.sequential⟩

abbrev Lang := Word → Prop
def Concat (L K : Lang) (w : Word) : Prop := ∃ x y, L x ∧ K y ∧ w = x ++ y

inductive Regex where
  | empty | eps | lit (e : Tag)
  | alt (p q : Regex) | cat (p q : Regex) | many (p : Regex)

def Regex.matches : Regex → Lang
  | .empty => fun _ => False
  | .eps => fun w => w = []
  | .lit e => fun w => w = [e]
  | .alt p q => fun w => p.matches w ∨ q.matches w
  | .cat p q => Concat p.matches q.matches
  | .many p => Star p.matches

def Regular (L : Lang) : Prop := ∃ p : Regex, p.matches = L

theorem Regular.cast (h : Regular L) (eq : ∀ w, L w ↔ K w) : Regular K := by
  have : L = K := funext fun w => propext (eq w)
  rwa [← this]

theorem Regular.singleton (e : Tag) : Regular (fun w => w = [e]) := ⟨.lit e,rfl⟩
theorem Regular.eps : Regular (fun w => w = []) := ⟨.eps,rfl⟩
theorem Regular.union (hl : Regular L) (hk : Regular K) : Regular (fun w => L w ∨ K w) := by
  obtain ⟨p,rfl⟩ := hl; obtain ⟨q,rfl⟩ := hk; exact ⟨.alt p q,rfl⟩
theorem Regular.concat (hl : Regular L) (hk : Regular K) : Regular (Concat L K) := by
  obtain ⟨p,rfl⟩ := hl; obtain ⟨q,rfl⟩ := hk; exact ⟨.cat p q,rfl⟩
theorem Regular.star (hl : Regular L) : Regular (Star L) := by
  obtain ⟨p,rfl⟩ := hl; exact ⟨.many p,rfl⟩
theorem Regular.guarded (hl : Regular L) (flag : Prop) : Regular (fun w => flag ∧ L w) := by
  by_cases h : flag
  · exact hl.cast (by simp [h])
  · exact (show Regular (fun _ => False) from ⟨.empty,rfl⟩).cast (by simp [h])
theorem Regular.optional (hl : Regular L) (flag : Prop) : Regular (Opt flag L) :=
  Regular.eps.union (hl.guarded flag)

theorem Regular.repeats (e : Tag) : Regular (fun w => ∃ k, w = List.replicate k e) := by
  apply (Regular.singleton e).star.cast
  intro w; constructor
  · intro h; induction h with
    | nil => exact ⟨0,rfl⟩
    | cons leaf _ ih =>
      obtain ⟨k,rfl⟩ := ih; subst_vars; exact ⟨k+1,by simp [List.replicate_succ]⟩
  · rintro ⟨k,rfl⟩; induction k with
    | zero => exact .nil
    | succ k ih => simpa [List.replicate_succ] using (Star.cons (L := fun w => w = [e]) (x := [e]) rfl ih)

theorem Regular.middle (hl : Regular L) (hk : Regular K) (e : Tag) :
    Regular (fun w => ∃ x y, L x ∧ K y ∧ w = x ++ e :: y) := by
  apply (hl.concat ((Regular.singleton e).concat hk)).cast
  intro w; constructor
  · rintro ⟨x,_,hx,⟨_,y,rfl,hy,rfl⟩,rfl⟩; exact ⟨x,y,hx,hy,rfl⟩
  · rintro ⟨x,y,hx,hy,rfl⟩; exact ⟨x,_,hx,⟨[e],y,rfl,hy,rfl⟩,rfl⟩

theorem Regular.bracket (hl : Regular L) (e f : Tag) :
    Regular (fun w => ∃ x, L x ∧ w = e :: (x ++ [f])) := by
  apply ((Regular.singleton e).concat (hl.concat (Regular.singleton f))).cast
  intro w; constructor
  · rintro ⟨_,_,rfl,⟨x,_,hx,rfl,rfl⟩,rfl⟩; exact ⟨x,hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩; exact ⟨[e],_,rfl,⟨x,[f],hx,rfl,rfl⟩,rfl⟩

theorem atom_regular (r : Rules) (b : Bool) : Regular (Atom r b) := by
  let enabled := r.post b ∨ r.pre (!b)
  let repeats := Regular.repeats (loop (!b))
  have bracket := (repeats.optional enabled).bracket (cross b) (cross (!b))
  apply ((Regular.singleton (loop b)).union (bracket.guarded (r.opp b))).cast
  intro w; unfold Atom
  apply or_congr Iff.rfl; apply and_congr_right; intro _
  constructor
  · rintro ⟨x, hx,rfl⟩
    rcases hx with rfl | ⟨h, k, rfl⟩
    · exact ⟨0,Or.inl rfl,rfl⟩
    · exact ⟨k,Or.inr h,rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨_,?_,rfl⟩
    rcases hk with rfl | hi
    · exact Or.inl rfl
    · exact Or.inr ⟨hi,k,rfl⟩

theorem normal_regular (r : Rules) (b : Bool) : Regular (NormalStar r b) :=
  (atom_regular r b).star

theorem cross_regular (r : Rules) (b : Bool) : Regular (Shape r (cross b)) :=
  ((normal_regular r b).optional _).middle ((normal_regular r (!b)).optional _) _

theorem gen_regular (r : Rules) (e : Tag) : Regular (Gen r e) := by
  cases e with
  | cross b => exact (cross_regular r b).cast fun _ => cross_iff.symm
  | loop b =>
    by_cases hd : r.dup b
    · apply ((atom_regular r b).concat (normal_regular r b)).cast
      intro w; constructor
      · rintro ⟨x,y,hx,hy,rfl⟩
        exact Star.after (Gen.dup b hd) (atom_generated hx) ((loop_star ..).2 hy)
      · intro h; have hn := nonempty h
        cases (sound h : NormalStar r b w) with
        | nil => exact False.elim (hn rfl)
        | cons hx hy => exact ⟨_,_,hx,hy,rfl⟩
    · apply ((Regular.singleton (loop b)).union
        (((cross_regular r b).concat (cross_regular r (!b))).guarded (r.opp b))).cast
      intro w; exact (loop_without_dup hd).symm

theorem forest_regular (r : Rules) (seed : Word) : Regular (Forest r seed) := by
  induction seed with
  | nil =>
    apply Regular.eps.cast
    intro w; constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons e tail ih =>
    apply ((gen_regular r e).concat ih).cast
    intro w; constructor
    · rintro ⟨x,y,hx,hy,rfl⟩; exact .cons hx hy
    · intro h; cases h with | cons hx hy => exact ⟨_,_,hx,hy,rfl⟩

/-- A standard regular expression recognizes the entire chronological orbit of
    every fixed finite edge-word seed, for every concrete binary relation. -/
theorem binary_orbit_regular (R : Bool → Bool → Bool → Prop) (seed : Word) :
    ∃ p : Regex, ∀ w, p.matches w ↔ Derives (ruleTable R) seed w := by
  obtain ⟨p,hp⟩ := forest_regular (ruleTable R) seed
  exact ⟨p,fun w => by rw [hp]; exact arbitrary_gaps_iff_forest.symm⟩

end BinaryNeighborInsertion
