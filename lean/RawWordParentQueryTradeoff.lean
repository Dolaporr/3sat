import AsymmetricParentQueryInduction

namespace RawWordParentQueryTradeoff

open AsymmetricParentQueryInduction

inductive Cmd (k s h : Nat) where
  | enable (j : Fin h)
  | share (i : Fin k) (j : Fin s)
  | ask (q : Pin k)

def member {k} (sides : Fin k → Bool) : Public k := fun l => sides l.1 == l.2

/-- All choices of one literal out of each pair that a negative-safe cube contains coincide. -/
theorem ownerUnique {k} (q : Pin k) (a b : Fin k → Bool)
    (ha : extendsPin q (member a)) (hb : extendsPin q (member b))
    (safe : ∀x, extendsPin q x → active x) : a=b := by
  funext i
  have h := safe _ (meetPreserves ha hb) i
  cases ea : a i <;> cases eb : b i <;> simp_all [member]

/-- `slot` maps unresolved physical coordinates to their independently selectable orientation bit. -/
def orient {k u} (slot : Fin k → Option (Fin u)) (n : Fin (2^u)) (i : Fin k) : Bool :=
  match slot i with
  | none => false
  | some t => n.val.testBit t.val

theorem orientationInjective {k u} (slot : Fin k → Option (Fin u))
    (onto : ∀j,∃i,slot i=some j) (n m : Fin (2^u)) (e : orient slot n = orient slot m) :
    n=m := by
  have bv : BitVec.ofFin n = BitVec.ofFin m := by
    apply BitVec.eq_of_getElem_eq
    intro j hj
    obtain ⟨i,hi⟩ := onto ⟨j,hj⟩
    have eq := congrFun e i
    simpa [orient,hi] using eq
  exact congrArg BitVec.toFin bv

noncomputable def zeroReply {k s h} : Cmd k s h → Bool
  | .enable _ => false
  | .share _ _ => false
  | .ask q => reply extendsPin (fun x => ¬active x) q

/-- Each competitor changes one unseen enable share, and at most one share in each unresolved
    pattern coordinate. This realizes its orientation by parity even when the chain has length one. -/
noncomputable def otherReply {k s h u} (slot : Fin k → Option (Fin u))
    (spare : Fin k → Fin s) (on : Fin h) (n : Fin (2^u)) : Cmd k s h → Bool
  | .enable j => j == on
  | .share i j => (j == spare i) && orient slot n i
  | .ask q => reply extendsPin (fun x => ¬active x ∨ x=member (orient slot n)) q

def getAsk {k s h} : Cmd k s h → Option (Pin k)
  | .ask q => some q
  | _ => none

/-- Entire adaptive hybrid tree, with both raw-word replies and pinned-parent replies available
    at any internal node. The counted nodes are precisely the parent queries on the zero run. -/
theorem hybridNegativePath {k s h u} (t : Tree (Cmd k s h))
    (slot : Fin k → Option (Fin u)) (onto : ∀j,∃i,slot i=some j)
    (spare : Fin k → Fin s) (on : Fin h)
    (enableUnseen : Cmd.enable on ∉ path t zeroReply)
    (patternUnseen : ∀i j, slot i=some j → Cmd.share i (spare i) ∉ path t zeroReply)
    (reject : run t zeroReply = false)
    (accept : ∀n : Fin (2^u), run t (otherReply slot spare on n)=true) :
    2^u ≤ ((path t zeroReply).filterMap getAsk).length := by
  classical
  let asks := (path t zeroReply).filterMap getAsk
  have distinguish (n : Fin (2^u)) :
      ∃q ∈ asks, extendsPin q (member (orient slot n)) ∧ ∀x, extendsPin q x → active x := by
    apply Classical.byContradiction
    intro nodiff
    have eq : run t zeroReply = run t (otherReply slot spare on n) := by
      apply agreesOnPath
      intro c mem
      cases c with
      | enable j =>
        have ne : j≠on := fun h => enableUnseen (h ▸ mem)
        simp [zeroReply,otherReply,ne]
      | share i j =>
        cases sl : slot i with
        | none => simp [zeroReply,otherReply,orient,sl]
        | some v =>
          have ne : j≠spare i := fun h => patternUnseen i v sl (h ▸ mem)
          simp [zeroReply,otherReply,ne]
      | ask q =>
        have isAsk : q∈asks := List.mem_filterMap.mpr ⟨.ask q,mem,rfl⟩
        change reply extendsPin (fun x => ¬active x) q =
          reply extendsPin (fun x => ¬active x ∨ x=member (orient slot n)) q
        cases old : reply extendsPin (fun x => ¬active x) q
        · cases later : reply extendsPin (fun x => ¬active x ∨ x=member (orient slot n)) q
          · rfl
          · have safe x (hit : extendsPin q x) : active x := by
              apply Classical.byContradiction; intro neg
              have b := (replyYes extendsPin (fun z => ¬active z) q).mpr ⟨x,neg,hit⟩
              rw [old] at b; contradiction
            obtain ⟨x,b,hit⟩ := (replyYes _ _ _).mp later
            rcases b with neg | rfl
            · exact (neg (safe x hit)).elim
            · exact (nodiff ⟨q,isAsk,hit,safe⟩).elim
        · obtain ⟨x,neg,hit⟩ := (replyYes _ _ _).mp old
          exact ((replyYes _ _ _).mpr ⟨x,Or.inl neg,hit⟩).symm
    rw [reject,accept n] at eq
    contradiction
  let f n := Classical.choose (distinguish n)
  have spec n := Classical.choose_spec (distinguish n)
  have inj (n m) (eq : f n=f m) : n=m := by
    apply orientationInjective slot onto n m
    apply ownerUnique (f n) _ _ (spec n).2.1 _ (spec n).2.2
    rw [eq]; exact (spec m).2.1
  have cnt := countSubset (List.ofFn f) asks (noDupValues f inj) (fun x hx => by
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx; rw [←hi]; exact (spec i).1)
  simpa [asks] using cnt

end RawWordParentQueryTradeoff
