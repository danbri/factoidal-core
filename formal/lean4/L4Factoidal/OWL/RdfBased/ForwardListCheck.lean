/-
Finite refutations for OWL 2 Mapping Table 1 and RDF-Based Semantics
(2012). The checker searches the structural rows for an existential
whose possible targets are all excluded. A negative test is inconclusive.
-/
import L4Factoidal.OWL.MappingForwardListsCheck
import L4Factoidal.OWL.RdfBased.ForwardListConsequences
import L4Factoidal.OWL.RdfBased.ForwardValueCheck

namespace L4Factoidal.OWL.RdfBased.ForwardListCheck
open L4Factoidal.RDF Spec2004 Struct Mapping.ForwardLists Mapping.ForwardLists.Check
open JointDatatypes

inductive Reason where
  | range | negative | intersection
  deriving DecidableEq, Repr

/-- An existential on this individual or inherited from this class. -/
private def requiredBy (x c q : WfIri) : Row → Option (List Typed)
  | .memberSome y p ts => if x = y ∧ q = p then some ts else none
  | .someList b p ts => if c = b ∧ q = p then some ts else none
  | _ => none

private def allBy (c q : WfIri) : Row → Option (List Typed)
  | .allList b p ts => if c = b ∧ q = p then some ts else none
  | _ => none

private def denies (x q : WfIri) (t : Typed) : Row → Bool
  | .negative p y u => decide (q = p ∧ x = y ∧ ForwardValueCheck.Equal t u)
  | _ => false

/-- Each overlapping pair must be covered by the exclusion. Failure
to recognise either value cannot by itself rule out a common target. -/
private def excludes (ws ts us : List Typed) : Bool :=
  ts.all fun t => us.all fun u =>
    decide (JointValueClash.Different t u) || ws.any fun w => decide (ForwardValueCheck.Equal t w)

private def hit (rs : List Row) (x c : WfIri) : Reason → Row → Bool
  | .range, .basic (.allData b q a) =>
    decide (b = c) && (rs.filterMap (requiredBy x c q)).any fun ts =>
      ts.all fun t => decide (JointValueClash.Outside t a)
  | .negative, .basic (.allData b q a) =>
    decide (b = c) && (rs.filterMap (requiredBy x c q)).any fun ts =>
      ts.all fun t => decide (JointValueClash.Outside t a) || rs.any (denies x q t)
  | .intersection, .outsideSome y q ws =>
    decide (y = x) &&
      let ranges := rs.filterMap (allBy c q)
      ranges.any fun ts => ranges.any fun us => excludes ws ts us
  | _, _ => false

private def memberHit (rs : List Row) (why : Reason) : Row → Bool
  | .basic (.member x c) => rs.any (hit rs x c why)
  | _ => false

def check (doc : Ontology) (why : Reason) : Bool :=
  supported doc && (rows doc).any (memberHit (rows doc) why)

/-- Presentation independence.
Says: reordering or repeating axioms leaves every answer unchanged.
Does not say: the search normalises the syntax of each expression. -/
theorem check_congr {doc other : Ontology} (same : doc.written = other.written) (why : Reason) :
    check doc why = check other why := by
  have rs (k : Row) : k ∈ rows doc ↔ k ∈ rows other := by rw [mem,mem,same]
  have hits (x c : WfIri) (k : Row) :
      hit (rows doc) x c why k = true ↔ hit (rows other) x c why k = true := by
    cases k with
    | basic j =>
      cases j <;> cases why <;>
        simp only [hit,Bool.and_eq_true,List.any_eq_true,List.mem_filterMap,List.all_eq_true,
          Bool.or_eq_true,rs]
    | outsideSome y prop ws =>
      cases why <;> simp only [hit,Bool.and_eq_true,List.any_eq_true,List.mem_filterMap,rs]
    | _ => cases why <;> exact Iff.rfl
  have members (k : Row) :
      memberHit (rows doc) why k = true ↔ memberHit (rows other) why k = true := by
    cases k with
    | basic j => cases j <;> simp only [memberHit,List.any_eq_true,rs,hits]
    | _ => exact Iff.rfl
  apply Bool.eq_iff_iff.mpr
  simp only [check,Bool.and_eq_true,scope,same,List.any_eq_true,rs,members]

variable {doc : Ontology} {x c q a : WfIri} {ts : List Typed}

private theorem choose {P : Prop} [Decidable P] {xs ys : List Typed} :
    (if P then some xs else none) = some ys ↔ P ∧ xs = ys := by
  split <;> simp_all

private theorem required_mem (belongs : Has doc.written (.basic (.member x c)))
    (found : ts ∈ (rows doc).filterMap (requiredBy x c q)) :
    Has doc.written (.memberSome x q ts) ∨
    ∃ b, Has doc.written (.basic (.member x b)) ∧ Has doc.written (.someList b q ts) := by
  obtain ⟨k,hk,eq⟩ := List.mem_filterMap.mp found
  cases k <;> simp only [requiredBy,choose,reduceCtorEq] at eq
  · obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact .inr ⟨_,belongs,mem.mp hk⟩
  · obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact .inl (mem.mp hk)

private theorem range_mem (found : ts ∈ (rows doc).filterMap (allBy c q)) :
    Has doc.written (.allList c q ts) := by
  obtain ⟨k,hk,eq⟩ := List.mem_filterMap.mp found
  cases k <;> simp only [allBy,choose,reduceCtorEq] at eq
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
  exact mem.mp hk

variable {o : Options} {iri : WfIri → Prop} {tag : String → Prop} {r : Reading}
    {multiple : Bool} {v : Vocabulary} {i : RDF.Interp} {l : Assignment i}
    {p : Parameters i} {e : Domain o → i.idom} {why : Reason}
    (sem : Rdf2004.Interpretation (rdf o iri tag r) multiple v l p e)
    (h : ForwardLists.Realises doc.written v l)

section
include sem h

private theorem excluded (belongs : Has doc.written (.basic (.member x c)))
    (univ : Has doc.written (.basic (.allData c q a)))
    (found : ts ∈ (rows doc).filterMap (requiredBy x c q))
    (reject : ∀ t ∈ ts, JointValueClash.Outside t a ∨ ∃ k ∈ rows doc, denies x q t k = true) :
    False := by
  obtain ⟨t,ht,ct,edge⟩ := ForwardLists.required sem h (required_mem belongs found)
  rcases reject t ht with bad | ⟨k,hk,no⟩
  · exact ForwardValueCheck.outside sem ct bad (ForwardLists.namedRange sem h belongs univ edge)
  cases k <;> simp only [denies,Bool.false_eq_true,decide_eq_true_eq] at no
  obtain ⟨rfl,rfl,eq⟩ := no
  obtain ⟨cu,absent⟩ := ForwardLists.forbidden sem h (mem.mp hk)
  rw [ForwardValueCheck.equal sem ct cu eq] at edge
  exact absent edge

private theorem impossible (ok : check doc why = true) : False := by
  obtain ⟨k,hk,bad⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  have belongs := mem.mp hk
  cases k with
  | basic j =>
    cases j <;> simp only [memberHit,List.any_eq_true,Bool.false_eq_true] at bad
    obtain ⟨w,hw,hitW⟩ := bad
    cases w with
    | basic z =>
      cases z <;> cases why <;> simp only [hit,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
        List.all_eq_true,Bool.or_eq_true,Bool.false_eq_true] at hitW
      · obtain ⟨rfl,ts,found,all⟩ := hitW
        exact excluded sem h belongs (mem.mp hw) found (fun t ht => .inl (all t ht))
      · obtain ⟨rfl,ts,found,all⟩ := hitW
        exact excluded sem h belongs (mem.mp hw) found all
    | outsideSome y prop ws =>
      cases why <;> simp only [hit,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,
        Bool.false_eq_true] at hitW
      obtain ⟨rfl,ts,left,us,right,disjoint⟩ := hitW
      obtain ⟨t,ht,u,hu,ct,cu,same,apart⟩ :=
        ForwardLists.overlap sem h belongs (range_mem left) (range_mem right) (mem.mp hw)
      simp only [excludes,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
        at disjoint
      rcases disjoint t ht u hu with ne | ⟨w,hw,yes⟩
      · exact ForwardValueCheck.different sem ct cu ne same
      · exact (apart w hw).2 (ForwardValueCheck.equal sem ct (apart w hw).1 yes)
    | _ => cases why <;> contradiction
  | _ => contradiction
end

/-- Existence and universal refutation.
Says: there is at least one Table 1 translation, and every translation
is inconsistent on either RDF reading, with or without tuple clauses.
Does not say: consistency follows when the checker finds no conflict. -/
theorem sound (o : Options) (iri : WfIri → Prop) (tag : String → Prop) (r : Reading)
    (multiple : Bool) (ok : check doc why = true) :
    (∃ g, Maps doc.written g) ∧ ∀ g, Maps doc.written g →
      ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) := by
  refine ⟨exists_map (Bool.and_eq_true_iff.mp ok).1,?_⟩
  rintro g m ⟨_,_,_,_,_,model,sat⟩
  exact impossible model (ForwardLists.realise m (sat g rfl)) ok

#print axioms check_congr
#print axioms sound
end L4Factoidal.OWL.RdfBased.ForwardListCheck
