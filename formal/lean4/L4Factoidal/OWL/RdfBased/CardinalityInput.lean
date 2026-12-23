/-
A client of OWL 2 RDF-Based Semantics, Tables 5.3 and 5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Join each number to every onProperty assertion about the same node.
Keep a single assignment for the whole graph. The argument handles
all RDF 2004 preimages, including ambiguous string projections in
triples unused by a particular proof.
-/
import L4Factoidal.OWL.RdfBased.MaximumNumerals
import L4Factoidal.OWL.RdfBased.AliasProjection
import L4Factoidal.OWL.RdfBased.ProjectedSequence

namespace L4Factoidal.OWL.RdfBased.CardinalityInput
open L4Factoidal.RDF Spec2004 RL RestrictionTables
open MaximumNumerals (candidate checkTerm)

structure Entry where
  node : Subject
  property : Subject
  kind : Bound
  n : Nat

def entries (xs : List Triple) : List Entry :=
  (xs.filter fun t => t.p == owlOnProperty).eraseDups.flatMap fun t =>
    t.o.toSubject?.toList.flatMap fun q =>
      (xs.filter fun u => u.s == t.s).eraseDups.flatMap fun u =>
        ([Bound.minimum,.maximum,.exactly].filter fun b =>
          u.p == b.predicate && checkTerm u.o (candidate u.o)).map fun b =>
            ⟨t.s,q,b,candidate u.o⟩

/-- Only terms that have an unambiguous resource denotation are
forwarded to the resource reasoning procedures. -/
def resources (xs : List Triple) : List Triple :=
  xs.filter fun t => t.o.toSubject?.isSome

variable {xs ys : List Triple}

theorem entries_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) (e : Entry) :
    e ∈ entries xs ↔ e ∈ entries ys := by
  simp only [entries,List.mem_flatMap,List.mem_eraseDups,List.mem_filter,same]

theorem resources_congr (same : ∀ t, t ∈ xs ↔ t ∈ ys) (t : Triple) :
    t ∈ resources xs ↔ t ∈ resources ys := by
  simp only [resources,List.mem_filter,same]

theorem subject (o : Term) (s : Subject) :
    o.toSubject? = some s ↔ o = s.toTerm := by
  cases o <;> cases s <;> simp [Term.toSubject?,Subject.toTerm]

variable {g : Graph2004} {pg : g.Projectable} {i : RDF.Interp} {l : Assignment i}
    {a : BnodeAssignment i.idom} {v : Vocabulary}
    (proj : g.project pg = .ofList xs) (sat : ∀ t, g t → Holds l a t)
include proj sat

theorem link {s y : Subject} {q : WfIri} (hit : (⟨s,q,y.toTerm⟩ : Triple) ∈ xs) :
    i.iext (i.iIri q) (denotSubject i a s) (denotSubject i a y) := by
  rw [← GraphDen.mem_ofList,← proj] at hit
  obtain ⟨_,_,eq,edge⟩ := ProjectedSequence.edge sat hit
  rwa [ProjectedSequence.resource (s := y) eq] at edge

theorem resources_hold : GraphDen.HoldsAll i a (.ofList (resources xs)) := by
  rintro ⟨s,q,o⟩ hit
  rw [GraphDen.mem_ofList,resources] at hit
  obtain ⟨mem,ok⟩ := List.mem_filter.mp hit
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp ok
  obtain rfl := (subject o y).mp hy
  have edge := link proj sat (y := y) mem
  cases y <;> exact edge

variable {o : JointDatatypes.Options} {iri : WfIri → Prop} {tag : String → Prop}
    {r : Reading} {multiple : Bool} {p : Parameters i} {embed : JointDatatypes.Domain o → i.idom}
    (sem : Rdf2004.Interpretation (JointDatatypes.rdf o iri tag r) multiple v l p embed)
    (cover : v.Covers g)
include sem cover

theorem numeral {s : Subject} {q : WfIri} {u : Term} {n : Nat}
    (hit : (⟨s,q,u⟩ : Triple) ∈ xs) (ok : checkTerm u n = true) :
    i.iext (i.iIri q) (denotSubject i a s) (p.numbers.value n) := by
  rw [← GraphDen.mem_ofList,← proj,Graph2004.mem_project_iff] at hit
  obtain ⟨⟨s',q',obj⟩,ht,eq⟩ := hit
  obtain ⟨es,ep,eo⟩ := Triple.mk.inj eq
  subst s q
  have edge := (sat _ ht).2
  rw [← MaximumNumerals.term (a := a) sem (cover _ ht).2.2 eo ok]
  exact edge

theorem read {e : Entry} (mem : e ∈ entries xs) :
    i.iext (i.iIri owlOnProperty) (denotSubject i a e.node) (denotSubject i a e.property) ∧
    i.iext (i.iIri e.kind.predicate) (denotSubject i a e.node) (p.numbers.value e.n) := by
  simp only [entries,List.mem_flatMap,List.mem_eraseDups,List.mem_filter,List.mem_map,Option.mem_toList,
    beq_iff_eq,Bool.and_eq_true] at mem
  obtain ⟨⟨z,k,t⟩,⟨onP,hk⟩,q,hq,⟨s,w,u⟩,⟨amount,hs⟩,b,⟨_,hw,ok⟩,rfl⟩ := mem
  change k = _ at hk
  change s = z at hs
  change w = _ at hw
  subst k s w
  obtain rfl := (subject t q).mp hq
  exact ⟨link proj sat onP,numeral proj sat sem cover amount ok⟩

#print axioms entries_congr
#print axioms resources_hold
#print axioms read
end L4Factoidal.OWL.RdfBased.CardinalityInput
