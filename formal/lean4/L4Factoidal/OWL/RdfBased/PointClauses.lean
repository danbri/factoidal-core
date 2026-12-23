/-
Propositional consequences at a resource in OWL 2 RDF-Based Semantics,
Second Edition, Tables 5.2, 5.4–5.5 and 5.8–5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

An atom (t,true) means membership in the class denoted by t.
An atom (t,false) means equality with the denotation of t. Both
are interpreted at the same resource and blank-node assignment.
Only complete sequence readings contribute Boolean equations.
-/
import L4Factoidal.OWL.RdfBased.NominalClauses
import L4Factoidal.OWL.RdfBased.ClauseMap
import L4Factoidal.OWL.RdfBased.BooleanCheck

namespace L4Factoidal.OWL.RdfBased.PointClauses
open L4Factoidal.RDF RL ClauseCheck BooleanCheck
open NominalClauses (value)

private def edge (s : Term) (q : WfIri) (o : Term) : List (Clause (Term × Bool)) :=
  if q = rdfsSubClassOf then [ClauseMap.implies (s,true) (o,true)] else
  if q = owlEquivalentClass then ClauseMap.equiv (s,true) (o,true) else
  if q = owlDisjointWith then [ClauseMap.apart (s,true) (o,true)] else
  if q = owlComplementOf then ClauseMap.opposite (s,true) (o,true) else
  if q = owlDifferentFrom then [ClauseMap.apart (s,false) (o,false)] else
  if q = owlSameAs then ClauseMap.equiv (s,false) (o,false) else []

/-- Generate clauses for an arbitrary resource. In particular rdf:type
requires membership only at the denotation of the subject. Type
implications come last to break ties in the shortest-clause search. -/
def clauses (xs : List Triple) : List (Clause (Term × Bool)) :=
  NominalClauses.clauses xs ++
  [[((.iri owlThing,true),true)], [((.iri owlNothing,true),false)]] ++
  xs.flatMap (fun t => edge t.s.toTerm t.p t.o) ++
  (expressions xs owlUnionOf).flatMap (fun e =>
    ClauseMap.join (e.name,true) (e.operands.map fun t => (t,true))) ++
  (expressions xs owlIntersectionOf).flatMap (fun e =>
    ClauseMap.meet (e.name,true) (e.operands.map fun t => (t,true))) ++
  (xs.filter fun t => t.p == rdfType).map (fun t =>
    ClauseMap.implies (t.s.toTerm,false) (t.o,true))

variable {xs : List Triple} {i : RDF.Interp} {p : Parameters i} {a : BnodeAssignment i.idom}
    (h : SemanticTables i p) (holds : GraphDen.HoldsAll i a (.ofList xs))

include h

private theorem edge_sound (x : i.idom) {s o : Term} {q : WfIri}
    (hit : i.iext (i.iIri q) (denotTerm i a s) (denotTerm i a o)) :
    ∀ c ∈ edge s q o, TrueAt (value i a x) c := by
  intro c mem
  unfold edge at mem
  repeat' first | split at mem | subst q
  · obtain rfl := List.mem_singleton.mp mem
    exact ClauseMap.implies_sound _ (((h.relations.subClassOf _ _).mp hit).2.2 x)
  · refine ClauseMap.equiv_sound (value i a x) ?_ c mem
    exact ((h.relations.equivalentClass _ _).mp hit).2.2 x
  · obtain rfl := List.mem_singleton.mp mem
    exact ClauseMap.apart_sound _ (((h.relations.disjointWith _ _).mp hit).2.2 x)
  · refine ClauseMap.opposite_sound (value i a x) ?_ c mem
    exact ((h.boolean.complementOf _ _).mp hit).2.2 x
  · obtain rfl := List.mem_singleton.mp mem
    apply ClauseMap.apart_sound
    intro left right
    exact ((h.relations.differentFrom _ _).mp hit) (Eq.trans (Eq.symm left) right)
  · refine ClauseMap.equiv_sound (value i a x) ?_ c mem
    change x = denotTerm i a s ↔ x = denotTerm i a o
    rw [(h.relations.sameAs _ _).mp hit]
  · contradiction

include holds

/-- Every resource in a satisfying interpretation gives a valuation
satisfying all the clauses. No converse model construction is assumed. -/
theorem sound (x : i.idom) : ∀ c ∈ clauses xs, TrueAt (value i a x) c := by
  intro c mem
  simp only [clauses,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_flatMap] at mem
  rcases mem with ((((nominal | (rfl | rfl)) | ⟨t,ht,part⟩) | ⟨e,he,part⟩) | ⟨e,he,part⟩) | types
  · exact NominalClauses.sound h holds x c nominal
  · exact ⟨_,List.mem_cons_self,iff_of_true (h.vocabulary.classes.thing.2 x) rfl⟩
  · exact ⟨_,List.mem_cons_self,
      iff_of_false (h.vocabulary.classes.nothing.2 x) Bool.false_ne_true⟩
  · refine edge_sound h x (s := t.s.toTerm) (q := t.p) (o := t.o) ?_ c part
    obtain ⟨s,_,_⟩ := t
    cases s <;> exact holds _ ht
  · obtain ⟨_,seq,link⟩ := expression_sound holds he
    refine ClauseMap.join_sound (value i a x) ?_ c part
    change icext i x (denotTerm i a e.name) ↔ _
    rw [(BooleanLaws.union h.boolean seq link).member x]
    constructor
    · rintro ⟨t,ht,hx⟩
      exact ⟨(t,true),List.mem_map_of_mem ht,hx⟩
    · rintro ⟨k,hk,hx⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
      exact ⟨t,ht,hx⟩
  · obtain ⟨_,seq,link⟩ := expression_sound holds he
    refine ClauseMap.meet_sound (value i a x) ?_ c part
    change icext i x (denotTerm i a e.name) ↔ _
    rw [(BooleanLaws.intersection h.boolean seq link).member x]
    constructor
    · intro all k hk
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hk
      exact all t ht
    · exact fun all t ht => all (t,true) (List.mem_map_of_mem ht)
  · obtain ⟨⟨s,q,o⟩,ht,rfl⟩ := List.mem_map.mp types
    obtain ⟨hit,eq⟩ := List.mem_filter.mp ht
    change (q == rdfType) = true at eq
    obtain rfl := beq_iff_eq.mp eq
    apply ClauseMap.implies_sound
    intro same
    change x = denotTerm i a s.toTerm at same
    subst x
    cases s <;> exact holds _ hit

#print axioms sound
end L4Factoidal.OWL.RdfBased.PointClauses
