/-
Clause generation from asserted triples for OWL 2 RDF-Based Semantics
(2012), Tables 5.2, 5.6, 5.8 and 5.12.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

For an existential restriction, a known member of the filler class
can witness membership of the source. For a universal restriction,
membership of the source gives membership of the target in the filler.
Both arguments also apply after reversing an edge along an inverse.
-/
import L4Factoidal.OWL.RdfBased.RestrictionIndex
import L4Factoidal.OWL.RdfBased.NominalClauses

namespace L4Factoidal.OWL.RdfBased.AssertedEdges
open L4Factoidal.RDF RL ClauseCheck RestrictionIndex
open NominalClauses (value)

private def members (xs : List Triple) (c : Term) : List Term :=
  (xs.filter fun t => t.p == rdfType && t.o == c).map (·.s.toTerm)

private def schema (xs : List Triple) : List Triple :=
  xs.filter fun t => t.p == rdfsSubPropertyOf || t.p == owlInverseOf

/-- Check each distinct predicate in each direction once per
restriction. A predicate may give edges in both directions. -/
private def aligned (xs links : List Triple) (ps : List WfIri) (q : Term) : List (Term × Term) :=
  let direct := ps.filter fun p => sub links (.iri p) q
  let reversed := ps.filter fun p => inverse links (.iri p) q
  xs.flatMap fun t =>
    (if t.p ∈ direct then [(t.s.toTerm,t.o)] else []) ++
    (if t.p ∈ reversed then [(t.o,t.s.toTerm)] else [])

private def required (r : Step) : Term := if r.positive then r.filler else r.name

private def consequences (r : Step) (known : List Term) (e : Term × Term) :
    List (Clause (Term × Bool)) :=
  if r.positive then
    if r.filler = .iri owlThing ∨ e.2 ∈ known then
      [ClauseMap.implies (e.1,false) (r.name,true)]
    else []
  else if e.1 ∈ known then
    [ClauseMap.implies (e.2,false) (r.filler,true)]
  else []

/-- Generate implications at an arbitrary point. The subject and
object tests are equality atoms, even for anonymous resources. -/
def clauses (xs : List Triple) : List (Clause (Term × Bool)) :=
  let rs := steps xs
  if rs.isEmpty then [] else
  let links := schema xs
  let ps := (xs.map (·.p)).eraseDups
  rs.flatMap fun r =>
    let known := members xs (required r)
    (aligned xs links ps r.role).flatMap (consequences r known)

variable {xs : List Triple} {i : RDF.Interp} {p : Parameters i}
    {a : BnodeAssignment i.idom} (h : SemanticTables i p)
    (holds : GraphDen.HoldsAll i a (.ofList xs))

include holds

private theorem members_sound {t c : Term} (mem : t ∈ members xs c) :
    icext i (denotTerm i a t) (denotTerm i a c) := by
  simp only [members,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq] at mem
  obtain ⟨⟨s,q,o⟩,⟨edge,rfl,rfl⟩,rfl⟩ := mem
  cases s <;> exact holds _ edge

include h

private theorem aligned_sound {ps : List WfIri} {q : Term} {e : Term × Term}
    (mem : e ∈ aligned xs (schema xs) ps q) :
    i.iext (denotTerm i a q) (denotTerm i a e.1) (denotTerm i a e.2) := by
  have links : GraphDen.HoldsAll i a (.ofList (schema xs)) :=
    fun t hit => holds t (List.mem_filter.mp hit).1
  obtain ⟨⟨s,w,o⟩,ht,row⟩ := List.mem_flatMap.mp mem
  have edge : i.iext (denotTerm i a (.iri w)) (denotTerm i a s.toTerm) (denotTerm i a o) := by
    cases s <;> exact holds _ ht
  rcases List.mem_append.mp row with direct | reversed
  · split at direct
    · rename_i matchP
      obtain rfl := List.mem_singleton.mp direct
      rcases sub_sound links (List.mem_filter.mp matchP).2 with eq | rel
      · exact eq ▸ edge
      · exact ((h.relations.subPropertyOf _ _).mp rel).2.2 _ _ edge
    · contradiction
  · split at reversed
    · rename_i matchP
      obtain rfl := List.mem_singleton.mp reversed
      exact inverse_sound h links (List.mem_filter.mp matchP).2 edge
    · contradiction

private theorem consequences_sound (x : i.idom) {r : Step} {e : Term × Term}
    (mem : r ∈ steps xs)
    (edge : i.iext (denotTerm i a r.role) (denotTerm i a e.1) (denotTerm i a e.2)) :
    ∀ c ∈ consequences r (members xs (required r)) e, TrueAt (value i a x) c := by
  intro c hc
  obtain ⟨onP,filler⟩ := steps_sound holds mem
  unfold consequences required at hc
  split at hc
  · rename_i positive
    simp only [positive,if_true] at hc filler
    split at hc
    · rename_i known
      obtain rfl := List.mem_singleton.mp hc
      have typed : icext i (denotTerm i a e.2) (denotTerm i a r.filler) := by
        rcases known with thing | hit
        · rw [thing]
          exact h.vocabulary.classes.thing.2 _
        · exact members_sound holds hit
      apply ClauseMap.implies_sound
      intro atSource
      change x = denotTerm i a e.1 at atSource
      subst x
      exact ModalWitness.edge_some h onP filler edge typed
    · contradiction
  · rename_i negative
    simp only [if_neg negative] at hc filler
    split at hc
    · rename_i known
      obtain rfl := List.mem_singleton.mp hc
      apply ClauseMap.implies_sound
      intro atTarget
      change x = denotTerm i a e.2 at atTarget
      subst x
      exact ModalWitness.edge_all h onP filler edge (members_sound holds known)
    · contradiction

theorem sound (x : i.idom) : ∀ c ∈ clauses xs, TrueAt (value i a x) c := by
  intro c hc
  simp only [clauses] at hc
  split at hc
  · contradiction
  obtain ⟨r,mem,part⟩ := List.mem_flatMap.mp hc
  obtain ⟨e,hit,conclusion⟩ := List.mem_flatMap.mp part
  exact consequences_sound h holds x (e := e) mem (aligned_sound h holds hit) c conclusion

#print axioms sound
end L4Factoidal.OWL.RdfBased.AssertedEdges
