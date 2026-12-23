/-
RDF Semantics (2004), §1.5, and OWL 2 RDF-Based Semantics (2012), Table 5.10.
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The RDF/XML conclusion of New-Feature-DisjointObjectProperties-002
contains an ontology declaration and an AllDifferent group. The graph
below represents all nine triples, with a shared assignment to its
blank nodes. The three IRIs parameterize the entries in document order.
-/
import L4Factoidal.OWL.RdfBased.GroupGraph

namespace L4Factoidal.OWL.RdfBased.DifferentConclusion
open L4Factoidal.RDF RL PropertyGroupWitness
open VocabularyTables (owlOntology)

open GroupGraph (Labels)

def graph (n : Labels) (a b c : WfIri) : GraphDen :=
  GroupGraph.graph n owlAllDifferent a b c

/-- The complete premise with three property declarations and named edges. -/
def premise (n : Labels) (p q r x a b c : WfIri) : GraphDen :=
  GroupGraph.graph n owlAllDisjointProperties p q r ∪
    ({⟨.iri p,rdfType,.iri owlObjectProperty⟩} ∪
     {⟨.iri q,rdfType,.iri owlObjectProperty⟩} ∪
     {⟨.iri r,rdfType,.iri owlObjectProperty⟩} ∪
     {⟨.iri x,p,.iri a⟩} ∪ {⟨.iri x,q,.iri b⟩} ∪ {⟨.iri x,r,.iri c⟩})

variable {i : RDF.Interp} (n : Labels) (a b c : WfIri)

theorem satisfies_iff :
    GraphDen.Satisfies i (graph n a b c) ↔
      (∃ o, icext i o (i.iIri owlOntology)) ∧
      Members i owlAllDifferent [i.iIri a,i.iIri b,i.iIri c] :=
  GroupGraph.satisfies_iff n owlAllDifferent a b c

/-- Under the premise's ontology and property assertions, distinctness
of the objects follows from Table 5.10. The remaining condition is a
reading of their ordered sequence in this very interpretation. -/
theorem reading_iff (h : RelationTables i) {o z s p q r x : i.idom}
    (header : icext i o (i.iIri owlOntology))
    (typed : icext i z (i.iIri owlAllDisjointProperties))
    (link : i.iext (i.iIri owlMembers) z s) (read : SeqIs i s [p,q,r])
    (first : i.iext p x (i.iIri a)) (second : i.iext q x (i.iIri b))
    (third : i.iext r x (i.iIri c)) :
    GraphDen.Satisfies i (graph n a b c) ↔ ∃ t, SeqIs i t [i.iIri a,i.iIri b,i.iIri c] := by
  rw [satisfies_iff,and_iff_right (show ∃ o, icext i o (i.iIri owlOntology) from ⟨o,header⟩)]
  exact (three h typed link read first second third).2.2.2

/-- The premise and conclusion have independent blank-node scopes,
including when they use identical labels. -/
theorem from_premise (h : RelationTables i) {m : Labels} {p q r x : WfIri}
    (sat : GraphDen.Satisfies i (premise m p q r x a b c)) :
    GraphDen.Satisfies i (graph n a b c) ↔ ∃ t, SeqIs i t [i.iIri a,i.iIri b,i.iIri c] := by
  unfold premise at sat
  obtain ⟨⟨_,header⟩,⟨_,_,typed,link,read⟩,_,rest⟩ :=
    GroupGraph.of_union m owlAllDisjointProperties p q r sat
  simp only [GraphDen.HoldsAll,GraphDen.mem_union,GraphDen.mem_singleton,
    or_imp,forall_and,forall_eq,and_assoc] at rest
  obtain ⟨_,_,_,left,mid,right⟩ := rest
  exact reading_iff n a b c h (x := i.iIri x) header typed link read left mid right

#print axioms from_premise
#print axioms satisfies_iff
#print axioms reading_iff
end L4Factoidal.OWL.RdfBased.DifferentConclusion
