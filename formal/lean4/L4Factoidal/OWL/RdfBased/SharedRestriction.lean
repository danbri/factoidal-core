/-
OWL 2 RDF-Based Semantics (2012), Tables 5.6, 5.8, 5.9 and 5.13.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A restriction with several owl:onProperty values can directly describe
the common domain of functional properties. The graph argument is a
set. No premise has to be recognised as an OWL DL expression.
-/
import L4Factoidal.OWL.RdfBased.RestrictionTables
import L4Factoidal.OWL.RdfBased.RelationTables
import L4Factoidal.OWL.RdfBased.PropertyTables

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF RL

variable {i : RDF.Interp} {nn : NonnegativeValues i}
  (roles : PropertyTables i) (rel : RelationTables i) (restr : RestrictionTables i nn)

include roles rel restr in
theorem constant_on_domain {p d v : i.idom}
    (funct : icext i p (i.iIri owlFunctionalProperty))
    (dom : i.iext (i.iIri rdfsDomain) p d)
    (onP : i.iext (i.iIri owlOnProperty) d p)
    (fixed : i.iext (i.iIri owlHasValue) d v) (x y : i.idom) :
    i.iext p x y ↔ icext i x d ∧ y = v := by
  have value := restr.hasValue d v p fixed onP x
  constructor
  · intro edge
    have mem := ((rel.domain p d).mp dom).2.2 x y edge
    exact ⟨mem, ((roles.functional p).mp funct).2 x y v edge (value.mp mem)⟩
  · rintro ⟨mem,rfl⟩
    exact value.mp mem

/-- The subset of the tables needed by the graph theorem. -/
def SharedRestrictionConditions (i : RDF.Interp) : Prop :=
  PropertyTables i ∧ RelationTables i ∧ ∃ nn, RestrictionTables i nn

/-- The premise can have extra triples. The class may be anonymous,
and every mention of it below uses the same assignment. -/
theorem sharedRestriction_entails {g : GraphDen} {p q : WfIri} {d : Subject} {v : Term}
    (fp : (⟨.iri p,rdfType,.iri owlFunctionalProperty⟩ : Triple) ∈ g)
    (fq : (⟨.iri q,rdfType,.iri owlFunctionalProperty⟩ : Triple) ∈ g)
    (dp : (⟨.iri p,rdfsDomain,d.toTerm⟩ : Triple) ∈ g)
    (dq : (⟨.iri q,rdfsDomain,d.toTerm⟩ : Triple) ∈ g)
    (op : (⟨d,owlOnProperty,.iri p⟩ : Triple) ∈ g)
    (oq : (⟨d,owlOnProperty,.iri q⟩ : Triple) ∈ g)
    (fixed : (⟨d,owlHasValue,v⟩ : Triple) ∈ g) :
    GraphDen.EntailsUnder SharedRestrictionConditions g {⟨.iri p,owlEquivalentProperty,.iri q⟩} := by
  rintro i ⟨props,rels,nn,rules⟩ ⟨a,hg⟩
  have dom (r : WfIri) (h : (⟨.iri r,rdfsDomain,d.toTerm⟩ : Triple) ∈ g) :
      i.iext (i.iIri rdfsDomain) (i.iIri r) (denotSubject i a d) := by
    cases d <;> exact hg _ h
  refine ⟨a, ?_⟩
  intro t ht
  rw [(GraphDen.mem_singleton _ _).mp ht]
  apply (rels.equivalentProperty (i.iIri p) (i.iIri q)).mpr
  refine ⟨((rels.domain _ _).mp (dom p dp)).1, ((rels.domain _ _).mp (dom q dq)).1, ?_⟩
  intro x y
  have hv : i.iext (i.iIri owlHasValue) (denotSubject i a d) (denotTerm i a v) := hg _ fixed
  exact (constant_on_domain props rels rules (hg _ fp) (dom p dp) (hg _ op) hv x y).trans
    (constant_on_domain props rels rules (hg _ fq) (dom q dq) (hg _ oq) hv x y).symm

#print axioms constant_on_domain
#print axioms sharedRestriction_entails
end L4Factoidal.OWL.RdfBased
