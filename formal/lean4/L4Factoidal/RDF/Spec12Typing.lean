/-
RDF 1.2 Semantics §§8–9, Candidate Recommendation Draft 10 December 2026.
https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/

The consequences of the typing conditions used by rdfD1, rdfs14 and
rdfs14a. The value-space and proposition conditions below state where
these hypotheses come from. These are selected conditions on models.
They do not suffice to characterise RDF or RDFS entailment.
-/
import L4Factoidal.RDF.Spec12
import L4Factoidal.RDFS.Vocabulary

namespace L4Factoidal.RDF.Spec12
open L4Factoidal.RDFS

structure Typing (i : Model) (D : WfIri → Prop) (props : Bool) : Prop where
  literal : ∀ (l : WfLiteral) x, D l.val.datatype → i.IL l = some x →
    i.IEXT (i.IS rdfType) x (i.IS l.val.datatype)
  typeProperty : i.IP (i.IS rdfType)
  proposition : props = true → ∀ v, Proposition i v →
    i.IEXT (i.IS rdfType) v (i.IS rdfsProposition)

end L4Factoidal.RDF.Spec12
