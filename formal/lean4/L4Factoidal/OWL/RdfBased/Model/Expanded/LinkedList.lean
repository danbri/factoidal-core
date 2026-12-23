/-
OWL 2 RDF-Based Semantics (2012), Tables 5.2–5.6.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Combine the class collection assignment with the inhabited restriction
relation. Both use the same property extensions. This is a particular
choice of interpretation in a consistency proof.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
import L4Factoidal.OWL.RdfBased.Model.Expanded.Linked

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedList
open L4Factoidal.RDF Spec2004 VocabularyTables

variable {M : Family}

def denote (u : WfIri) : U M := Linked.assign ClassList.denote u

abbrev interp (lit : WfLiteral → U M) : RDF.Interp :=
  { ClassList.interp lit with iIri := denote }

theorem fixed_rdf {u : WfIri} (h : rdfVocabulary u ∨ rdfsVocabulary u) :
    denote (M := M) u = ClassList.denote u := Linked.assign_rdf _ h

theorem fixed_data {u : WfIri} (h : u ∈ datatypeNames ∨ u ∈ facetNames) :
    denote (M := M) u = name u :=
  (Linked.assign_data ClassList.denote h).trans (ClassList.fixed_data h)

#print axioms fixed_rdf
#print axioms fixed_data
end L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedList
