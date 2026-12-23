/-
RDF Concepts (2004) §5.1, RDF Semantics (2004) §3.1,
OWL 2 RDF-Based Semantics (2012) §4.2 and Tables 5.1 and 5.13.
https://www.w3.org/TR/2004/REC-rdf-concepts-20040210/#section-XMLLiteral
https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#RDFINTERP
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The result concerns interpreted lexical forms. It requires no
assumption that an input document was canonicalised by a parser.
-/
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF Spec2004 RL

namespace Rdf2004.Interpretation

variable {A : Type} {D : Specification A} {multiple : Bool} {v : Vocabulary}
    {i : RDF.Interp} {l : Assignment i} {p : Parameters i} {embed : A → i.idom}
    (sem : Interpretation D multiple v l p embed) {q x : i.idom} {s t : String}
include sem

/-- An ill-typed XML literal denotes outside LV. An edge of a
datatype property must end inside LV. Thus this occurrence has
a defined XML value, regardless of the choice of lexical test. -/
theorem xml_data_value (data : icext i q (i.iIri owlDatatypeProperty))
    (covered : v.typed ⟨s,rdfXMLLiteral⟩)
    (edge : i.iext q x (l.typed ⟨s,rdfXMLLiteral⟩)) :
    D.data.xml (i := i) embed s = some (l.typed ⟨s,rdfXMLLiteral⟩) := by
  cases read : D.data.xml (i := i) embed s with
  | none =>
    exact ((sem.rdf.illTyped s covered read).1
      ((sem.tables.vocabulary.parts.dataProperty q data).2 _ _ edge)).elim
  | some y => exact congrArg some (sem.rdf.wellTyped s covered y read).1.symm

/-- The RDF 2004 lexical-to-value map for XML literals is injective
on its domain. No such conclusion holds for datatypes in general. -/
theorem functional_xml (data : icext i q (i.iIri owlDatatypeProperty))
    (func : icext i q (i.iIri owlFunctionalProperty))
    (cs : v.typed ⟨s,rdfXMLLiteral⟩) (ct : v.typed ⟨t,rdfXMLLiteral⟩)
    (left : i.iext q x (l.typed ⟨s,rdfXMLLiteral⟩))
    (right : i.iext q x (l.typed ⟨t,rdfXMLLiteral⟩)) : s = t := by
  have eq := ((sem.tables.properties.functional q).mp func).2 _ _ _ left right
  exact sem.rdf.xmlInjective s t _ cs ct (sem.xml_data_value data cs left)
    ((sem.xml_data_value data ct right).trans (congrArg some eq.symm))

end Rdf2004.Interpretation

#print axioms Rdf2004.Interpretation.xml_data_value
#print axioms Rdf2004.Interpretation.functional_xml
end L4Factoidal.OWL.RdfBased
