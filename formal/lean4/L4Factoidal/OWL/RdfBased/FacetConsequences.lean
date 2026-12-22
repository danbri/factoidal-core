/-
OWL 2 RDF-Based Semantics, 11 December 2012, Tables 5.3 and 5.7.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Table 5.7 quantifies over IP. In particular, a property need not be
known to denote a facet to satisfy the antecedent. This file isolates
a consequence of the text as printed, without adding a recognition
test to that antecedent.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased.SemanticTables
open L4Factoidal.RDF RL VocabularyTables

variable {i : RDF.Interp} {p : Parameters i} {z d s u : i.idom} {us : List i.idom}
    (h : SemanticTables i p) (base : i.iext (i.iIri owlOnDatatype) z d)
    (decl : i.iext (i.iIri owlWithRestrictions) z s) (seq : SeqIs i s (u :: us))

include h base decl seq

/-- Choose the top object property and the same arbitrary resource
at every position. A nonempty reading supplies position zero. -/
theorem top_as_facet (v : i.idom) :
    icext i (i.iIri owlTopObjectProperty) (i.iIri owlDatatypeProperty) ∧
    icext i v (i.iIri RDFS.rdfsLiteral) ∧
    p.facets.IFS d (i.iIri owlTopObjectProperty) v := by
  have top := h.vocabulary.properties.topObjectProperty
  exact (h.facets z d s (u :: us) seq base decl
    (fun _ => i.iIri owlTopObjectProperty) (fun _ => v)
    (fun _ => top.1) (fun _ => top.2 _ _)).1 0

theorem no_nonliteral {v : i.idom} (outside : ¬ icext i v (i.iIri RDFS.rdfsLiteral)) : False :=
  outside (h.top_as_facet base decl seq v).2.1

theorem no_missing_value {v : i.idom} (excluded : ∀ f, ¬ p.facets.space d f v) : False := by
  obtain ⟨f,_,ok⟩ := (h.top_as_facet base decl seq v).2.2
  exact excluded f ok

#print axioms top_as_facet
#print axioms no_nonliteral
#print axioms no_missing_value
end L4Factoidal.OWL.RdfBased.SemanticTables
