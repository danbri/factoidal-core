/-
OWL 2 RDF-Based Semantics, Tables 5.1–5.3 and 5.8.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Domain and range express upper bounds on the two projections of a
relation. An empty property has every class as domain and as range,
even when two of those classes have disjoint extensions. These laws
require no datatype-map parameters or choice of names for a graph.
-/
import L4Factoidal.OWL.RdfBased.SemanticTables

namespace L4Factoidal.OWL.RdfBased.EmptyRange
open L4Factoidal.RDF RL VocabularyTables

variable {i : RDF.Interp} {p : Parameters i} {x c : i.idom}

/-- The typing premises in both directions of Table 5.8 still apply. -/
theorem bounds (h : RelationTables i)
    (property : icext i x (i.iIri RDFS.rdfProperty))
    (empty : ∀ a b, ¬ i.iext x a b)
    (cls : icext i c (i.iIri RDFS.rdfsClass)) :
    i.iext (i.iIri rdfsDomain) x c ∧ i.iext (i.iIri rdfsRange) x c :=
  ⟨(h.domain _ _).mpr ⟨property,cls,fun a b edge => (empty a b edge).elim⟩,
   (h.range _ _).mpr ⟨property,cls,fun a b edge => (empty a b edge).elim⟩⟩

variable (h : SemanticTables i p) {s t : WfIri}
include h

theorem bottom (name : s = owlBottomDataProperty ∨ s = owlBottomObjectProperty) :
    Member i s RDFS.rdfProperty ∧ ∀ a b, ¬ i.iext (i.iIri s) a b := by
  rcases name with rfl | rfl
  · have data := h.vocabulary.properties.bottomDataProperty
    exact ⟨(h.vocabulary.parts.dataProperty _ data.1).1,data.2⟩
  · exact h.vocabulary.properties.bottomObjectProperty

theorem datatype (name : t ∈ datatypeNames ∨ t = RDFS.rdfsLiteral) :
    Member i t RDFS.rdfsDatatype := by
  rcases name with standard | rfl
  · exact h.vocabulary.datatypes _ standard
  · exact h.vocabulary.classes.literal

/-- A sufficient family of named classes includes all standard
datatypes, the universal and empty classes, and classes of datatypes. -/
theorem cls (name : (t ∈ datatypeNames ∨ t = RDFS.rdfsLiteral) ∨
    t = owlThing ∨ t = owlNothing ∨ t = RDFS.rdfsResource ∨
    t = RDFS.rdfsClass ∨ t = owlClass ∨ t = RDFS.rdfsDatatype ∨ t = owlDataRange) :
    Member i t RDFS.rdfsClass := by
  rcases name with dt | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h.vocabulary.parts.datatype _ (datatype h dt)).1
  · exact h.vocabulary.classes.thing.1
  · exact h.vocabulary.classes.nothing.1
  · exact h.vocabulary.classes.resource.1
  · exact h.vocabulary.classes.rdfsClassMember
  · exact h.vocabulary.classes.cls.1
  · exact h.vocabulary.classes.datatype
  · exact h.vocabulary.classes.dataRange.1

#print axioms bounds
#print axioms bottom
#print axioms datatype
#print axioms cls
end L4Factoidal.OWL.RdfBased.EmptyRange
