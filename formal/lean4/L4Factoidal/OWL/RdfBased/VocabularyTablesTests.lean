/-
Proof controls for OWL 2 RDF-Based Semantics Tables 5.1–5.3.
-/
import L4Factoidal.OWL.RdfBased.VocabularyTables

namespace L4Factoidal.OWL.RdfBased.VocabularyTablesTests

open L4Factoidal.RDF L4Factoidal.OWL.RL VocabularyTables
open L4Factoidal.RDFS (rdfsClass rdfsLiteral rdfProperty rdfsResource rdfList)

#guard datatypeNames.length == 33
#guard datatypeNames.eraseDups.length == 33
#guard facetNames.length == 9
#guard facetNames.eraseDups.length == 9
#guard datatypeNames.contains rdfXMLLiteral
#guard datatypeNames.contains ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral", rfl⟩
#guard !datatypeNames.contains rdfLangString
#guard facetNames.contains ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#langRange", rfl⟩

variable {i : Interp} {b : Bool} (h : VocabularyTables i b)

example (enabled : VocabularyTables i true) : VocabularyTables i false :=
  (with_onProperties_iff.mp enabled).1

example (enabled : VocabularyTables i true) {x s : i.idom}
    (e : i.iext (i.iIri owlOnProperties) x s) :
    icext i x (i.iIri owlRestriction) ∧ icext i s (i.iIri rdfList) :=
  (enabled.onPropertiesTyping rfl).2 x s e

include h

example {x y : i.idom} (e : i.iext (i.iIri owlTargetValue) x y) :
    icext i x (i.iIri owlNegativePropertyAssertion) ∧ icext i y (i.iIri rdfsLiteral) :=
  h.properties.targetValue.2 x y e

example {x y : i.idom} (e : i.iext (i.iIri owlMinQualifiedCardinality) x y) :
    icext i x (i.iIri owlClass) ∧ icext i y (i.iIri xsdNonNegativeInteger) := by
  obtain ⟨r, n⟩ := h.properties.minQualifiedCardinality.2 x y e
  exact ⟨h.condRestrictionSubclassOfClass x r, n⟩

example {x d : i.idom} (e : i.iext (i.iIri owlOnDataRange) x d) {y : i.idom}
    (m : icext i y d) : icext i y (i.iIri rdfsLiteral) :=
  (h.parts.datatype d (h.properties.onDataRange.2 x d e).2).2 y m

example (x : i.idom) {y : i.idom} (v : icext i y (i.iIri rdfsLiteral)) :
    i.iext (i.iIri owlTopDataProperty) x y :=
  (h.properties.topDataProperty.2 x y).mpr v

example (x : i.idom) {y : i.idom} (e : i.iext (i.iIri owlTopDataProperty) x y) :
    icext i y (i.iIri rdfsLiteral) :=
  (h.properties.topDataProperty.2 x y).mp e

example (x y : i.idom) : ¬ i.iext (i.iIri owlBottomDataProperty) x y :=
  h.properties.bottomDataProperty.2 x y

example : Member i owlPriorVersion owlOntologyProperty ∧
    Member i owlPriorVersion owlAnnotationProperty ∧ Member i owlPriorVersion rdfProperty :=
  ⟨h.properties.priorVersion.1.1, h.properties.priorVersion.2,
   h.parts.annotationProperty _ h.properties.priorVersion.2⟩

example (f : WfIri) (hf : f ∈ facetNames) :
    Member i f owlObjectProperty :=
  (h.classes.objectProperty.2 _).mpr (h.parts.dataProperty _ (h.facets f hf)).1

-- Some distinctness follows from incompatible extensions even without
-- an assumption that the interpretation of all names is injective.
example : i.iIri owlThing ≠ i.iIri owlNothing := by
  intro eq
  exact h.classes.nothing.2 i.idomWit (eq ▸ h.classes.thing.2 i.idomWit)

example : i.iIri owlTopObjectProperty ≠ i.iIri owlBottomObjectProperty := by
  intro eq
  exact h.properties.bottomObjectProperty.2 i.idomWit i.idomWit
    (eq ▸ h.properties.topObjectProperty.2 i.idomWit i.idomWit)

end L4Factoidal.OWL.RdfBased.VocabularyTablesTests
