/-
OWL 2 RDF-Based Semantics (2012), Tables 5.1–5.3.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The class-list interpretation supplies the disjoint group markers and
list ranges. The linked interpretation supplies the restriction domains
and the interpretations of the three filler predicates.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedList
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedVocabulary

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedList
open L4Factoidal.RDF VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)
local notation "C" => ClassList.interp lit
local notation "L" => Linked.interp lit
local notation "J" => interp lit

private theorem classes (c : Classes C) (l : Classes L) : Classes J :=
  ⟨c.allDifferent, c.allDisjointClasses, c.allDisjointProperties, c.annotation,
   c.annotationProperty, c.asymmetricProperty, c.axiomClass, c.rdfsClassMember, c.cls,
   c.dataRange, c.datatype, c.datatypeProperty, c.deprecatedClass, c.deprecatedProperty,
   c.functionalProperty, c.inverseFunctionalProperty, c.irreflexiveProperty, c.literal,
   c.namedIndividual, c.negativePropertyAssertion, c.nothing, c.objectProperty, c.ontology,
   c.ontologyProperty, c.property, c.reflexiveProperty, c.resource, l.restriction,
   c.symmetricProperty, c.thing, c.transitiveProperty⟩

private theorem propertyTypes (c : Properties C) (l : Properties L) : Properties J :=
  ⟨l.allValuesFrom, c.annotatedProperty, c.annotatedSource, c.annotatedTarget,
   c.assertionProperty, c.backwardCompatibleWith, c.bottomDataProperty, c.bottomObjectProperty,
   l.cardinality, c.comment, c.complementOf, c.datatypeComplementOf, c.deprecated,
   c.differentFrom, c.disjointUnionOf, c.disjointWith, c.distinctMembers, c.equivalentClass,
   c.equivalentProperty, c.hasKey, l.hasSelf, l.hasValue, c.imports, c.incompatibleWith,
   c.intersectionOf, c.inverseOf, c.isDefinedBy, c.label, l.maxCardinality,
   l.maxQualifiedCardinality, c.members, l.minCardinality, l.minQualifiedCardinality,
   l.onClass, l.onDataRange, c.onDatatype, c.oneOf, l.onProperty, c.priorVersion,
   c.propertyChainAxiom, c.propertyDisjointWith, l.qualifiedCardinality, c.sameAs, c.seeAlso,
   l.someValuesFrom, c.sourceIndividual, c.targetIndividual, c.targetValue, c.topDataProperty,
   c.topObjectProperty, c.unionOf, c.versionInfo, c.versionIRI, c.withRestrictions⟩

/-- Vocabulary conditions.
Says: the combined interpretation satisfies all three vocabulary tables
in either mode for owl:onProperties.
Does not say: enabling tuple restrictions forces an owl:onProperties edge. -/
theorem vocabulary (multiple : Bool) : VocabularyTables J multiple := by
  have c := ClassList.vocabulary lit multiple
  have l := Linked.vocabulary lit multiple
  refine ⟨⟨c.parts.datatype,c.parts.dataProperty,c.parts.ontologyProperty,c.parts.annotationProperty⟩,
    classes lit c.classes l.classes,propertyTypes lit c.properties l.properties,?_,?_,?_⟩
  · intro u mem
    have eq : (J).iIri u = (C).iIri u := (fixed_data (.inl mem)).trans (ClassList.fixed_data (.inl mem)).symm
    unfold Member
    rw [eq]
    exact c.datatypes u mem
  · intro u mem
    have eq : (J).iIri u = (C).iIri u := (fixed_data (.inr mem)).trans (ClassList.fixed_data (.inr mem)).symm
    unfold Member
    rw [eq]
    exact c.facets u mem
  · intro enabled
    have row := l.onPropertiesTyping enabled
    exact ⟨row.1,fun x y edge => ⟨(row.2 x y edge).1,ClassList.universal lit y⟩⟩

#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.LinkedList
