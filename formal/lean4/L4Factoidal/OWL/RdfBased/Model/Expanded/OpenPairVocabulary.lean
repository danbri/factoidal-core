/-
OWL 2 RDF-Based Semantics, Tables 5.1–5.3.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The list predicates have new denotations. The class of lists still
contains every resource. The datatype and facet names continue to
denote the resources of the supplied joint datatype map.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
import L4Factoidal.OWL.RdfBased.Model.Expanded.AllValuesVocabulary

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
local notation "I" => AllValues.interp lit
local notation "K" => MinimumRole.interp n lit
local notation "J" => interp n lit

/-- Class typing for Table 5.2.
Says: this interpretation assigns the class of classes to owl:Restriction.
Does not say: every interpretation makes every class a restriction. -/
private theorem classes (h : Classes I) : Classes J :=
  ⟨h.allDifferent, h.allDisjointClasses, h.allDisjointProperties, h.annotation,
   h.annotationProperty, h.asymmetricProperty, h.axiomClass, h.rdfsClassMember, h.cls,
   h.dataRange, h.datatype, h.datatypeProperty, h.deprecatedClass, h.deprecatedProperty,
   h.functionalProperty, h.inverseFunctionalProperty, h.irreflexiveProperty, h.literal,
   h.namedIndividual, h.negativePropertyAssertion, h.nothing, h.objectProperty, h.ontology,
   h.ontologyProperty, h.property, h.reflexiveProperty, h.resource,
   ⟨h.rdfsClassMember,fun _ h => h⟩, h.symmetricProperty, h.thing, h.transitiveProperty⟩

/-- Property typing for Table 5.3.
Says: the class equivalence, union and number relations meet the
bounds for allValuesFrom, oneOf and minCardinality respectively.
Does not say: these typing bounds imply the restrictions in Table 5.6. -/
private theorem propertyTypes (h : Properties K) (a : Properties I)
    (m : Properties (MaximumRole.interp n lit)) : Properties J :=
  ⟨h.equivalentClass, h.annotatedProperty, h.annotatedSource, h.annotatedTarget,
   h.assertionProperty, h.backwardCompatibleWith, h.bottomObjectProperty, h.bottomObjectProperty,
   h.maxQualifiedCardinality, a.comment, h.complementOf, a.datatypeComplementOf, h.deprecated,
   h.differentFrom, h.disjointUnionOf, h.disjointWith, h.distinctMembers, h.equivalentClass,
   h.equivalentProperty, h.hasKey, h.hasSelf, h.hasValue, h.imports, h.incompatibleWith,
   h.intersectionOf, h.inverseOf, h.isDefinedBy, a.label, h.maxQualifiedCardinality,
   h.maxQualifiedCardinality, h.members, m.maxQualifiedCardinality,
   h.minQualifiedCardinality, h.onClass, h.onClass, a.onDatatype, h.unionOf, h.onProperty,
   h.priorVersion, h.propertyChainAxiom, h.propertyDisjointWith, h.qualifiedCardinality,
   h.sameAs, h.seeAlso, h.someValuesFrom, h.sourceIndividual, h.targetIndividual, h.targetIndividual,
   ⟨h.topObjectProperty.1,fun x y => iff_of_true (h.topObjectProperty.2 x y) (AllValues.literal lit y)⟩,
   h.topObjectProperty, h.unionOf, h.versionInfo, h.versionIRI, a.withRestrictions⟩

/-- Vocabulary witness.
Says: the vocabulary conditions hold with either setting of owl:onProperties.
Does not say: the class expression conditions follow from vocabulary typing. -/
theorem vocabulary (multiple : Bool) : VocabularyTables J multiple := by
  have a := AllValues.vocabulary lit multiple
  have h := MinimumRole.vocabulary n lit multiple
  have m := MaximumRole.vocabulary n lit multiple
  refine ⟨⟨a.parts.datatype,fun _ p => ⟨p,fun _ y _ => AllValues.literal lit y⟩,
      h.parts.ontologyProperty,a.parts.annotationProperty⟩,
    classes n lit a.classes, propertyTypes n lit h.properties a.properties m.properties,
    ?_,?_,h.onPropertiesTyping⟩
  · intro u mem
    have eq : (J).iIri u = (I).iIri u :=
      (fixed_data (.inl mem)).trans (AllValues.fixed_data (.inl mem)).symm
    unfold Member
    rw [eq]
    exact a.datatypes u mem
  · intro u mem
    have eq : (J).iIri u = (I).iIri u :=
      (fixed_data (.inr mem)).trans (AllValues.fixed_data (.inr mem)).symm
    unfold Member
    rw [eq]
    exact a.facets u mem

#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
