/-
OWL 2 RDF-Based Semantics (2012), Tables 4.1 and 5.1–5.3.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

In this interpretation all resources are literal values, every
class is a datatype, and every property is a data property.
The interpretation of each mapped datatype remains fixed.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListVocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.TableEdges

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp lit

theorem literal (x : U M) : icext J x ((J).iIri RDFS.rdfsLiteral) :=
  ClassList.universal lit x

private theorem parts (h : Parts I) : Parts J :=
  ⟨fun _ c => ⟨c,fun x _ => literal lit x⟩,
   fun _ p => ⟨p,fun _ y _ => literal lit y⟩,
   h.ontologyProperty,h.annotationProperty⟩

private theorem classes (h : Classes I) : Classes J :=
  ⟨h.allDifferent, h.allDisjointClasses, h.allDisjointProperties, h.annotation,
   h.annotationProperty, h.asymmetricProperty, h.axiomClass, h.rdfsClassMember, h.cls,
   ⟨h.rdfsClassMember,fun _ => Iff.rfl⟩, h.rdfsClassMember, h.property,
   h.deprecatedClass, h.deprecatedProperty,
   h.functionalProperty, h.inverseFunctionalProperty, h.irreflexiveProperty, h.thing.1,
   h.namedIndividual, h.negativePropertyAssertion, h.nothing, h.objectProperty, h.ontology,
   h.ontologyProperty, h.property, h.reflexiveProperty, h.resource, h.restriction,
   h.symmetricProperty, h.thing, h.transitiveProperty⟩

/-- The two universal properties now agree. The range of a comment
or label can be widened to all resources. The datatype restrictions
have no defining links in this interpretation. -/
private theorem propertyTypes (h : Properties I) : Properties J :=
  ⟨h.allValuesFrom, h.annotatedProperty, h.annotatedSource, h.annotatedTarget,
   h.assertionProperty, h.backwardCompatibleWith, h.bottomObjectProperty, h.bottomObjectProperty,
   h.cardinality, ⟨h.comment.1,fun x y _ => ⟨literal lit x,literal lit y⟩⟩, h.complementOf,
   ⟨h.datatypeComplementOf.1,fun x y e => (no_link lit x y e).elim⟩, h.deprecated,
   h.differentFrom, h.disjointUnionOf, h.disjointWith, h.distinctMembers, h.equivalentClass,
   h.equivalentProperty, h.hasKey, h.hasSelf, h.hasValue, h.imports, h.incompatibleWith,
   h.intersectionOf, h.inverseOf, h.isDefinedBy,
   ⟨h.label.1,fun x y _ => ⟨literal lit x,literal lit y⟩⟩, h.maxCardinality,
   h.maxQualifiedCardinality, h.members, h.minCardinality, h.minQualifiedCardinality, h.onClass,
   ⟨h.onDataRange.1,fun x y e => (no_link lit x y e).elim⟩,
   ⟨h.onDatatype.1,fun x y e => (no_link lit x y e).elim⟩, h.oneOf, h.onProperty,
   h.priorVersion, h.propertyChainAxiom, h.propertyDisjointWith, h.qualifiedCardinality,
   h.sameAs, h.seeAlso, h.someValuesFrom, h.sourceIndividual, h.targetIndividual, h.targetIndividual,
   ⟨h.topObjectProperty.1,fun x y => iff_of_true (h.topObjectProperty.2 x y) (literal lit y)⟩,
   h.topObjectProperty, h.unionOf, h.versionInfo, h.versionIRI,
   ⟨h.withRestrictions.1,fun x y e => (no_link lit x y e).elim⟩⟩

theorem vocabulary (multiple : Bool) : VocabularyTables J multiple := by
  have h := ClassList.vocabulary lit multiple
  refine ⟨parts lit h.parts,classes lit h.classes,propertyTypes lit h.properties,
    ?_,?_,h.onPropertiesTyping⟩
  · intro u mem
    have eq : (J).iIri u = (I).iIri u :=
      (fixed_data (.inl mem)).trans (ClassList.fixed_data (.inl mem)).symm
    unfold Member
    rw [eq]
    exact (h.parts.datatype _ (h.datatypes u mem)).1
  · intro u mem
    have eq : (J).iIri u = (I).iIri u :=
      (fixed_data (.inr mem)).trans (ClassList.fixed_data (.inr mem)).symm
    unfold Member
    rw [eq]
    exact (h.parts.dataProperty _ (h.facets u mem)).1

#print axioms literal
#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.AllValues
