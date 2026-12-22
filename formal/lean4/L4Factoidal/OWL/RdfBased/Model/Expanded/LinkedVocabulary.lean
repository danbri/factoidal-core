/-
OWL 2 RDF-Based Semantics, Tables 5.1–5.3. The second interpretation
lets every class be a restriction. The new owl:onProperty extension
contains just the pair (owl:Thing, owl:topObjectProperty).
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Linked
import L4Factoidal.OWL.RdfBased.Model.Expanded.Vocabulary
import L4Factoidal.OWL.RdfBased.Model.Expanded.Shapes

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Linked
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp lit

theorem link (x y : U M) :
    (J).iext ((J).iIri owlOnProperty) x y ↔ x = cls 4 ∧ y = prop 13 :=
  (prop_edge lit 15 x y).trans (restriction_link x y)

private theorem classes (h : Classes I) : Classes J :=
  ⟨h.allDifferent, h.allDisjointClasses, h.allDisjointProperties, h.annotation,
   h.annotationProperty, h.asymmetricProperty, h.axiomClass, h.rdfsClassMember, h.cls,
   h.dataRange, h.datatype, h.datatypeProperty, h.deprecatedClass, h.deprecatedProperty,
   h.functionalProperty, h.inverseFunctionalProperty, h.irreflexiveProperty, h.literal,
   h.namedIndividual, h.negativePropertyAssertion, h.nothing, h.objectProperty, h.ontology,
   h.ontologyProperty, h.property, h.reflexiveProperty, h.resource,
   ⟨h.rdfsClassMember,fun _ h => h⟩, h.symmetricProperty, h.thing, h.transitiveProperty⟩

/-- A domain bound by the old restriction class is also bound by
rdfs:Class, the denotation of owl:Restriction in the new assignment. -/
private theorem relax (c : Classes I) {q t : WfIri}
    (h : VocabularyTables.Property I q RDFS.rdfProperty owlRestriction t) :
    VocabularyTables.Property I q RDFS.rdfProperty RDFS.rdfsClass t := by
  refine ⟨h.1,fun x y xy => ?_⟩
  have both := h.2 x y xy
  exact ⟨c.restriction.2 x both.1,both.2⟩

private theorem propertyTypes (c : Classes I) (h : Properties I) : Properties J := by
  have onP : VocabularyTables.Property J owlOnProperty RDFS.rdfProperty owlRestriction
      RDFS.rdfProperty := by
    refine ⟨(ip lit (prop 15)).mpr ⟨.inl 15,rfl⟩,?_⟩
    intro x y xy
    obtain ⟨rfl,rfl⟩ := (link lit x y).mp xy
    exact ⟨c.thing.1,h.topObjectProperty.1⟩
  have value : VocabularyTables.Property J owlHasValue RDFS.rdfProperty owlRestriction
      RDFS.rdfsResource :=
    ⟨h.equivalentClass.1,fun x y edge => ⟨(h.equivalentClass.2 x y edge).1,c.resource.2 y⟩⟩
  exact ⟨h.equivalentClass, h.annotatedProperty, h.annotatedSource, h.annotatedTarget,
    h.assertionProperty, h.backwardCompatibleWith, h.bottomDataProperty, h.bottomObjectProperty,
    relax lit c h.cardinality, h.comment, h.complementOf, h.datatypeComplementOf, h.deprecated,
    h.differentFrom, h.disjointUnionOf, h.disjointWith, h.distinctMembers, h.equivalentClass,
    h.equivalentProperty, h.hasKey, relax lit c h.hasSelf, value, h.imports, h.incompatibleWith,
    h.intersectionOf, h.inverseOf, h.isDefinedBy, h.label, relax lit c h.maxCardinality,
    relax lit c h.maxQualifiedCardinality, h.members, relax lit c h.minCardinality,
    relax lit c h.minQualifiedCardinality, relax lit c h.onClass, relax lit c h.onDataRange,
    h.onDatatype, h.oneOf, onP, h.priorVersion, h.propertyChainAxiom,
    h.propertyDisjointWith, relax lit c h.qualifiedCardinality, h.sameAs, h.seeAlso,
    h.equivalentClass, h.sourceIndividual, h.targetIndividual, h.targetValue, h.topDataProperty,
    h.topObjectProperty, h.unionOf, h.versionInfo, h.versionIRI, h.withRestrictions⟩

theorem vocabulary (multiple : Bool) : VocabularyTables J multiple := by
  have h := Expanded.vocabulary lit multiple
  refine ⟨⟨h.parts.datatype,h.parts.dataProperty,h.parts.ontologyProperty,h.parts.annotationProperty⟩,
    classes lit h.classes,propertyTypes lit h.classes h.properties,?_,?_,
    fun ok => relax lit h.classes (h.onPropertiesTyping ok)⟩
  · intro u mem
    have eq : (J).iIri u = (I).iIri u := fixed_data (.inl mem)
    unfold Member
    rw [eq]
    exact h.datatypes u mem
  · intro u mem
    have eq : (J).iIri u = (I).iIri u := fixed_data (.inr mem)
    unfold Member
    rw [eq]
    exact h.facets u mem

#print axioms link
#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.Linked
