/-
Projection of OWL 2 RDF-Based Semantics §§5.1–5.3 and 5.8 to the
vocabulary rows used by the legacy rule client. The client includes
rdf:List among the classes and owl:onProperties among the properties.
Their respective prerequisites are explicit below.
-/
import L4Factoidal.OWL.RdfBased.Spec
import L4Factoidal.OWL.RdfBased.SemanticTables
import L4Factoidal.RDF.Spec2004

namespace L4Factoidal.OWL.RdfBased.Legacy
open RDF

variable {i : RDF.Interp} {p : Parameters i}

/-- The last class row follows from the RDFS §4.1 domain axiom for
rdf:first and the domain condition in Table 5.8. The rdfs:Literal
row uses IDC ⊆ IC in Table 5.1. -/
theorem vocabClasses_of_tables {v : Spec2004.Vocabulary} {l : Spec2004.Assignment i}
    {xml : String → Option i.idom} (rdf : Spec2004.Rdfs v l xml) (h : SemanticTables i p) :
    CondVocabClasses i := by
  obtain ⟨_,axioms⟩ := rdf.schemaAxioms
  have dom : i.iext (i.iIri RDFS.rdfsDomain) (i.iIri RDFS.rdfFirst) (i.iIri RDFS.rdfList) :=
    axioms _ ((Spec2004.mem_rdfsAxioms RDFS.rdfFirst RDFS.rdfsDomain RDFS.rdfList).mpr
      (.inl (by decide +kernel)))
  have c := h.vocabulary.classes
  simp only [CondVocabClasses, vocabClasses, List.forall_mem_cons]
  exact ⟨c.allDifferent, c.allDisjointClasses, c.allDisjointProperties, c.annotation,
    c.annotationProperty, c.asymmetricProperty.1, c.axiomClass, c.rdfsClassMember, c.cls.1,
    c.dataRange.1, c.datatype, c.datatypeProperty, c.deprecatedClass.1,
    c.deprecatedProperty.1, c.functionalProperty.1, c.inverseFunctionalProperty.1,
    c.irreflexiveProperty.1, (h.vocabulary.parts.datatype _ c.literal).1, c.namedIndividual,
    c.negativePropertyAssertion, c.nothing.1, c.objectProperty.1, c.ontology,
    c.ontologyProperty, c.property, c.reflexiveProperty.1, c.resource.1, c.restriction.1,
    c.symmetricProperty.1, c.thing.1, c.transitiveProperty.1,
    ((h.relations.domain _ _).mp dom).2.1, List.forall_mem_nil _⟩

/-- The two directions of each equality are extension inclusions,
without identifying the denotations of the class names. -/
theorem extSub_of_tables (h : SemanticTables i p) : CondExtSub i := by
  have c := h.vocabulary.classes
  have parts := h.vocabulary.parts
  simp only [CondExtSub, extSubTable, List.forall_mem_cons]
  exact ⟨c.asymmetricProperty.2, c.deprecatedProperty.2, c.functionalProperty.2,
    c.inverseFunctionalProperty.2, c.irreflexiveProperty.2, c.reflexiveProperty.2,
    c.symmetricProperty.2, c.transitiveProperty.2, c.deprecatedClass.2, c.restriction.2,
    fun x => (c.cls.2 x).mp, fun x => (c.cls.2 x).mpr,
    fun x => (c.dataRange.2 x).mp, fun x => (c.dataRange.2 x).mpr,
    fun x => (c.objectProperty.2 x).mp, fun x => (c.objectProperty.2 x).mpr,
    fun x _ => c.resource.2 x, fun x _ => c.thing.2 x,
    fun x hx => (parts.datatype x hx).1, fun x hx => (parts.dataProperty x hx).1,
    fun x hx => (parts.ontologyProperty x hx).1, parts.annotationProperty, List.forall_mem_nil _⟩

/-- The three version links each occupy two rows in the client.
Their domain and range constraints apply in both rows. -/
theorem vocabProps_for (h : SemanticTables i p) (multiple : Bool)
    (enabled : multiple = true → p.tuples.isSome = true) :
    CondVocabProps i multiple := by
  have v := h.vocabulary.properties
  simp only [CondVocabProps, vocabPropRows, List.forall_mem_append, List.forall_mem_cons]
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact ⟨v.allValuesFrom, v.annotatedProperty, v.annotatedSource, v.annotatedTarget,
    v.assertionProperty, v.backwardCompatibleWith.1,
    ⟨v.backwardCompatibleWith.2, v.backwardCompatibleWith.1.2⟩,
    v.comment, v.complementOf, v.datatypeComplementOf, v.deprecated, v.differentFrom,
    v.disjointUnionOf, v.disjointWith, v.distinctMembers, v.equivalentClass,
    v.equivalentProperty, v.hasKey, v.hasSelf, v.hasValue, v.imports, v.incompatibleWith.1,
    ⟨v.incompatibleWith.2, v.incompatibleWith.1.2⟩, v.intersectionOf, v.inverseOf,
    v.isDefinedBy, v.label, v.members, v.onClass, v.onDataRange, v.onDatatype, v.oneOf,
    v.onProperty, List.forall_mem_nil _⟩
  · split
    · exact List.forall_mem_cons.mpr
        ⟨h.vocabulary.onPropertiesTyping (enabled (by assumption)), List.forall_mem_nil _⟩
    · exact List.forall_mem_nil _
  · exact ⟨v.priorVersion.1,
    ⟨v.priorVersion.2, v.priorVersion.1.2⟩, v.propertyChainAxiom, v.propertyDisjointWith,
    v.sameAs, v.seeAlso, v.someValuesFrom, v.sourceIndividual, v.targetIndividual,
    v.targetValue, v.unionOf, v.versionInfo, v.versionIRI, v.withRestrictions,
    List.forall_mem_nil _⟩

theorem vocabProps_of_tables (h : SemanticTables i p) (enabled : p.tuples.isSome = true) :
    CondVocabProps i := vocabProps_for h true (fun _ => enabled)

#print axioms vocabProps_for
#print axioms vocabClasses_of_tables
#print axioms extSub_of_tables
#print axioms vocabProps_of_tables

end L4Factoidal.OWL.RdfBased.Legacy
