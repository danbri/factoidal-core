/-
Typing the collection interpretation, OWL 2 RDF-Based Tables 5.1–5.3.
rdf:List has the universal extension here. The seven checked RDF rows
in the ground interpretation justify its additional RDF obligations.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListEdges
import L4Factoidal.OWL.RdfBased.Model.Expanded.Vocabulary

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
open L4Factoidal.RDF RL VocabularyTables

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => model M lit
local notation "J" => interp lit

theorem universal (x : U M) : icext J x (cls 4) :=
  (classOf lit 4 x).mpr (all_members x)

theorem isClass (k : Kind) : icext J (cls k) (cls 0) :=
  (ic lit _).mpr (.inl ⟨k,rfl⟩)

theorem isProperty (k : Pred) : icext J (prop k) (cls 1) :=
  (ip lit _).mpr ⟨.inl k,rfl⟩

private theorem classes (h : Classes I) : Classes J :=
  ⟨h.allDifferent, isClass lit 0, isClass lit 1, h.annotation,
   h.annotationProperty, h.asymmetricProperty, h.axiomClass, h.rdfsClassMember, h.cls,
   h.dataRange, h.datatype, h.datatypeProperty, h.deprecatedClass, h.deprecatedProperty,
   h.functionalProperty, h.inverseFunctionalProperty, h.irreflexiveProperty, h.literal,
   h.namedIndividual, h.negativePropertyAssertion, h.nothing, h.objectProperty, h.ontology,
   h.ontologyProperty, h.property, h.reflexiveProperty, h.resource, h.restriction,
   h.symmetricProperty, h.thing, h.transitiveProperty⟩

private theorem relax {q t : WfIri}
    (h : VocabularyTables.Property I q RDFS.rdfProperty t RDFS.rdfList) :
    VocabularyTables.Property I q RDFS.rdfProperty t RDFS.rdfsResource :=
  ⟨h.1,fun x y xy => ⟨(h.2 x y xy).1,universal lit y⟩⟩

private theorem propertyTypes (h : Properties I) : Properties J := by
  have meet : VocabularyTables.Property J owlIntersectionOf RDFS.rdfProperty RDFS.rdfsClass
      RDFS.rdfList := by
    refine ⟨isProperty lit 27,?_⟩
    intro z s hit
    rcases (inter lit _ _).mp hit with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨isClass lit 4,universal lit s⟩
    · exact ⟨isClass lit 5,universal lit s⟩
  have join : VocabularyTables.Property J owlUnionOf RDFS.rdfProperty RDFS.rdfsClass
      RDFS.rdfList := by
    refine ⟨isProperty lit 28,?_⟩
    intro z s hit
    rcases (union lit _ _).mp hit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨isClass lit 5,universal lit s⟩
    · exact ⟨isClass lit 4,universal lit s⟩
    · exact ⟨isClass lit 1,universal lit s⟩
  have dj : VocabularyTables.Property J owlDisjointUnionOf RDFS.rdfProperty RDFS.rdfsClass
      RDFS.rdfList := by
    refine ⟨isProperty lit 29,?_⟩
    intro z s hit
    rcases (disjointUnion lit _ _).mp hit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact ⟨isClass lit 5,universal lit s⟩
    · exact ⟨isClass lit 4,universal lit s⟩
    · exact ⟨isClass lit 1,universal lit s⟩
  have group : VocabularyTables.Property J owlMembers RDFS.rdfProperty RDFS.rdfsResource
      RDFS.rdfList :=
    ⟨isProperty lit 30,fun x y _ => ⟨universal lit x,universal lit y⟩⟩
  exact ⟨h.allValuesFrom, h.annotatedProperty, h.annotatedSource, h.annotatedTarget,
    h.assertionProperty, h.backwardCompatibleWith, h.bottomDataProperty, h.bottomObjectProperty,
    h.cardinality, h.comment, h.complementOf, h.datatypeComplementOf, h.deprecated,
    h.differentFrom, dj, h.disjointWith, group, h.equivalentClass,
    h.equivalentProperty, relax lit h.hasKey, h.hasSelf, h.hasValue, h.imports, h.incompatibleWith,
    meet, h.inverseOf, h.isDefinedBy, h.label, h.maxCardinality, h.maxQualifiedCardinality,
    group, h.minCardinality, h.minQualifiedCardinality, h.onClass, h.onDataRange, h.onDatatype,
    relax lit h.oneOf, h.onProperty, h.priorVersion, relax lit h.propertyChainAxiom,
    h.propertyDisjointWith, h.qualifiedCardinality, h.sameAs, h.seeAlso,
    h.someValuesFrom, h.sourceIndividual, h.targetIndividual, h.targetValue, h.topDataProperty,
    h.topObjectProperty, join, h.versionInfo, h.versionIRI, relax lit h.withRestrictions⟩

theorem vocabulary (multiple : Bool) : VocabularyTables J multiple := by
  have h := Expanded.vocabulary lit multiple
  refine ⟨⟨h.parts.datatype,h.parts.dataProperty,h.parts.ontologyProperty,h.parts.annotationProperty⟩,
    classes lit h.classes,propertyTypes lit h.properties,?_,?_,
    fun ok => relax lit (h.onPropertiesTyping ok)⟩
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

#print axioms universal
#print axioms isClass
#print axioms isProperty
#print axioms vocabulary
end L4Factoidal.OWL.RdfBased.Model.Expanded.ClassList
