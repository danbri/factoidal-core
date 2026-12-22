/-
OWL 2 RDF-Based Semantics §§3.1–3.4, Definition 4.2, Tables 5.2–5.3.
https://www.w3.org/TR/2009/REC-owl2-rdf-based-semantics-20091027/
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Vocabulary inclusion is a condition on IRIs. No distinctness of their
denotations follows. A vocabulary can contain additional terms. The
RDF and RDFS background conditions and datatype meanings are separate.
-/
import L4Factoidal.OWL.RdfBased.VocabularyTables

namespace L4Factoidal.OWL.RdfBased.Names
open L4Factoidal.RDF L4Factoidal.OWL.RL VocabularyTables

private inductive Row where
  | cls | prop
  deriving DecidableEq

/-- Table 3.2 in the second edition, including the deprecated DataRange
and onProperties. The tag records whether the corresponding vocabulary
entry in §5 is a class or a property. -/
private def rows : List (Row × WfIri) :=
  [ (.cls,owlAllDifferent), (.cls,owlAllDisjointClasses), (.cls,owlAllDisjointProperties),
    (.prop,owlAllValuesFrom), (.prop,owlAnnotatedProperty), (.prop,owlAnnotatedSource),
    (.prop,owlAnnotatedTarget), (.cls,owlAnnotation), (.cls,owlAnnotationProperty),
    (.prop,owlAssertionProperty), (.cls,owlAsymmetricProperty), (.cls,owlAxiom),
    (.prop,owlBackwardCompatibleWith), (.prop,owlBottomDataProperty),
    (.prop,owlBottomObjectProperty), (.prop,owlCardinality), (.cls,owlClass),
    (.prop,owlComplementOf), (.cls,owlDataRange), (.prop,owlDatatypeComplementOf),
    (.cls,owlDatatypeProperty), (.prop,owlDeprecated), (.cls,owlDeprecatedClass),
    (.cls,owlDeprecatedProperty), (.prop,owlDifferentFrom), (.prop,owlDisjointUnionOf),
    (.prop,owlDisjointWith), (.prop,owlDistinctMembers), (.prop,owlEquivalentClass),
    (.prop,owlEquivalentProperty), (.cls,owlFunctionalProperty), (.prop,owlHasKey),
    (.prop,owlHasSelf), (.prop,owlHasValue), (.prop,owlImports), (.prop,owlIncompatibleWith),
    (.prop,owlIntersectionOf), (.cls,owlInverseFunctionalProperty), (.prop,owlInverseOf),
    (.cls,owlIrreflexiveProperty), (.prop,owlMaxCardinality),
    (.prop,owlMaxQualifiedCardinality), (.prop,owlMembers), (.prop,owlMinCardinality),
    (.prop,owlMinQualifiedCardinality), (.cls,owlNamedIndividual),
    (.cls,owlNegativePropertyAssertion), (.cls,owlNothing), (.cls,owlObjectProperty),
    (.prop,owlOnClass), (.prop,owlOnDataRange), (.prop,owlOnDatatype), (.prop,owlOneOf),
    (.prop,owlOnProperty), (.prop,owlOnProperties), (.cls,owlOntology),
    (.cls,owlOntologyProperty), (.prop,owlPriorVersion), (.prop,owlPropertyChainAxiom),
    (.prop,owlPropertyDisjointWith), (.prop,owlQualifiedCardinality),
    (.cls,owlReflexiveProperty), (.cls,owlRestriction), (.prop,owlSameAs),
    (.prop,owlSomeValuesFrom), (.prop,owlSourceIndividual), (.cls,owlSymmetricProperty),
    (.prop,owlTargetIndividual), (.prop,owlTargetValue), (.cls,owlThing),
    (.prop,owlTopDataProperty), (.prop,owlTopObjectProperty), (.cls,owlTransitiveProperty),
    (.prop,owlUnionOf), (.prop,owlVersionInfo), (.prop,owlVersionIRI),
    (.prop,owlWithRestrictions) ]

/-- Only membership in this enumeration matters. -/
def owlNames : List WfIri := rows.map Prod.snd

/-- The OWL-specific vocabulary in §3.2. Even names in the OWL namespace
that belong to §3.3, such as owl:real, are listed separately. -/
def owl (u : WfIri) : Prop := u ∈ owlNames

/-- All three tables from §3 that Definition 4.2 requires alongside RDF
and RDFS. The MAY in §3.2 concerns implementation support. It does not
remove owl:onProperties from Table 3.2. -/
def required (v : WfIri → Prop) : Prop :=
  (∀ u, owl u → v u) ∧ (∀ u ∈ datatypeNames, v u) ∧ (∀ u ∈ facetNames, v u)

theorem required_iff (v : WfIri → Prop) :
    required v ↔ ∀ u, owl u ∨ u ∈ datatypeNames ∨ u ∈ facetNames → v u := by
  constructor
  · rintro ⟨o,d,f⟩ u (h | h | h)
    · exact o u h
    · exact d u h
    · exact f u h
  · exact fun h => ⟨fun u a => h u (.inl a),fun u a => h u (.inr (.inl a)),
      fun u a => h u (.inr (.inr a))⟩

theorem required.mono {v w : WfIri → Prop} (h : required v) (le : ∀ u, v u → w u) :
    required w :=
  (required_iff w).mpr fun u hu => le u ((required_iff v).mp h u hu)

/-! ## OWL entries in the vocabulary tables of §5 -/

/-- Column E of Table 5.2, restricted to the OWL namespace. -/
def classNames : List WfIri :=
  [ owlAllDifferent, owlAllDisjointClasses, owlAllDisjointProperties, owlAnnotation,
    owlAnnotationProperty, owlAsymmetricProperty, owlAxiom, owlClass, owlDataRange,
    owlDatatypeProperty, owlDeprecatedClass, owlDeprecatedProperty, owlFunctionalProperty,
    owlInverseFunctionalProperty, owlIrreflexiveProperty, owlNamedIndividual,
    owlNegativePropertyAssertion, owlNothing, owlObjectProperty, owlOntology,
    owlOntologyProperty, owlReflexiveProperty, owlRestriction, owlSymmetricProperty, owlThing,
    owlTransitiveProperty ]

/-- Column E of Table 5.3, including the optional row, restricted to
the OWL namespace. -/
def propertyNames : List WfIri :=
  [ owlAllValuesFrom, owlAnnotatedProperty, owlAnnotatedSource, owlAnnotatedTarget,
    owlAssertionProperty, owlBackwardCompatibleWith, owlBottomDataProperty,
    owlBottomObjectProperty, owlCardinality, owlComplementOf, owlDatatypeComplementOf,
    owlDeprecated, owlDifferentFrom, owlDisjointUnionOf, owlDisjointWith, owlDistinctMembers,
    owlEquivalentClass, owlEquivalentProperty, owlHasKey, owlHasSelf, owlHasValue, owlImports,
    owlIncompatibleWith, owlIntersectionOf, owlInverseOf, owlMaxCardinality,
    owlMaxQualifiedCardinality, owlMembers, owlMinCardinality, owlMinQualifiedCardinality,
    owlOnClass, owlOnDataRange, owlOnDatatype, owlOneOf, owlOnProperty, owlOnProperties,
    owlPriorVersion, owlPropertyChainAxiom, owlPropertyDisjointWith, owlQualifiedCardinality,
    owlSameAs, owlSomeValuesFrom, owlSourceIndividual, owlTargetIndividual, owlTargetValue,
    owlTopDataProperty, owlTopObjectProperty, owlUnionOf, owlVersionInfo, owlVersionIRI,
    owlWithRestrictions ]

theorem owl_iff_tables (u : WfIri) :
    owl u ↔ u ∈ classNames ∨ u ∈ propertyNames := by
  have cls : classNames = (rows.filter (fun r => decide (r.1 = .cls))).map Prod.snd := rfl
  have prop : propertyNames = (rows.filter (fun r => decide (r.1 = .prop))).map Prod.snd := rfl
  rw [cls,prop]
  simp only [owl,owlNames,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k,i⟩,h,rfl⟩
    cases k
    · exact .inl ⟨_,⟨h,rfl⟩,rfl⟩
    · exact .inr ⟨_,⟨h,rfl⟩,rfl⟩
  · rintro (⟨r,⟨h,_⟩,eq⟩ | ⟨r,⟨h,_⟩,eq⟩) <;> exact ⟨r,h,eq⟩

theorem required.onProperties {v : WfIri → Prop} (h : required v) : v owlOnProperties :=
  h.1 _ ((owl_iff_tables _).mpr (.inr (by simp [propertyNames])))

theorem required.tables {v : WfIri → Prop} (h : required v) (u : WfIri)
    (mem : u ∈ classNames ∨ u ∈ propertyNames) : v u :=
  h.1 _ ((owl_iff_tables u).mpr mem)

/-! ## Comparison with the first edition

The tables below transcribe the 2009 entries using the same IRI constants.
Only the vocabulary condition is compared. The lexical spaces, facet
semantics and other semantic conditions are outside this comparison. -/
namespace FirstEdition

private def owlIri (s : String) : WfIri :=
  ⟨"http://www.w3.org/2002/07/owl#" ++ s, by simp [isIri, String.isEmpty]⟩

private def rdfIri (s : String) : WfIri :=
  ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ s, by simp [isIri, String.isEmpty]⟩

private def xsdIri (s : String) : WfIri :=
  ⟨"http://www.w3.org/2001/XMLSchema#" ++ s, by simp [isIri, String.isEmpty]⟩

/-- First edition, Table 3.2. -/
def owlNames : List WfIri :=
  [ owlAllDifferent, owlAllDisjointClasses, owlAllDisjointProperties, owlAllValuesFrom,
    owlAnnotatedProperty, owlAnnotatedSource, owlAnnotatedTarget, owlAnnotation,
    owlAnnotationProperty, owlAssertionProperty, owlAsymmetricProperty, owlAxiom,
    owlBackwardCompatibleWith, owlBottomDataProperty, owlBottomObjectProperty, owlCardinality,
    owlClass, owlComplementOf, owlDataRange, owlDatatypeComplementOf, owlDatatypeProperty,
    owlDeprecated, owlDeprecatedClass, owlDeprecatedProperty, owlDifferentFrom,
    owlDisjointUnionOf, owlDisjointWith, owlDistinctMembers, owlEquivalentClass,
    owlEquivalentProperty, owlFunctionalProperty, owlHasKey, owlHasSelf, owlHasValue,
    owlImports, owlIncompatibleWith, owlIntersectionOf, owlInverseFunctionalProperty,
    owlInverseOf, owlIrreflexiveProperty, owlMaxCardinality, owlMaxQualifiedCardinality,
    owlMembers, owlMinCardinality, owlMinQualifiedCardinality, owlNamedIndividual,
    owlNegativePropertyAssertion, owlNothing, owlObjectProperty, owlOnClass, owlOnDataRange,
    owlOnDatatype, owlOneOf, owlOnProperty, owlOnProperties, owlOntology, owlOntologyProperty,
    owlPriorVersion, owlPropertyChainAxiom, owlPropertyDisjointWith, owlQualifiedCardinality,
    owlReflexiveProperty, owlRestriction, owlSameAs, owlSomeValuesFrom, owlSourceIndividual,
    owlSymmetricProperty, owlTargetIndividual, owlTargetValue, owlThing, owlTopDataProperty,
    owlTopObjectProperty, owlTransitiveProperty, owlUnionOf, owlVersionInfo, owlVersionIRI,
    owlWithRestrictions ]

/-- First edition, Table 3.3. -/
def datatypeNames : List WfIri :=
  [ xsdIri "anyURI", xsdIri "base64Binary", xsdBoolean, xsdByte, xsdIri "dateTime",
    xsdIri "dateTimeStamp", xsdDecimal, xsdDouble, xsdIri "float", xsdIri "hexBinary",
    xsdIntIri, xsdInteger, xsdIri "language", xsdLong, xsdIri "Name", xsdIri "NCName",
    xsdNegativeInteger, xsdIri "NMTOKEN", xsdNonNegativeInteger, xsdNonPositiveInteger,
    xsdIri "normalizedString", rdfIri "PlainLiteral", xsdPositiveInteger, owlIri "rational",
    owlIri "real", xsdShort, xsdString, xsdIri "token", xsdUnsignedByte, xsdUnsignedInt,
    xsdUnsignedLong, xsdUnsignedShort, rdfXMLLiteral ]

/-- First edition, Table 3.4. -/
def facetNames : List WfIri :=
  [ rdfIri "langRange", xsdIri "length", xsdIri "maxExclusive", xsdIri "maxInclusive",
    xsdIri "maxLength", xsdIri "minExclusive", xsdIri "minInclusive", xsdIri "minLength",
    xsdIri "pattern" ]

def owl (u : WfIri) : Prop := u ∈ owlNames

def required (v : WfIri → Prop) : Prop :=
  (∀ u, owl u → v u) ∧ (∀ u ∈ datatypeNames, v u) ∧ (∀ u ∈ facetNames, v u)

end FirstEdition

theorem owl_2009 : FirstEdition.owl = owl := by rfl

theorem datatype_2009 (u : WfIri) :
    u ∈ FirstEdition.datatypeNames ↔ u ∈ datatypeNames := by rfl

theorem facet_2009 (u : WfIri) :
    u ∈ FirstEdition.facetNames ↔ u ∈ facetNames := by rfl

theorem required_2009 (v : WfIri → Prop) :
    FirstEdition.required v ↔ required v := by rfl

#print axioms required.mono
#print axioms required.onProperties
#print axioms owl_iff_tables
#print axioms required_2009

end L4Factoidal.OWL.RdfBased.Names
