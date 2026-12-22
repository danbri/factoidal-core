/-
Name coverage controls for OWL 2 RDF-Based Semantics, §§3–5.
-/
import L4Factoidal.OWL.RdfBased.Names

namespace L4Factoidal.OWL.RdfBased.NamesTests
open L4Factoidal.RDF L4Factoidal.OWL.RL VocabularyTables Names

-- Check the shared IRI constants against the published local spellings
-- and namespace expansions, independently of the edition proof.
private def owlPrefix := "http://www.w3.org/2002/07/owl#"
private def rdfPrefix := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
private def xsdPrefix := "http://www.w3.org/2001/XMLSchema#"

private def terms : List String :=
  [ "AllDifferent", "AllDisjointClasses", "AllDisjointProperties", "allValuesFrom",
    "annotatedProperty", "annotatedSource", "annotatedTarget", "Annotation",
    "AnnotationProperty", "assertionProperty", "AsymmetricProperty", "Axiom",
    "backwardCompatibleWith", "bottomDataProperty", "bottomObjectProperty", "cardinality",
    "Class", "complementOf", "DataRange", "datatypeComplementOf", "DatatypeProperty",
    "deprecated", "DeprecatedClass", "DeprecatedProperty", "differentFrom", "disjointUnionOf",
    "disjointWith", "distinctMembers", "equivalentClass", "equivalentProperty",
    "FunctionalProperty", "hasKey", "hasSelf", "hasValue", "imports", "incompatibleWith",
    "intersectionOf", "InverseFunctionalProperty", "inverseOf", "IrreflexiveProperty",
    "maxCardinality", "maxQualifiedCardinality", "members", "minCardinality",
    "minQualifiedCardinality", "NamedIndividual", "NegativePropertyAssertion", "Nothing",
    "ObjectProperty", "onClass", "onDataRange", "onDatatype", "oneOf", "onProperty",
    "onProperties", "Ontology", "OntologyProperty", "priorVersion", "propertyChainAxiom",
    "propertyDisjointWith", "qualifiedCardinality", "ReflexiveProperty", "Restriction",
    "sameAs", "someValuesFrom", "sourceIndividual", "SymmetricProperty", "targetIndividual",
    "targetValue", "Thing", "topDataProperty", "topObjectProperty", "TransitiveProperty",
    "unionOf", "versionInfo", "versionIRI", "withRestrictions" ]

private def datatypes : List String :=
  [ xsdPrefix ++ "anyURI", xsdPrefix ++ "base64Binary", xsdPrefix ++ "boolean",
    xsdPrefix ++ "byte", xsdPrefix ++ "dateTime", xsdPrefix ++ "dateTimeStamp",
    xsdPrefix ++ "decimal", xsdPrefix ++ "double", xsdPrefix ++ "float",
    xsdPrefix ++ "hexBinary", xsdPrefix ++ "int", xsdPrefix ++ "integer",
    xsdPrefix ++ "language", xsdPrefix ++ "long", xsdPrefix ++ "Name", xsdPrefix ++ "NCName",
    xsdPrefix ++ "negativeInteger", xsdPrefix ++ "NMTOKEN", xsdPrefix ++ "nonNegativeInteger",
    xsdPrefix ++ "nonPositiveInteger", xsdPrefix ++ "normalizedString",
    rdfPrefix ++ "PlainLiteral", xsdPrefix ++ "positiveInteger", owlPrefix ++ "rational",
    owlPrefix ++ "real", xsdPrefix ++ "short", xsdPrefix ++ "string", xsdPrefix ++ "token",
    xsdPrefix ++ "unsignedByte", xsdPrefix ++ "unsignedInt", xsdPrefix ++ "unsignedLong",
    xsdPrefix ++ "unsignedShort", rdfPrefix ++ "XMLLiteral" ]

private def facets : List String :=
  [ rdfPrefix ++ "langRange", xsdPrefix ++ "length", xsdPrefix ++ "maxExclusive",
    xsdPrefix ++ "maxInclusive", xsdPrefix ++ "maxLength", xsdPrefix ++ "minExclusive",
    xsdPrefix ++ "minInclusive", xsdPrefix ++ "minLength", xsdPrefix ++ "pattern" ]

#guard FirstEdition.owlNames.map Subtype.val == terms.map (owlPrefix ++ ·)
#guard FirstEdition.datatypeNames.map Subtype.val == datatypes
#guard FirstEdition.facetNames.map Subtype.val == facets
#guard owlNames.map Subtype.val == terms.map (owlPrefix ++ ·)
#guard datatypeNames.map Subtype.val == datatypes
#guard facetNames.map Subtype.val == facets
#guard owlNames.length == 77
#guard classNames.length == 26
#guard propertyNames.length == 51
#guard (owlNames ++ datatypeNames ++ facetNames).eraseDups.length == 119

-- OWL names occurring explicitly in Tables 5.4 through 5.15, grouped
-- by table. Table 5.8 uses RDF and RDFS names only.
private def laterTables : List (List WfIri) :=
  [ [ owlIntersectionOf, owlUnionOf, owlComplementOf, owlDatatypeComplementOf ],
    [ owlOneOf ],
    [ owlSomeValuesFrom, owlOnProperty, owlOnProperties, owlAllValuesFrom, owlHasValue,
    owlHasSelf, owlMinCardinality, owlMaxCardinality, owlCardinality,
    owlMinQualifiedCardinality, owlOnClass, owlOnDataRange, owlMaxQualifiedCardinality,
    owlQualifiedCardinality ],
    [ owlOnDatatype, owlWithRestrictions ],
    [],
    [ owlSameAs, owlDifferentFrom, owlEquivalentClass, owlDisjointWith, owlEquivalentProperty,
    owlPropertyDisjointWith, owlDisjointUnionOf ],
    [ owlAllDifferent, owlMembers, owlDistinctMembers, owlAllDisjointClasses,
    owlAllDisjointProperties ],
    [ owlPropertyChainAxiom ],
    [ owlInverseOf ],
    [ owlFunctionalProperty, owlInverseFunctionalProperty, owlReflexiveProperty,
    owlIrreflexiveProperty, owlSymmetricProperty, owlAsymmetricProperty, owlTransitiveProperty ],
    [ owlHasKey ],
    [ owlSourceIndividual, owlAssertionProperty, owlTargetIndividual, owlTargetValue ] ]

#guard laterTables.length == 12
#guard laterTables.all (fun row => row.all (owlNames.contains ·))
#guard owlNames.contains owlDataRange
#guard owlNames.contains owlOnProperties
#guard !owlNames.contains rdfsDatatype
#guard !owlNames.contains rdfXMLLiteral
#guard !owlNames.contains ⟨"http://www.w3.org/2002/07/owl#real",rfl⟩
#guard !owlNames.contains ⟨"http://www.w3.org/2002/07/owl#rational",rfl⟩
#guard !owlNames.contains ⟨"http://www.w3.org/2002/07/owl#WithRestrictions",rfl⟩

example : required (fun u => owl u ∨ u ∈ datatypeNames ∨ u ∈ facetNames) :=
  (required_iff _).mpr (fun _ => id)

example (v : WfIri → Prop) (h : FirstEdition.required v) :
    (∀ u ∈ classNames, v u) ∧ (∀ u ∈ propertyNames, v u) :=
  ⟨fun u hu => ((required_2009 v).mp h).tables u (.inl hu),
   fun u hu => ((required_2009 v).mp h).tables u (.inr hu)⟩

example (v : WfIri → Prop) (h : required v) (extra : WfIri) :
    required (fun u => v u ∨ u = extra) := h.mono fun _ mem => .inl mem

example : ¬ required (fun u => u ≠ owlOnProperties) :=
  fun h => h.onProperties rfl

-- Optional support concerns a semantic condition. Both vocabulary
-- predicates still include the name when the optional row is omitted.
example {v : WfIri → Prop} (h : required v) {i : Interp} (t : VocabularyTables i true) :
    VocabularyTables i false ∧ v owlOnProperties :=
  ⟨(with_onProperties_iff.mp t).1,h.onProperties⟩

example {v : WfIri → Prop} (h : FirstEdition.required v) :
    v owlOnProperties := ((required_2009 v).mp h).onProperties

end L4Factoidal.OWL.RdfBased.NamesTests
