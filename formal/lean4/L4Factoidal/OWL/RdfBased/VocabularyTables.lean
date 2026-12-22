/-
OWL 2 RDF-Based Semantics, second edition, §§3.3–3.4, 4.4 and 5.1–5.3.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

These tables constrain the interpretation of the vocabulary. The
datatype map, the remaining OWL tables and the underlying RDF semantic
conditions are separate. There is no injectivity requirement on iIri.
-/
import L4Factoidal.OWL.RdfBased.Conditions

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF L4Factoidal.OWL.RL
open L4Factoidal.RDFS (rdfsClass rdfsLiteral rdfProperty rdfsResource rdfList)

namespace VocabularyTables

/-! ## Additional vocabulary of the RDF-Based Semantics -/

private def owlName (s : String) : WfIri :=
  ⟨"http://www.w3.org/2002/07/owl#" ++ s, by simp [isIri, String.isEmpty]⟩

private def xsdName (s : String) : WfIri :=
  ⟨"http://www.w3.org/2001/XMLSchema#" ++ s, by simp [isIri, String.isEmpty]⟩

private def rdfName (s : String) : WfIri :=
  ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ s, by simp [isIri, String.isEmpty]⟩

def owlOntology : WfIri := owlName "Ontology"
def owlOntologyProperty : WfIri := owlName "OntologyProperty"
def owlDataRange : WfIri := owlName "DataRange"
def owlDeprecatedClass : WfIri := owlName "DeprecatedClass"
def owlDeprecatedProperty : WfIri := owlName "DeprecatedProperty"
def owlNamedIndividual : WfIri := owlName "NamedIndividual"
def owlNegativePropertyAssertion : WfIri := owlName "NegativePropertyAssertion"
def owlAxiom : WfIri := owlName "Axiom"
def owlAnnotation : WfIri := owlName "Annotation"
def owlImports : WfIri := owlName "imports"
def owlVersionIRI : WfIri := owlName "versionIRI"
def owlDisjointUnionOf : WfIri := owlName "disjointUnionOf"
def owlOnDataRange : WfIri := owlName "onDataRange"
def owlOnDatatype : WfIri := owlName "onDatatype"
def owlOnProperties : WfIri := owlName "onProperties"
def owlWithRestrictions : WfIri := owlName "withRestrictions"
def owlDatatypeComplementOf : WfIri := owlName "datatypeComplementOf"
def owlAnnotatedSource : WfIri := owlName "annotatedSource"
def owlAnnotatedProperty : WfIri := owlName "annotatedProperty"
def owlAnnotatedTarget : WfIri := owlName "annotatedTarget"
def owlTopObjectProperty : WfIri := owlName "topObjectProperty"
def owlTopDataProperty : WfIri := owlName "topDataProperty"

/-- Table 3.3. Only membership in this enumeration is used. -/
def datatypeNames : List WfIri :=
  [ xsdName "anyURI", xsdName "base64Binary", xsdBoolean, xsdByte, xsdName "dateTime",
    xsdName "dateTimeStamp", xsdDecimal, xsdDouble, xsdName "float", xsdName "hexBinary",
    xsdIntIri, xsdInteger, xsdName "language", xsdLong, xsdName "Name", xsdName "NCName",
    xsdNegativeInteger, xsdName "NMTOKEN", xsdNonNegativeInteger, xsdNonPositiveInteger,
    xsdName "normalizedString", rdfName "PlainLiteral", xsdPositiveInteger, owlName "rational",
    owlName "real", xsdShort, xsdString, xsdName "token", xsdUnsignedByte, xsdUnsignedInt,
    xsdUnsignedLong, xsdUnsignedShort, rdfXMLLiteral ]

/-- Table 3.4. The set of constraining facets may vary by datatype. -/
def facetNames : List WfIri :=
  [ rdfName "langRange", xsdName "length", xsdName "maxExclusive", xsdName "maxInclusive",
    xsdName "maxLength", xsdName "minExclusive", xsdName "minInclusive", xsdName "minLength",
    xsdName "pattern" ]

/-- Table 5.1. IR is the type i.idom, inhabited by i.idomWit. All
class extensions are subsets of IR and all property extensions are
subsets of IR × IR by construction. Table 4.1 identifies the other
parts of IR with the indicated class extensions. -/
structure Parts (i : Interp) : Prop where
  datatype : ∀ d, icext i d (i.iIri rdfsDatatype) →
    icext i d (i.iIri rdfsClass) ∧ ∀ x, icext i x d → icext i x (i.iIri rdfsLiteral)
  dataProperty : ∀ p, icext i p (i.iIri owlDatatypeProperty) →
    icext i p (i.iIri rdfProperty) ∧ ∀ x y, i.iext p x y → icext i y (i.iIri rdfsLiteral)
  ontologyProperty : ∀ p, icext i p (i.iIri owlOntologyProperty) →
    icext i p (i.iIri rdfProperty) ∧
      ∀ x y, i.iext p x y → icext i x (i.iIri owlOntology) ∧ icext i y (i.iIri owlOntology)
  annotationProperty : ∀ p, icext i p (i.iIri owlAnnotationProperty) →
    icext i p (i.iIri rdfProperty)

def Member (i : Interp) (e kind : WfIri) : Prop := icext i (i.iIri e) (i.iIri kind)

def SubsetClass (i : Interp) (e upper : WfIri) : Prop :=
  Member i e rdfsClass ∧ ∀ x, icext i x (i.iIri e) → icext i x (i.iIri upper)

def EqualClass (i : Interp) (e other : WfIri) : Prop :=
  Member i e rdfsClass ∧ ∀ x, icext i x (i.iIri e) ↔ icext i x (i.iIri other)

/-- Table 5.2. Rows with only a membership assertion below have the
remaining column by typing (⊆ IR) or by definition of the part (§4.4). -/
structure Classes (i : Interp) : Prop where
  allDifferent : Member i owlAllDifferent rdfsClass
  allDisjointClasses : Member i owlAllDisjointClasses rdfsClass
  allDisjointProperties : Member i owlAllDisjointProperties rdfsClass
  annotation : Member i owlAnnotation rdfsClass
  annotationProperty : Member i owlAnnotationProperty rdfsClass
  asymmetricProperty : SubsetClass i owlAsymmetricProperty rdfProperty
  axiomClass : Member i owlAxiom rdfsClass
  rdfsClassMember : Member i rdfsClass rdfsClass
  cls : EqualClass i owlClass rdfsClass
  dataRange : EqualClass i owlDataRange rdfsDatatype
  datatype : Member i rdfsDatatype rdfsClass
  datatypeProperty : Member i owlDatatypeProperty rdfsClass
  deprecatedClass : SubsetClass i owlDeprecatedClass rdfsClass
  deprecatedProperty : SubsetClass i owlDeprecatedProperty rdfProperty
  functionalProperty : SubsetClass i owlFunctionalProperty rdfProperty
  inverseFunctionalProperty : SubsetClass i owlInverseFunctionalProperty rdfProperty
  irreflexiveProperty : SubsetClass i owlIrreflexiveProperty rdfProperty
  literal : Member i rdfsLiteral rdfsDatatype
  namedIndividual : Member i owlNamedIndividual rdfsClass
  negativePropertyAssertion : Member i owlNegativePropertyAssertion rdfsClass
  nothing : Member i owlNothing rdfsClass ∧ ∀ x, ¬ icext i x (i.iIri owlNothing)
  objectProperty : EqualClass i owlObjectProperty rdfProperty
  ontology : Member i owlOntology rdfsClass
  ontologyProperty : Member i owlOntologyProperty rdfsClass
  property : Member i rdfProperty rdfsClass
  reflexiveProperty : SubsetClass i owlReflexiveProperty rdfProperty
  resource : Member i rdfsResource rdfsClass ∧ ∀ x, icext i x (i.iIri rdfsResource)
  restriction : SubsetClass i owlRestriction rdfsClass
  symmetricProperty : SubsetClass i owlSymmetricProperty rdfProperty
  thing : Member i owlThing rdfsClass ∧ ∀ x, icext i x (i.iIri owlThing)
  transitiveProperty : SubsetClass i owlTransitiveProperty rdfProperty

/-- Property membership and the inclusion of its extension in a product
of class extensions. Table 5.2 gives IR as the extension of rdfs:Resource.
Section 5 defines ISEQ via rdf:List and INNI via xsd:nonNegativeInteger. -/
def Property (i : Interp) (e kind dom rng : WfIri) : Prop :=
  Member i e kind ∧ ∀ x y, i.iext (i.iIri e) x y →
    icext i x (i.iIri dom) ∧ icext i y (i.iIri rng)

def VersionProperty (i : Interp) (e : WfIri) : Prop :=
  Property i e owlOntologyProperty owlOntology owlOntology ∧ Member i e owlAnnotationProperty

/-- The mandatory rows of Table 5.3. The optional row is stated separately. -/
structure Properties (i : Interp) : Prop where
  allValuesFrom : Property i owlAllValuesFrom rdfProperty owlRestriction rdfsClass
  annotatedProperty : Property i owlAnnotatedProperty rdfProperty rdfsResource rdfsResource
  annotatedSource : Property i owlAnnotatedSource rdfProperty rdfsResource rdfsResource
  annotatedTarget : Property i owlAnnotatedTarget rdfProperty rdfsResource rdfsResource
  assertionProperty : Property i owlAssertionProperty rdfProperty owlNegativePropertyAssertion rdfProperty
  backwardCompatibleWith : VersionProperty i owlBackwardCompatibleWith
  bottomDataProperty : Member i owlBottomDataProperty owlDatatypeProperty ∧
    ∀ x y, ¬ i.iext (i.iIri owlBottomDataProperty) x y
  bottomObjectProperty : Member i owlBottomObjectProperty rdfProperty ∧
    ∀ x y, ¬ i.iext (i.iIri owlBottomObjectProperty) x y
  cardinality : Property i owlCardinality rdfProperty owlRestriction xsdNonNegativeInteger
  comment : Property i rdfsComment owlAnnotationProperty rdfsResource rdfsLiteral
  complementOf : Property i owlComplementOf rdfProperty rdfsClass rdfsClass
  datatypeComplementOf : Property i owlDatatypeComplementOf rdfProperty rdfsDatatype rdfsDatatype
  deprecated : Property i owlDeprecated owlAnnotationProperty rdfsResource rdfsResource
  differentFrom : Property i owlDifferentFrom rdfProperty rdfsResource rdfsResource
  disjointUnionOf : Property i owlDisjointUnionOf rdfProperty rdfsClass rdfList
  disjointWith : Property i owlDisjointWith rdfProperty rdfsClass rdfsClass
  distinctMembers : Property i owlDistinctMembers rdfProperty owlAllDifferent rdfList
  equivalentClass : Property i owlEquivalentClass rdfProperty rdfsClass rdfsClass
  equivalentProperty : Property i owlEquivalentProperty rdfProperty rdfProperty rdfProperty
  hasKey : Property i owlHasKey rdfProperty rdfsClass rdfList
  hasSelf : Property i owlHasSelf rdfProperty owlRestriction rdfsResource
  hasValue : Property i owlHasValue rdfProperty owlRestriction rdfsResource
  imports : Property i owlImports owlOntologyProperty owlOntology owlOntology
  incompatibleWith : VersionProperty i owlIncompatibleWith
  intersectionOf : Property i owlIntersectionOf rdfProperty rdfsClass rdfList
  inverseOf : Property i owlInverseOf rdfProperty rdfProperty rdfProperty
  isDefinedBy : Property i rdfsIsDefinedBy owlAnnotationProperty rdfsResource rdfsResource
  label : Property i rdfsLabel owlAnnotationProperty rdfsResource rdfsLiteral
  maxCardinality : Property i owlMaxCardinality rdfProperty owlRestriction xsdNonNegativeInteger
  maxQualifiedCardinality :
    Property i owlMaxQualifiedCardinality rdfProperty owlRestriction xsdNonNegativeInteger
  members : Property i owlMembers rdfProperty rdfsResource rdfList
  minCardinality : Property i owlMinCardinality rdfProperty owlRestriction xsdNonNegativeInteger
  minQualifiedCardinality :
    Property i owlMinQualifiedCardinality rdfProperty owlRestriction xsdNonNegativeInteger
  onClass : Property i owlOnClass rdfProperty owlRestriction rdfsClass
  onDataRange : Property i owlOnDataRange rdfProperty owlRestriction rdfsDatatype
  onDatatype : Property i owlOnDatatype rdfProperty rdfsDatatype rdfsDatatype
  oneOf : Property i owlOneOf rdfProperty rdfsClass rdfList
  onProperty : Property i owlOnProperty rdfProperty owlRestriction rdfProperty
  priorVersion : VersionProperty i owlPriorVersion
  propertyChainAxiom : Property i owlPropertyChainAxiom rdfProperty rdfProperty rdfList
  propertyDisjointWith : Property i owlPropertyDisjointWith rdfProperty rdfProperty rdfProperty
  qualifiedCardinality :
    Property i owlQualifiedCardinality rdfProperty owlRestriction xsdNonNegativeInteger
  sameAs : Property i owlSameAs rdfProperty rdfsResource rdfsResource
  seeAlso : Property i rdfsSeeAlso owlAnnotationProperty rdfsResource rdfsResource
  someValuesFrom : Property i owlSomeValuesFrom rdfProperty owlRestriction rdfsClass
  sourceIndividual : Property i owlSourceIndividual rdfProperty owlNegativePropertyAssertion rdfsResource
  targetIndividual : Property i owlTargetIndividual rdfProperty owlNegativePropertyAssertion rdfsResource
  targetValue : Property i owlTargetValue rdfProperty owlNegativePropertyAssertion rdfsLiteral
  topDataProperty : Member i owlTopDataProperty owlDatatypeProperty ∧
    ∀ x y, i.iext (i.iIri owlTopDataProperty) x y ↔ icext i y (i.iIri rdfsLiteral)
  topObjectProperty : Member i owlTopObjectProperty rdfProperty ∧
    ∀ x y, i.iext (i.iIri owlTopObjectProperty) x y
  unionOf : Property i owlUnionOf rdfProperty rdfsClass rdfList
  versionInfo : Property i owlVersionInfo owlAnnotationProperty rdfsResource rdfsResource
  versionIRI : Property i owlVersionIRI owlOntologyProperty owlOntology owlOntology
  withRestrictions : Property i owlWithRestrictions rdfProperty rdfsDatatype rdfList

end VocabularyTables
open VocabularyTables

/-- Tables 5.1–5.3 and the accompanying datatype and facet conditions.
The extension bounds on datatypes and facets follow from Table 5.1.
The Boolean selects the optional owl:onProperties typing condition only. -/
structure VocabularyTables (i : Interp) (onProperties : Bool) : Prop where
  parts : Parts i
  classes : Classes i
  properties : Properties i
  datatypes : ∀ t ∈ datatypeNames, Member i t rdfsDatatype
  facets : ∀ f ∈ facetNames, Member i f owlDatatypeProperty
  onPropertiesTyping : onProperties = true → Property i owlOnProperties rdfProperty owlRestriction rdfList

namespace VocabularyTables

variable {i : Interp} {b : Bool}

theorem with_onProperties_iff : VocabularyTables i true ↔
    VocabularyTables i false ∧ Property i owlOnProperties rdfProperty owlRestriction rdfList :=
  ⟨fun h => ⟨{h with onPropertiesTyping := by simp}, h.onPropertiesTyping rfl⟩,
   fun ⟨h, p⟩ => {h with onPropertiesTyping := fun _ => p}⟩

theorem condRestrictionSubclassOfClass (h : VocabularyTables i b) : CondRestrictionSubclassOfClass i :=
  fun x hx => (h.classes.cls.2 x).mpr (h.classes.restriction.2 x hx)

/-- Both conclusions of the §5.2 datatype clause. -/
theorem datatype (h : VocabularyTables i b) (t : WfIri) (ht : t ∈ datatypeNames) :
    Member i t rdfsDatatype ∧ ∀ x, icext i x (i.iIri t) → icext i x (i.iIri rdfsLiteral) :=
  ⟨h.datatypes t ht, (h.parts.datatype _ (h.datatypes t ht)).2⟩

/-- Both conclusions of the §5.3 facet clause. -/
theorem facet (h : VocabularyTables i b) (f : WfIri) (hf : f ∈ facetNames) :
    Property i f owlDatatypeProperty rdfsResource rdfsLiteral :=
  ⟨h.facets f hf, fun x y xy =>
    ⟨h.classes.resource.2 x, (h.parts.dataProperty _ (h.facets f hf)).2 x y xy⟩⟩

#print axioms with_onProperties_iff
#print axioms condRestrictionSubclassOfClass
#print axioms datatype
#print axioms facet

end VocabularyTables
end L4Factoidal.OWL.RdfBased
