/-
OWL 2 Web Ontology Language Profiles, Second Edition (11 December 2012)
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/

Sections 2–4 and the complete grammars of §6. These relations describe
data ranges, EL class expressions, the two QL class-expression positions,
the three RL class-expression positions and RL axiom forms. The argument
to a production is a structural term. Arity counts written operands.

ProfileEL and ProfileQL add axiom productions. ProfileConditions
combines the productions with annotation restrictions, the EL range
condition and the OWL 2 DL obligations over imports.
The datatype lists use the 2012 vocabulary. LiteralAllowed relates the
shared RDF representation of a language-tagged literal to rdf:PlainLiteral.
-/
import L4Factoidal.OWL.StructuralSpec

namespace L4Factoidal.OWL.Profiles

open L4Factoidal.RDF
open L4Factoidal.OWL.Struct

/-! ## Vocabulary -/

def nsOwl  : String := "http://www.w3.org/2002/07/owl#"
def nsRdf  : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def nsRdfs : String := "http://www.w3.org/2000/01/rdf-schema#"
def nsXsd  : String := "http://www.w3.org/2001/XMLSchema#"

def owlThing : String := nsOwl ++ "Thing"

/-- The datatypes OWL 2 EL supports (section 2.2.1). OWL 2 QL supports
the same list (section 3.2.1). -/
def elDatatypes : List String :=
  [nsRdf ++ "PlainLiteral", nsRdf ++ "XMLLiteral", nsRdfs ++ "Literal",
   nsOwl ++ "real", nsOwl ++ "rational",
   nsXsd ++ "decimal", nsXsd ++ "integer", nsXsd ++ "nonNegativeInteger",
   nsXsd ++ "string", nsXsd ++ "normalizedString", nsXsd ++ "token", nsXsd ++ "Name",
   nsXsd ++ "NCName", nsXsd ++ "NMTOKEN", nsXsd ++ "hexBinary", nsXsd ++ "base64Binary",
   nsXsd ++ "anyURI", nsXsd ++ "dateTime", nsXsd ++ "dateTimeStamp"]

def qlDatatypes : List String := elDatatypes

/-- The datatypes OWL 2 RL supports (section 4.2.1). -/
def rlDatatypes : List String :=
  [nsRdf ++ "PlainLiteral", nsRdf ++ "XMLLiteral", nsRdfs ++ "Literal",
   nsXsd ++ "decimal", nsXsd ++ "integer", nsXsd ++ "nonNegativeInteger",
   nsXsd ++ "nonPositiveInteger", nsXsd ++ "positiveInteger", nsXsd ++ "negativeInteger",
   nsXsd ++ "long", nsXsd ++ "int", nsXsd ++ "short", nsXsd ++ "byte",
   nsXsd ++ "unsignedLong", nsXsd ++ "unsignedInt", nsXsd ++ "unsignedShort",
   nsXsd ++ "unsignedByte", nsXsd ++ "float", nsXsd ++ "double",
   nsXsd ++ "string", nsXsd ++ "normalizedString", nsXsd ++ "token", nsXsd ++ "language",
   nsXsd ++ "Name", nsXsd ++ "NCName", nsXsd ++ "NMTOKEN", nsXsd ++ "boolean",
   nsXsd ++ "hexBinary", nsXsd ++ "base64Binary", nsXsd ++ "anyURI",
   nsXsd ++ "dateTime", nsXsd ++ "dateTimeStamp"]

/-- The four predefined properties OWL 2 RL does not support (section
4.2.1). -/
def rlUnsupportedProperties : List String :=
  [nsOwl ++ "topObjectProperty", nsOwl ++ "bottomObjectProperty",
   nsOwl ++ "topDataProperty", nsOwl ++ "bottomDataProperty"]

/-- The later RDF language-string datatype IRIs cannot be introduced as
fresh datatype names in the OWL 2 vocabulary. -/
def NotLaterRdfDatatype (dt : WfIri) : Prop :=
  dt ≠ rdfLangString ∧ dt ≠ rdfDirLangString

/-- OWL 2 Structural Specification §5.7. A string literal with a language
tag uses rdf:PlainLiteral. The shared RDF carrier stores its tag separately.
Only literal positions have this interpretation. The OWL 2 grammar has no
production for an RDF 1.2 base direction. -/
def LiteralAllowed (allowed : String → Prop) (l : WfLiteral) : Prop :=
  l.val.direction = none ∧
    match l.val.langTag with
    | none => allowed l.val.datatype.val
    | some _ => allowed (nsRdf ++ "PlainLiteral")

theorem LiteralAllowed.tagged_iff {l : WfLiteral} {tag : String}
    (ht : l.val.langTag = some tag) (hd : l.val.direction = none) (allowed : String → Prop) :
    LiteralAllowed allowed l ↔ allowed (nsRdf ++ "PlainLiteral") := by
  simp [LiteralAllowed, ht, hd]

theorem LiteralAllowed.no_direction {allowed : String → Prop} {l : WfLiteral}
    (h : LiteralAllowed allowed l) : l.val.direction = none := h.1

/-- OWL 2 Profiles §§2.2.4, 3.2.4 and 4.2.4. The set of supported
datatypes is a parameter. Only EL adds the singleton enumeration. -/
inductive RangeOk (allowed : String → Prop) (oneLit : Prop) : DataRange → Prop where
  | datatype {dt} : allowed dt.val → RangeOk allowed oneLit (.datatype dt)
  | intersection {drs} : 2 ≤ drs.length → (∀ d ∈ drs, RangeOk allowed oneLit d) →
      RangeOk allowed oneLit (.intersection drs)
  | oneOf {l} : oneLit → LiteralAllowed allowed l →
      RangeOk allowed oneLit (.oneOf [l])

/-- Named individual, named property and named class productions. -/
def Named (i : Individual) : Prop := ∃ name, i = .named name
def NamedProp (p : ObjPropExpr) : Prop := ∃ name, p = .prop name
def NamedClass (c : ClassExpr) : Prop := ∃ name, c = .cls name
def Thing (c : ClassExpr) : Prop := ∃ name : WfIri, c = .cls name ∧ name.val = owlThing

namespace EL

/-- `ClassExpression` of section 2.2.3. -/
inductive CE : ClassExpr → Prop where
  | cls {c} : CE (.cls c)
  | intersection {ces} : 2 ≤ ces.length → (∀ c ∈ ces, CE c) → CE (.intersection ces)
  | oneOf {i} : Named i → CE (.oneOf [i])
  | some {ope ce} : NamedProp ope → CE ce → CE (.someValuesFrom ope ce)
  | hasValue {ope i} : NamedProp ope → Named i → CE (.hasValue ope i)
  | hasSelf {ope} : NamedProp ope → CE (.hasSelf ope)
  | dataSome {dps dr} : 1 ≤ dps.length → RangeOk (· ∈ elDatatypes) True dr → CE (.dataSomeValuesFrom dps dr)
  | dataHasValue {dp l} : LiteralAllowed (· ∈ elDatatypes) l → CE (.dataHasValue dp l)

end EL

namespace QL

/-- `subClassExpression` of section 3.2.3. -/
inductive Sub : ClassExpr → Prop where
  | cls {c} : Sub (.cls c)
  | someThing {ope ce} : Thing ce → Sub (.someValuesFrom ope ce)
  | dataSome {dps dr} : dps.length = 1 → RangeOk (· ∈ qlDatatypes) False dr →
      Sub (.dataSomeValuesFrom dps dr)

/-- `superClassExpression` of section 3.2.3. -/
inductive Super : ClassExpr → Prop where
  | cls {c} : Super (.cls c)
  | intersection {ces} : 2 ≤ ces.length → (∀ c ∈ ces, Super c) → Super (.intersection ces)
  | complement {ce} : Sub ce → Super (.complement ce)
  | someClass {ope ce} : NamedClass ce → Super (.someValuesFrom ope ce)
  | dataSome {dps dr} : dps.length = 1 → RangeOk (· ∈ qlDatatypes) False dr →
      Super (.dataSomeValuesFrom dps dr)

end QL

namespace RL

/-- Sections 4.2.1–4.2.2 allow inverse expressions over supported properties. -/
def OPE : ObjPropExpr → Prop
  | .prop p | .inverse p => p.val ∉ rlUnsupportedProperties

def DP (p : WfIri) : Prop := p.val ∉ rlUnsupportedProperties

def SubProperty : SubObjProp → Prop
  | .single p => OPE p
  | .chain ps => 2 ≤ ps.length ∧ ∀ p ∈ ps, OPE p

def OptionalRange : Option DataRange → Prop
  | none => True
  | some d => RangeOk (· ∈ rlDatatypes) False d

/-- A declaration may introduce a fresh datatype name. The excluded
predefined datatypes remain excluded in declarations. -/
def Declaration (k : EntityKind) (i : WfIri) : Prop :=
  match k with
  | .datatype => NotLaterRdfDatatype i ∧ (i.val ∈ rlDatatypes ∨ i.val ∉ elDatatypes)
  | .objectProperty | .dataProperty => i.val ∉ rlUnsupportedProperties
  | _ => True

/-- `subClassExpression`, one constructor per alternative of the
production in section 4.2.3. -/
inductive Sub : ClassExpr → Prop where
  | cls {c} : c.val ≠ owlThing → Sub (.cls c)
  | intersection {ces} : 2 ≤ ces.length → (∀ c ∈ ces, Sub c) → Sub (.intersection ces)
  | union {ces} : 2 ≤ ces.length → (∀ c ∈ ces, Sub c) → Sub (.union ces)
  | oneOf {inds} : 1 ≤ inds.length → Sub (.oneOf inds)
  | someThing {ope ce} : OPE ope → Thing ce → Sub (.someValuesFrom ope ce)
  | some {ope ce} : OPE ope → Sub ce → Sub (.someValuesFrom ope ce)
  | hasValue {ope i} : OPE ope → Sub (.hasValue ope i)
  | dataSome {dps dr} : 1 ≤ dps.length → (∀ p ∈ dps, DP p) → RangeOk (· ∈ rlDatatypes) False dr →
      Sub (.dataSomeValuesFrom dps dr)
  | dataHasValue {dp l} : DP dp → LiteralAllowed (· ∈ rlDatatypes) l → Sub (.dataHasValue dp l)

/-- The class of `ObjectMaxCardinality( zeroOrOne OPE [ ... ] )`. -/
inductive MaxFiller : Option ClassExpr → Prop where
  | none : MaxFiller none
  | thing {ce} : Thing ce → MaxFiller (some ce)
  | sub {ce} : Sub ce → MaxFiller (some ce)

/-- `superClassExpression`. -/
inductive Super : ClassExpr → Prop where
  | cls {c} : c.val ≠ owlThing → Super (.cls c)
  | intersection {ces} : 2 ≤ ces.length → (∀ c ∈ ces, Super c) → Super (.intersection ces)
  | complement {ce} : Sub ce → Super (.complement ce)
  | all {ope ce} : OPE ope → Super ce → Super (.allValuesFrom ope ce)
  | hasValue {ope i} : OPE ope → Super (.hasValue ope i)
  | maxCard {n ope oce} : n ≤ 1 → OPE ope → MaxFiller oce → Super (.maxCard n ope oce)
  | dataAll {dps dr} : 1 ≤ dps.length → (∀ p ∈ dps, DP p) → RangeOk (· ∈ rlDatatypes) False dr →
      Super (.dataAllValuesFrom dps dr)
  | dataHasValue {dp l} : DP dp → LiteralAllowed (· ∈ rlDatatypes) l → Super (.dataHasValue dp l)
  | dataMaxCard {n dp odr} : n ≤ 1 → DP dp → OptionalRange odr →
      Super (.dataMaxCard n dp odr)

/-- `equivClassExpression`. -/
inductive Equiv : ClassExpr → Prop where
  | cls {c} : c.val ≠ owlThing → Equiv (.cls c)
  | intersection {ces} : 2 ≤ ces.length → (∀ c ∈ ces, Equiv c) → Equiv (.intersection ces)
  | hasValue {ope i} : OPE ope → Equiv (.hasValue ope i)
  | dataHasValue {dp l} : DP dp → LiteralAllowed (· ∈ rlDatatypes) l → Equiv (.dataHasValue dp l)

/-- Section 4.2.3. An expression in an equivalence can occur on either
side of a subclass axiom. Conversely the common productions suffice,
including under nested intersections. -/
theorem equiv_iff_both (ce : ClassExpr) : Equiv ce ↔ Sub ce ∧ Super ce := by
  constructor
  · intro h
    induction h with
    | cls hc => exact ⟨.cls hc, .cls hc⟩
    | intersection hn _ ih =>
      exact ⟨.intersection hn (fun c hc => (ih c hc).1),
        .intersection hn (fun c hc => (ih c hc).2)⟩
    | hasValue hp => exact ⟨.hasValue hp, .hasValue hp⟩
    | dataHasValue hp hl => exact ⟨.dataHasValue hp hl, .dataHasValue hp hl⟩
  · rintro ⟨sub, sup⟩
    induction sub with
    | cls hc => exact .cls hc
    | intersection hn _ ih =>
      cases sup with
      | intersection _ h => exact .intersection hn (fun c hc => ih c hc (h c hc))
    | hasValue hp => exact .hasValue hp
    | dataHasValue hp hl => exact .dataHasValue hp hl
    | union | oneOf | someThing | some | dataSome => cases sup

/-- The axioms of OWL 2 RL (sections 4.2.5 and 6.3): the axioms of the
structural specification other than `DisjointUnion` and
`ReflexiveObjectProperty`, with class expressions in the stated
positions, supported properties, data ranges and literals. -/
inductive AxiomOk : Axiom → Prop where
  | declaration {anns k i} : Declaration k i →
      AxiomOk (.declaration anns k i)
  | subClassOf {anns sub sup} : Sub sub → Super sup → AxiomOk (.subClassOf anns sub sup)
  | equivalentClasses {anns ces} : 2 ≤ ces.length → (∀ c ∈ ces, Equiv c) →
      AxiomOk (.equivalentClasses anns ces)
  | disjointClasses {anns ces} : 2 ≤ ces.length → (∀ c ∈ ces, Sub c) → AxiomOk (.disjointClasses anns ces)
  | subObjectPropertyOf {anns sub sup} : SubProperty sub → OPE sup →
      AxiomOk (.subObjectPropertyOf anns sub sup)
  | equivalentObjectProperties {anns opes} : 2 ≤ opes.length → (∀ p ∈ opes, OPE p) →
      AxiomOk (.equivalentObjectProperties anns opes)
  | disjointObjectProperties {anns opes} : 2 ≤ opes.length → (∀ p ∈ opes, OPE p) →
      AxiomOk (.disjointObjectProperties anns opes)
  | inverseObjectProperties {anns a b} : OPE a → OPE b →
      AxiomOk (.inverseObjectProperties anns a b)
  | objectPropertyDomain {anns ope ce} : OPE ope → Super ce →
      AxiomOk (.objectPropertyDomain anns ope ce)
  | objectPropertyRange {anns ope ce} : OPE ope → Super ce →
      AxiomOk (.objectPropertyRange anns ope ce)
  | objectPropertyCharacteristic {anns ch ope} : ch ≠ .reflexive → OPE ope →
      AxiomOk (.objectPropertyCharacteristic anns ch ope)
  | subDataPropertyOf {anns a b} : DP a → DP b →
      AxiomOk (.subDataPropertyOf anns a b)
  | equivalentDataProperties {anns dps} : 2 ≤ dps.length → (∀ p ∈ dps, DP p) →
      AxiomOk (.equivalentDataProperties anns dps)
  | disjointDataProperties {anns dps} : 2 ≤ dps.length → (∀ p ∈ dps, DP p) →
      AxiomOk (.disjointDataProperties anns dps)
  | dataPropertyDomain {anns dp ce} : DP dp → Super ce →
      AxiomOk (.dataPropertyDomain anns dp ce)
  | dataPropertyRange {anns dp dr} : DP dp → RangeOk (· ∈ rlDatatypes) False dr →
      AxiomOk (.dataPropertyRange anns dp dr)
  | functionalDataProperty {anns dp} : DP dp → AxiomOk (.functionalDataProperty anns dp)
  | datatypeDefinition {anns dt dr} : NotLaterRdfDatatype dt →
      RangeOk (· ∈ rlDatatypes) False dr →
      AxiomOk (.datatypeDefinition anns dt dr)
  | hasKey {anns ce opes dps} : Sub ce → (∀ p ∈ opes, OPE p) → (∀ p ∈ dps, DP p) →
      AxiomOk (.hasKey anns ce opes dps)
  | sameIndividual {anns inds} : 2 ≤ inds.length → AxiomOk (.sameIndividual anns inds)
  | differentIndividuals {anns inds} : 2 ≤ inds.length → AxiomOk (.differentIndividuals anns inds)
  | classAssertion {anns ce i} : Super ce → AxiomOk (.classAssertion anns ce i)
  | objectPropertyAssertion {anns ope s t} : OPE ope →
      AxiomOk (.objectPropertyAssertion anns ope s t)
  | negativeObjectPropertyAssertion {anns ope s t} : OPE ope →
      AxiomOk (.negativeObjectPropertyAssertion anns ope s t)
  | dataPropertyAssertion {anns dp s l} : DP dp → LiteralAllowed (· ∈ rlDatatypes) l →
      AxiomOk (.dataPropertyAssertion anns dp s l)
  | negativeDataPropertyAssertion {anns dp s l} : DP dp → LiteralAllowed (· ∈ rlDatatypes) l →
      AxiomOk (.negativeDataPropertyAssertion anns dp s l)
  | annotationAssertion {anns p s v} : AxiomOk (.annotationAssertion anns p s v)
  | subAnnotationPropertyOf {anns a b} : AxiomOk (.subAnnotationPropertyOf anns a b)
  | annotationPropertyDomain {anns p d} : AxiomOk (.annotationPropertyDomain anns p d)
  | annotationPropertyRange {anns p r} : AxiomOk (.annotationPropertyRange anns p r)

end RL

/-- Local RL axiom grammar of an ontology. -/
def RL.AxiomSet (axioms : Axiom → Prop) : Prop := ∀ a, axioms a → RL.AxiomOk a

end L4Factoidal.OWL.Profiles
