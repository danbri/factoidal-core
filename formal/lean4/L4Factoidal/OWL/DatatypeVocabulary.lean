/-
OWL 2 Structural Specification, second edition, 11 December 2012, §4.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps

The two predicates below specify the *names* in the OWL 2 datatype map
and the constraining facet names required for each datatype. They leave
lexical spaces, value spaces and admissible constraining values to the
definitions of those datatypes. Direct Semantics §2.1 allows a supplied
map to contain only a subset of the standard datatypes.
-/
import L4Factoidal.OWL.DirectData

namespace L4Factoidal.OWL.Struct.DL
open L4Factoidal.RDF

namespace DatatypeVocabulary

def xsd (localName : String) := "http://www.w3.org/2001/XMLSchema#" ++ localName
def owl (localName : String) := "http://www.w3.org/2002/07/owl#" ++ localName

/-- §4.1. The absence of lexical forms for owl:real does not exclude it. -/
abbrev RealFamily (t : String) : Prop :=
  t = owl "real" ∨ t = owl "rational" ∨
  t = xsd "decimal" ∨ t = xsd "integer" ∨ t = xsd "nonNegativeInteger" ∨
  t = xsd "nonPositiveInteger" ∨ t = xsd "positiveInteger" ∨ t = xsd "negativeInteger" ∨
  t = xsd "long" ∨ t = xsd "int" ∨ t = xsd "short" ∨ t = xsd "byte" ∨
  t = xsd "unsignedLong" ∨ t = xsd "unsignedInt" ∨
  t = xsd "unsignedShort" ∨ t = xsd "unsignedByte"

/-- §4.2. Floating-point values are disjoint from the real numbers. -/
abbrev Floating (t : String) : Prop := t = xsd "double" ∨ t = xsd "float"

/-- §4.3. The XML Schema string types in the OWL 2 datatype map. -/
abbrev XsdString (t : String) : Prop :=
  t = xsd "string" ∨ t = xsd "normalizedString" ∨ t = xsd "token" ∨
  t = xsd "language" ∨ t = xsd "Name" ∨ t = xsd "NCName" ∨ t = xsd "NMTOKEN"

/-- §4.5. -/
abbrev Binary (t : String) : Prop := t = xsd "hexBinary" ∨ t = xsd "base64Binary"

/-- §4.7. -/
abbrev Instant (t : String) : Prop := t = xsd "dateTime" ∨ t = xsd "dateTimeStamp"

abbrev Bound (f : String) : Prop :=
  f = xsd "minInclusive" ∨ f = xsd "maxInclusive" ∨
  f = xsd "minExclusive" ∨ f = xsd "maxExclusive"

abbrev Length (f : String) : Prop :=
  f = xsd "length" ∨ f = xsd "minLength" ∨ f = xsd "maxLength"

end DatatypeVocabulary
open DatatypeVocabulary

/-- §§4.1–4.8. rdfs:Literal is the top datatype of every Direct
interpretation and is separate from the names of the datatype map. -/
def StandardDatatype (d : WfIri) : Prop :=
  RealFamily d.val ∨ Floating d.val ∨ d.val = DS.rdfPlainLiteral.val ∨
  XsdString d.val ∨ d.val = xsd "boolean" ∨ Binary d.val ∨
  d.val = xsd "anyURI" ∨ Instant d.val ∨ d.val = rdfXMLLiteral.val

/-- §§4.1–4.8, including Table 4. Only basic language ranges are
admissible values for rdf:langRange. Neither xsd:boolean nor
rdf:XMLLiteral has normative constraining facets. -/
def NormativeFacet (d f : WfIri) : Prop :=
  ((RealFamily d.val ∨ Floating d.val ∨ Instant d.val) ∧ Bound f.val) ∨
  ((d.val = DS.rdfPlainLiteral.val ∨ XsdString d.val ∨ d.val = xsd "anyURI") ∧
    (Length f.val ∨ f.val = xsd "pattern")) ∨
  (d.val = DS.rdfPlainLiteral.val ∧
    f.val = "http://www.w3.org/1999/02/22-rdf-syntax-ns#langRange") ∨
  (Binary d.val ∧ Length f.val)

instance (d : WfIri) : Decidable (StandardDatatype d) := by
  unfold StandardDatatype
  infer_instance

instance (d f : WfIri) : Decidable (NormativeFacet d f) := by
  unfold NormativeFacet
  infer_instance

theorem NormativeFacet.standard {d f : WfIri} (h : NormativeFacet d f) :
    StandardDatatype d := by
  unfold StandardDatatype
  rcases h with ⟨h | h | h, _⟩ | ⟨h | h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [h] <;> simp

theorem not_standard_literal : ¬ StandardDatatype DS.rdfsLiteral := by decide
theorem not_standard_langString : ¬ StandardDatatype rdfLangString := by decide
theorem not_standard_dirLangString : ¬ StandardDatatype rdfDirLangString := by decide

#print axioms NormativeFacet.standard
#print axioms not_standard_literal

end L4Factoidal.OWL.Struct.DL
