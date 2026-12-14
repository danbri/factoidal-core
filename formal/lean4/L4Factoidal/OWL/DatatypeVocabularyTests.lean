/-
OWL 2 Structural Specification §4 and Profiles §§2.2.1, 3.2.1 and 4.2.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Datatype_Maps
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/

Cross-check the predicates against an enumeration and against the
separate profile vocabularies. The enumeration serves only this test.
-/
import L4Factoidal.OWL.DatatypeVocabulary
import L4Factoidal.OWL.ProfileSpec

namespace L4Factoidal.OWL.Struct.DL.DatatypeVocabulary.Tests
open L4Factoidal.RDF Profiles

private def names : List String :=
  [owl "real", owl "rational", xsd "decimal", xsd "integer", xsd "nonNegativeInteger",
   xsd "nonPositiveInteger", xsd "positiveInteger", xsd "negativeInteger", xsd "long",
   xsd "int", xsd "short", xsd "byte", xsd "unsignedLong", xsd "unsignedInt",
   xsd "unsignedShort", xsd "unsignedByte", xsd "double", xsd "float", DS.rdfPlainLiteral.val,
   xsd "string", xsd "normalizedString", xsd "token", xsd "language", xsd "Name",
   xsd "NCName", xsd "NMTOKEN", xsd "boolean", xsd "hexBinary", xsd "base64Binary",
   xsd "anyURI", xsd "dateTime", xsd "dateTimeStamp", rdfXMLLiteral.val]

theorem standard_iff (d : WfIri) : StandardDatatype d ↔ d.val ∈ names := by
  simp only [names, List.mem_cons, List.not_mem_nil, or_false]
  simp only [StandardDatatype, RealFamily, Floating, XsdString, Binary, Instant, or_assoc]

theorem count : names.length = 33 ∧ names.Nodup := by decide
private theorem to_profiles : (DS.rdfsLiteral.val :: names) ⊆ elDatatypes ++ rlDatatypes := by decide
private theorem from_profiles : elDatatypes ++ rlDatatypes ⊆ (DS.rdfsLiteral.val :: names) := by decide

/-- The profile lists together cover the map, plus the top datatype.
EL and QL have the same named datatypes. -/
theorem profile_union (d : WfIri) :
    StandardDatatype d ↔ d ≠ DS.rdfsLiteral ∧
      (d.val ∈ elDatatypes ∨ d.val ∈ qlDatatypes ∨ d.val ∈ rlDatatypes) := by
  rw [qlDatatypes, or_self_left, ← List.mem_append]
  constructor
  · intro h
    exact ⟨fun e => not_standard_literal (e ▸ h),
      to_profiles (List.mem_cons_of_mem _ ((standard_iff d).mp h))⟩
  · rintro ⟨ne, mem⟩
    rcases List.mem_cons.mp (from_profiles mem) with e | h
    · exact False.elim (ne (Subtype.ext e))
    · exact (standard_iff d).mpr h

private def x (s : String) (h : isIri (xsd s) = true := by decide) : WfIri := ⟨xsd s, h⟩
private def real : WfIri := ⟨owl "real", rfl⟩
private def rational : WfIri := ⟨owl "rational", rfl⟩
private def langRange : WfIri := ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#langRange", rfl⟩

example : NormativeFacet real (x "minInclusive") := by decide
example : NormativeFacet rational (x "maxExclusive") := by decide
example : NormativeFacet (x "unsignedShort") (x "minExclusive") := by decide
example : NormativeFacet (x "float") (x "maxInclusive") := by decide
example : NormativeFacet DS.rdfPlainLiteral langRange := by decide
example : NormativeFacet (x "language") (x "pattern") := by decide
example : ¬ NormativeFacet xsdString langRange := by decide
example : NormativeFacet (x "base64Binary") (x "length") := by decide
example : ¬ NormativeFacet (x "hexBinary") (x "pattern") := by decide
example : NormativeFacet (x "anyURI") (x "pattern") := by decide
example : NormativeFacet (x "dateTimeStamp") (x "minInclusive") := by decide
example : ¬ NormativeFacet xsdDecimal (x "totalDigits") := by decide
example : ¬ StandardDatatype (x "date") := by decide
example : ¬ StandardDatatype (x "dayTimeDuration") := by decide
example : ¬ StandardDatatype ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#JSON", rfl⟩ := by decide

private theorem facet_kind {d f : WfIri} (h : NormativeFacet d f) :
    NormativeFacet d (x "minInclusive") ∨ NormativeFacet d (x "length") := by
  rcases h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩ | ⟨a, _⟩
  · exact .inl (.inl ⟨a, .inl rfl⟩)
  · exact .inr (.inr (.inl ⟨a, .inl (.inl rfl)⟩))
  · exact .inr (.inr (.inl ⟨.inl a, .inl (.inl rfl)⟩))
  · exact .inr (.inr (.inr (.inr ⟨a, .inl rfl⟩)))

theorem boolean_no_facet (f : WfIri) : ¬ NormativeFacet xsdBoolean f := by
  intro h
  have bad := facet_kind h
  exact (by decide : ¬ (NormativeFacet xsdBoolean (x "minInclusive") ∨
    NormativeFacet xsdBoolean (x "length"))) bad

theorem xml_no_facet (f : WfIri) : ¬ NormativeFacet rdfXMLLiteral f := by
  intro h
  have bad := facet_kind h
  exact (by decide : ¬ (NormativeFacet rdfXMLLiteral (x "minInclusive") ∨
    NormativeFacet rdfXMLLiteral (x "length"))) bad

#print axioms count
#print axioms profile_union
#print axioms boolean_no_facet
#print axioms xml_no_facet

end L4Factoidal.OWL.Struct.DL.DatatypeVocabulary.Tests
