/-
Controls for the unprocessed string spaces of OWL 2 §4.3 and
XSD 1.1 Part 2 §§3.4.1–4 and 3.4.6–7.
-/
import L4Factoidal.OWL.DerivedStrings

namespace L4Factoidal.OWL.DS.DerivedStrings.Tests
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

private def norm : WfIri := ⟨xsd "normalizedString",rfl⟩
private def token : WfIri := ⟨xsd "token",rfl⟩
private def language : WfIri := ⟨xsd "language",rfl⟩
private def name : WfIri := ⟨xsd "Name",rfl⟩
private def ncname : WfIri := ⟨xsd "NCName",rfl⟩
private def nmtoken : WfIri := ⟨xsd "NMTOKEN",rfl⟩

#guard ¬ Named xsdString
#guard ¬ Named rdfPlainLiteral
#guard Valid norm " a  b "
#guard ¬ Valid norm "a\tb"
#guard ¬ Valid norm "a\rb"
#guard ¬ Valid norm "a\nb"
#guard ¬ Valid norm "a\x00b"
#guard Valid token ""
#guard Valid token "a b"
#guard ¬ Valid token " a"
#guard ¬ Valid token "a "
#guard ¬ Valid token "a  b"
#guard Valid token "a\u00a0\u00a0b"

-- The XSD pattern permits a one-letter first field.
#guard Valid language "x"
#guard Valid language "AbcDefGh-12345678-F"
#guard ¬ Valid language "abcdefghi"
#guard ¬ Valid language "a-123456789"
#guard ¬ Valid language "1-a"
#guard ¬ Valid language "en--US"
#guard ¬ Valid language "en-"
#guard ¬ Valid language "en_US"
#guard ¬ Valid language "é"

-- XML Name admits colons at any position. NCName admits none.
#guard Valid name ":prefix::local"
#guard ¬ Valid ncname "prefix:local"
#guard Valid ncname "_名.字\u0301"
#guard ¬ Valid name "\u0301x"
#guard Valid nmtoken "\u0301x"
#guard Valid nmtoken "9.-"
#guard ¬ Valid name "9.-"
#guard ¬ Valid nmtoken ""
#guard ¬ Valid nmtoken "a b"
#guard NameStartChar (Char.ofNat 0xeffff)
#guard ¬ NameChar (Char.ofNat 0xf0000)

/-- Case is part of the xsd:language value. Lowercasing the tag of
a language-tagged plain literal is a separate lexical mapping. -/
theorem distinct_case {A : Type} {D : DatatypeMap A} (L : Strings.Laws D) :
    Valid language "EN" ∧ Valid language "en" ∧
    L.encode (.text "EN") ≠ L.encode (.text "en") := by
  have upper : Valid language "EN" := by decide
  have lower : Valid language "en" := by decide
  refine ⟨upper,lower,fun eq => ?_⟩
  have same := L.injective (plain_member L.tags upper) (plain_member L.tags lower) eq
  exact (by decide : "EN" ≠ "en") (Strings.Value.text.inj same)

#print axioms distinct_case
end L4Factoidal.OWL.DS.DerivedStrings.Tests
