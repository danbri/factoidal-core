/-
Controls for Profiles §§2.2.1, 3.2.1 and 4.2.1. Counts refer to names,
including rdfs:Literal. They are independent of implementation limits
on the lexical spaces of the corresponding datatypes.
-/
import L4Factoidal.OWL.ProfileVocabulary

namespace L4Factoidal.OWL.Profiles.VocabularyTests
open L4Factoidal.RDF Struct.DL Struct.DL.DatatypeVocabulary

example : elDatatypes.length = 19 ∧ elDatatypes.Nodup := by decide
example : qlDatatypes.length = 19 ∧ qlDatatypes.Nodup := by decide
example : rlDatatypes.length = 32 ∧ rlDatatypes.Nodup := by decide
example : rlUnsupportedProperties.length = 4 ∧ rlUnsupportedProperties.Nodup := by decide

example : SharedDatatype DS.rdfsLiteral.val ∧ ¬ StandardDatatype DS.rdfsLiteral := by decide
example : SharedDatatype DS.rdfPlainLiteral.val ∧ SharedDatatype rdfXMLLiteral.val := by decide
example : SharedDatatype (xsd "dateTimeStamp") ∧ SharedDatatype (xsd "dateTime") := by decide
example : EL.Supported (owl "real") ∧ QL.Supported (owl "rational") := by decide
example : RL.Prohibited (owl "real") ∧ RL.Prohibited (owl "rational") := by decide
example : EL.Prohibited (xsd "language") ∧ QL.Prohibited (xsd "boolean") := by decide
example : RL.Supported (xsd "language") ∧ RL.Supported (xsd "boolean") := by decide
example : EL.Prohibited (xsd "float") ∧ QL.Prohibited (xsd "double") := by decide
example : SharedDatatype (xsd "nonNegativeInteger") ∧ EL.Prohibited (xsd "positiveInteger") :=
  by decide
example : RL.Supported (xsd "unsignedByte") ∧ QL.Prohibited (xsd "unsignedByte") := by decide

-- An unlisted name and a prohibited predefined name are different cases.
example : ¬ EL.Supported (xsd "duration") ∧ ¬ EL.Prohibited (xsd "duration") := by decide
example : ¬ QL.Supported rdfLangString.val ∧ ¬ RL.Supported rdfDirLangString.val := by decide

private def custom : WfIri := ⟨"urn:custom", rfl⟩
example : RL.Declaration .datatype custom ∧ ¬ RL.Supported custom.val := by
  rw [RL.declaration_iff_allowed]
  unfold NotLaterRdfDatatype
  decide

private def topLiteral : WfLiteral := ⟨⟨"value", DS.rdfsLiteral, none, none⟩, rfl⟩

example : LiteralAllowed (· ∈ elDatatypes) topLiteral := by
  exact ⟨rfl, (EL.supported_iff _).mp (by decide : EL.Supported DS.rdfsLiteral.val)⟩

example {V : Type} (D : DS.DatatypeMap V) : D.value topLiteral = none :=
  no_top_literal D rfl

end L4Factoidal.OWL.Profiles.VocabularyTests
