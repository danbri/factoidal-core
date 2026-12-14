/-
Controls for rdf:PlainLiteral §§2–3 and OWL 2 Structural Specification
§5.7, including the W3C examples with @ in the content.
-/
import L4Factoidal.OWL.StringSemantics

namespace L4Factoidal.OWL.DS.Strings.Tests
open L4Factoidal.RDF

/-- A finite sample of well-formed tags, including the unregistered
example from rdf:PlainLiteral §2. This exercises the grammar parameter. -/
private def sample : Tags where
  langtag t := t = "en" ∨ t = "EN" ∨ t = "de" ∨ t = "en-fubar"
  nonempty := by rintro _ (rfl | rfl | rfl | rfl) <;> decide
  noAt := by rintro _ (rfl | rfl | rfl | rfl) <;> decide
  lower := by
    rintro _ (rfl | rfl | rfl | rfl)
    · exact .inl (by cbv)
    · exact .inl (by cbv)
    · exact .inr (.inr (.inl (by cbv)))
    · exact .inr (.inr (.inr (by cbv)))

private noncomputable abbrev D := witness sample
private noncomputable abbrev laws := witnessLaws sample

/-- Realise the string map in an interpretation with identity embedding. -/
private noncomputable def I : Interpretation (Vocabulary.minimal D) Unit Value where
  objNonempty := ⟨()⟩
  defaultData := .text ""
  embed := id
  injective _ _ h := h
  cls c _ := c = DS.thing
  obj p _ _ := p = DS.topObject
  dp p _ _ := p = DS.topData
  named _ := ()
  anonymous _ := ()
  isNamed _ := True
  datatype t x := t = rdfsLiteral ∨ D.space t x
  thing _ := rfl
  nothing _ := by decide
  topObject _ _ := rfl
  bottomObject _ _ := by change DS.bottomObject ≠ DS.topObject; decide
  topData _ _ := rfl
  bottomData _ _ := by change DS.bottomData ≠ DS.topData; decide
  literalTop _ := .inl rfl
  agrees := by
    intro t ht x
    have ne : t ≠ rdfsLiteral := fun e => D.excludesLiteral (e ▸ ht)
    simp [ne]
  named_mem _ _ := True.intro

example : Text "\t\n\r😀\ufffd" := by decide
example : ¬ Text "\u0000" := by decide
example : ¬ Text "\ufffe" := by decide
example : ¬ Text "\uffff" := by decide

theorem same_content :
    literalTerm (plain "") ≠ literalTerm (Literal.string "") ∧
    I.literal (Literal.string "") = I.literal (plain "") :=
  ⟨by decide, (laws.literal_string_plain_iff I (by decide) (by decide)).mpr rfl⟩

theorem codepoints :
    I.literal (Literal.string "\u00e9") ≠ I.literal (plain "e\u0301") :=
  mt (laws.literal_string_plain_iff I (by decide) (by decide)).mp (by decide)

theorem last_separator :
    D.value (typed "Family Guy@FOX@") = some (.text "Family Guy@FOX") ∧
    D.value (typed "Family Guy@FOX@EN") = some (.tagged "Family Guy@FOX" "en") :=
  ⟨laws.value_plain (s := "Family Guy@FOX") (by decide),
    by
      have h := laws.value_tagged (s := "Family Guy@FOX") (t := "EN") (by decide) (.inr (.inl rfl))
      rw [show "EN".toLower = "en" by cbv] at h
      exact h⟩

theorem case_of_tag :
    I.literal (tagged "Family Guy" "EN") = I.literal (tagged "Family Guy" "en") :=
  (laws.literal_tagged_iff I (by decide) (.inr (.inl rfl)) (by decide) (.inl rfl)).mpr
    ⟨rfl, by cbv⟩

theorem pair_distinct :
    I.literal (tagged "some string" "en-fubar") ≠ I.literal (plain "some string") :=
  laws.literal_tagged_ne_plain I (by decide) (.inr (.inr (.inr rfl))) (by decide)

theorem different_ranges :
    I.datatype rdfPlainLiteral (I.literal (Literal.string "book")) ∧
    ¬ I.datatype xsdString (I.literal (tagged "book" "en")) := by
  constructor
  · apply laws.string_sub_plain I
    rw [(laws.literal_string_plain_iff I (s := "book") (t := "book") (by decide) (by decide)).mpr rfl]
    exact laws.plain_mem_string I (by decide)
  · exact laws.tagged_not_string I (by decide) (.inl rfl)

theorem rejected :
    D.value (typed "Family Guy") = none ∧ D.value (typed "Family Guy@12") = none :=
  ⟨laws.no_delimiter (by decide),
    laws.invalid_tag (s := "Family Guy") (t := "12") (by decide) (by decide)
      (by change ¬ ("12" = "en" ∨ "12" = "EN" ∨ "12" = "de" ∨ "12" = "en-fubar"); decide)⟩

#print axioms same_content
#print axioms codepoints
#print axioms last_separator
#print axioms case_of_tag
#print axioms pair_distinct
#print axioms different_ranges
#print axioms rejected

end L4Factoidal.OWL.DS.Strings.Tests
