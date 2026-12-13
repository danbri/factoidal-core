/- Concrete RDFS range exclusion for the string, language string and
boolean map. Its RDFS model and countermodel are in Spec11Examples. -/
import L4Factoidal.RDF.Spec11Range
import L4Factoidal.RDF.Spec11Examples

namespace L4Factoidal.RDF.Spec11
open L4Factoidal.RDFS

private def familyOf : Value → Option ValueFamily
  | .datatype _ => none
  | .text _ => some .string
  | .lang .. => some .languageString
  | .bool _ => some .boolean

private theorem familyOf_space {s : WfIri} {v : stringsBool.Value}
    (h : InSpace stringsBool s v) : valueFamily s = familyOf v := by
  obtain ⟨l, rfl, _, hl⟩ := h
  simp only [sampleLexical] at hl
  split at hl
  · rename_i hd
    split at hl <;> cases hl
    rw [eq_of_beq hd]
    rfl
  · split at hl
    · rename_i hd
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hl
      rw [eq_of_beq hd]
      rfl
    · split at hl
      · rename_i hd
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hl
        rw [eq_of_beq hd]
        rfl
      · contradiction

theorem stringsBool_overlap : FamiliesRespectOverlap stringsBool :=
  fun _ _ _ _ _ hs ht => (familyOf_space hs).trans (familyOf_space ht).symm

/-- Concrete map, no free family or recognition hypotheses. -/
theorem stringsBool_rangeClash {xs : Graph} {ok : xs.isRdf11 = true}
    (detected : hasRangeDatatypeClash xs [xsdString, rdfLangString, xsdBoolean] = true)
    (i : DModel stringsBool) (hi : Rdfs i) : ¬ TrueIn i (Graph11.ofList xs ok) := by
  refine rangeClash_unsat stringsBool_overlap ?_ detected i hi
  intro c hc
  simpa [stringsBool] using hc

private def subject : WfIri := ⟨"https://example.org/s", rfl⟩
private def property : WfIri := ⟨"https://example.org/p", rfl⟩

private def rangeExample : Graph :=
  [⟨.iri property, rdfsRange, .iri xsdBoolean⟩,
    ⟨.iri subject, property, .literal (Literal.string "true")⟩]

/-- The string "true" is distinct from the boolean value true. -/
theorem string_outside_boolean (i : DModel stringsBool) (hi : Rdfs i) :
    ¬ TrueIn i (Graph11.ofList rangeExample rfl) :=
  stringsBool_rangeClash (by decide) i hi

#print axioms stringsBool_rangeClash
#print axioms string_outside_boolean

/-- Every XML 1.0 Char is an XML 1.1 Char. The converse fails for
U+0001, for instance. Compare the two versions of production [2]. -/
theorem char11_of_char10 {c : Char} (h : xmlChar c = true) :
    XML.XmlVersion.isChar .v11 c = true := by
  simp only [xmlChar, XML.XmlVersion.isChar, XML.XmlVersion.isCharCode, XML.isXml11CharCode,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  omega

theorem string_undefined {l : WfLiteral} (h : l.val.datatype = xsdString)
    (invalid : ¬ l.val.lexicalForm.toList.all xmlChar = true) :
    ¬ Defined stringsBool (.literal l) := by
  intro hd
  obtain ⟨v, hv⟩ := hd (.inl h)
  simp [stringsBool, sampleLexical, h, invalid] at hv

/-- The shared detector uses XML 1.1. Rejection there implies rejection
by XML 1.0, as required for the dated RDF 1.1 model. -/
private theorem illTyped_undefined {l : WfLiteral}
    (bad : literalIllFormed [xsdString, rdfLangString, xsdBoolean] l.val = true) :
    ¬ Defined stringsBool (.literal l) := by
  have known := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp bad).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with h | h | h
  · apply string_undefined h
    intro ok
    have valid := List.all_eq_true.mpr (fun c hc => char11_of_char10 (List.all_eq_true.mp ok c hc))
    rw [literalIllFormed, h, valid] at bad
    contradiction
  · revert bad
    simp only [literalIllFormed, h]
    intro bad
    contradiction
  · intro hd
    obtain ⟨v, hv⟩ := hd (.inr (.inr h))
    have invalid : boolean l.val.lexicalForm = none := by
      unfold boolean
      split <;> first | rfl | (rename_i eq; rw [literalIllFormed, h, eq] at bad; contradiction)
    simp only [stringsBool, sampleLexical, h, show (xsdBoolean == xsdString) = false from rfl,
      show (xsdBoolean == rdfLangString) = false from rfl, beq_self_eq_true, invalid] at hv
    contradiction

/-- The entire sufficient detector implies unsatisfiability in the
dated theory on this map, including ill-typed literals. -/
theorem stringsBool_inconsistent {xs : Graph} {ok : xs.isRdf11 = true}
    (detected : rdfsDInconsistent xs [xsdString, rdfLangString, xsdBoolean] = true)
    (i : DModel stringsBool) (hi : Rdfs i) : ¬ TrueIn i (Graph11.ofList xs ok) := by
  rcases Bool.or_eq_true_iff.mp detected with bad | excluded
  · obtain ⟨t, ht, hill⟩ := List.any_eq_true.mp bad
    rintro ⟨σ, sat⟩
    have hd := (sat t ht).1
    cases h : t.o <;> rw [h] at hill hd
    case iri | bnode => contradiction
    case tripleTerm => exact hd
    case literal l =>
      change (_ || false) = true at hill
      exact illTyped_undefined (Bool.or_eq_true_iff.mp hill |>.resolve_right (by decide)) hd
  · exact stringsBool_rangeClash excluded i hi

#print axioms stringsBool_inconsistent

private def malformed : Graph :=
  [⟨.iri subject, property, .literal ⟨⟨"yes", xsdBoolean, none, none⟩, rfl⟩⟩]

theorem malformed_boolean_unsat (i : DModel stringsBool) (hi : Rdfs i) :
    ¬ TrueIn i (Graph11.ofList malformed rfl) :=
  stringsBool_inconsistent (by decide) i hi

#guard !rdfsDInconsistent
  [⟨.iri subject, property, .literal ⟨⟨"1", xsdBoolean, none, none⟩, rfl⟩⟩]
  [xsdString, rdfLangString, xsdBoolean]
#print axioms malformed_boolean_unsat

end L4Factoidal.RDF.Spec11
