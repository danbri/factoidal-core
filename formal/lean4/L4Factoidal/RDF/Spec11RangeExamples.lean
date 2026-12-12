/- Concrete RDFS range exclusion for the string, language string and
boolean map. Its RDFS model and countermodel are in Spec11Examples. -/
import L4Factoidal.RDF.Spec11Range
import L4Factoidal.RDF.Spec11Examples

namespace L4Factoidal.RDF.Spec11
open L4Factoidal.RDFS

private def familyOf : Value → ValueFamily
  | .text _ => .string
  | .lang .. => .languageString
  | .bool _ => .boolean

private theorem familyOf_space {s : WfIri} {v : stringsBool.Value}
    (h : InSpace stringsBool s v) : valueFamily s = some (familyOf v) := by
  obtain ⟨l, rfl, _, hl⟩ := h
  simp only [stringsBool] at hl
  split at hl
  · rename_i hd
    cases hl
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
theorem stringsBool_rangeClash {g : Graph11}
    (detected : hasRangeDatatypeClash g.val [xsdString, rdfLangString, xsdBoolean] = true)
    (i : DModel stringsBool) (hi : Rdfs i) : ¬ TrueIn i g := by
  refine rangeClash_unsat stringsBool_overlap ?_ detected i hi
  intro c hc
  simpa [stringsBool] using hc

private def subject : WfIri := ⟨"https://example.org/s", rfl⟩
private def property : WfIri := ⟨"https://example.org/p", rfl⟩

private def rangeExample : Graph11 :=
  ⟨[⟨.iri property, rdfsRange, .iri xsdBoolean⟩,
    ⟨.iri subject, property, .literal (Literal.string "true")⟩], rfl⟩

/-- The string "true" is distinct from the boolean value true. -/
theorem string_outside_boolean (i : DModel stringsBool) (hi : Rdfs i) :
    ¬ TrueIn i rangeExample :=
  stringsBool_rangeClash (by decide) i hi

#print axioms stringsBool_rangeClash
#print axioms string_outside_boolean

end L4Factoidal.RDF.Spec11
