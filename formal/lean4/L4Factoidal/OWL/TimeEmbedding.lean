/-
The combined datatype map and the time instants of OWL 2 Structural
Specification §4.7 use disjoint sets of datatype names.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Time_Instants
-/
import L4Factoidal.OWL.FloatingMap

namespace L4Factoidal.OWL.DS.Floating
open L4Factoidal.RDF Struct.DL.DatatypeVocabulary

/-- Every name in this partial map belongs to the OWL 2 datatype
vocabulary. This is a one-way inclusion. -/
theorem combined_standard (T : Strings.Tags) (R : Rule) (t : WfIri)
    (ht : (combined T R).names t) : Struct.DL.StandardDatatype t := by
  rcases (names T R t).mp ht with ⟨k, hk⟩ | ⟨f, hf⟩
  · unfold Primitive.kind at hk
    split at hk
    · exact .inl (by assumption)
    split at hk
    · rename_i texts
      rcases texts with rfl | rfl <;> decide
    split at hk
    · rename_i boolean
      subst t
      decide
    · contradiction
  · cases format_eq_some.mp hf
    cases f <;> decide

/-- Neither xsd:dateTime nor xsd:dateTimeStamp occurs among the
existing names, independently of the rounding rule or tag grammar. -/
theorem combined_not_instant (T : Strings.Tags) (R : Rule) (t : WfIri)
    (ht : (combined T R).names t) : ¬ Instant t.val := by
  intro instant
  have missing : Primitive.kind t = none ∧ format t = none := by
    rcases instant with date | stamp
    · rw [show t = (⟨xsd "dateTime", rfl⟩ : WfIri) from Subtype.ext date]
      decide
    · rw [show t = (⟨xsd "dateTimeStamp", rfl⟩ : WfIri) from Subtype.ext stamp]
      decide
  simp [names, missing.1, missing.2] at ht

theorem not_instant (T : Strings.Tags) (t : WfIri) :
    (witness T).names t → ¬ Instant t.val :=
  combined_not_instant T reference t

#print axioms combined_standard
#print axioms combined_not_instant
#print axioms not_instant

end L4Factoidal.OWL.DS.Floating
