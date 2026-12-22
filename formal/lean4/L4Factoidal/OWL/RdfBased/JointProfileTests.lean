/-
Profile vocabulary controls for the joint map, OWL 2 Profiles
§§2.2.1, 3.2.1 and 4.2.1. Availability of a datatype alone implies
neither admissibility of a document nor availability of a reasoner.
-/
import L4Factoidal.OWL.RdfBased.JointProfiles

namespace L4Factoidal.OWL.RdfBased.JointDatatypes.ProfileTests
open L4Factoidal.RDF DS Profiles

def truth : WfLiteral := ⟨⟨"true",xsdBoolean,none,none⟩,by decide⟩

variable (o : Options)

theorem truth_value :
    (selected o .el).value truth = none ∧
    (selected o .ql).value truth = none ∧
    ∃ a, (selected o .rl).value truth = some a ∧ (direct o).value truth = some a := by
  obtain ⟨b,h⟩ := boolean o
  have yes : (direct o).value truth = some (b true) := by
    change (direct o).lexical xsdBoolean "true" = _
    rw [h.lexical_eq]
    rfl
  unfold selected
  rw [DatatypeMap.selected_value,DatatypeMap.selected_value,DatatypeMap.selected_value,
    if_neg (by decide),if_neg (by decide),if_pos (by decide)]
  exact ⟨rfl,rfl,_,yes,yes⟩

/-- The two profiles supporting owl:real retain a value with no
lexical form. RL omits this datatype entirely. -/
theorem real_space :
    (∃ v, (selected o .el).space Numeric.realIRI v ∧
      (selected o .ql).space Numeric.realIRI v) ∧
    (∀ s, (selected o .el).lexical Numeric.realIRI s = none) ∧
    ¬ (selected o .rl).names Numeric.realIRI := by
  have el : permitted .el Numeric.realIRI := by decide
  have value := (numeric o).mem (Numeric.space_real (Numeric.RealValue.ofRat 0))
  have empty := DirectMap.real_empty (numeric o)
  rw [← el_ql]
  refine ⟨?_,?_,fun h => (by decide : ¬ permitted .rl Numeric.realIRI) h.2⟩
  · simp only [selected,DatatypeMap.select,if_pos el]
    exact ⟨_,value,value⟩
  · simp only [selected,DatatypeMap.select,if_pos el]
    exact empty

/-- rdfs:Literal is a permitted range in every profile and always
stays outside the datatype map. -/
theorem top (pr : Profile) : permitted pr rdfsLiteral ∧ ¬ (selected o pr).names rdfsLiteral :=
  ⟨by cases pr <;> decide,(selected o pr).excludesLiteral⟩

#print axioms truth_value
#print axioms real_space
#print axioms top
end L4Factoidal.OWL.RdfBased.JointDatatypes.ProfileTests
