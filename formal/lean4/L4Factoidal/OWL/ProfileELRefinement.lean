/-
OWL 2 Profiles §§2.2.1–2.2.5 and 6.1, second edition.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#OWL_2_EL

Refinement of the local EL classifier on structural axiom trees. This
link covers the local productions. The chain range condition in §2.2.6
belongs to the axiom closure, and is independent of this test.
-/
import L4Factoidal.OWL.ProfileEL
import L4Factoidal.OWL.ProfileVocabulary
import L4Factoidal.OWL.Profiles

namespace L4Factoidal.OWL.Profiles
open L4Factoidal.RDF Struct

/-- The declaration condition excludes precisely the prohibited EL
predefined datatype names and the two later RDF datatype names. -/
theorem EL.declaration_iff_allowed (i : WfIri) :
    EL.Declaration .datatype i ↔ NotLaterRdfDatatype i ∧ ¬ EL.Prohibited i := by
  rw [EL.Declaration, EL.prohibited_iff]
  grind

theorem elDeclaration_iff (k : EntityKind) (i : WfIri) :
    declarationOk elDatatypes [] k i = true ↔ EL.Declaration k i := by
  cases k <;> simp [declarationOk, dtOk, EL.Declaration, notLaterRdfDatatype_iff]
  grind

theorem elCEs_iff_grammar (cs : List ClassExpr) :
    elCEs cs = true ↔ ∀ c ∈ cs, EL.CE c := by
  simp only [elCEs_iff, elCE_iff]

theorem elSubProperty_iff (anns : List Annotation) (sub : SubObjProp) (sup : ObjPropExpr) :
    elAxiom (.subObjectPropertyOf anns sub sup) = true ↔
      EL.SubProperty sub ∧ NamedProp sup := by
  cases sub <;> simp [elAxiom, EL.SubProperty, List.all_eq_true, isNamedProp_iff]

section Grammar
attribute [local simp] elCE_iff elCEs_iff_grammar isNamedProp_iff isNamed_iff
  litOk_iff drOk_iff List.all_eq_true elDeclaration_iff notLaterRdfDatatype_iff

/-- Every accepted constructor has the premises of its EL production,
and each derivation supplies all checks on its written operands. -/
theorem elAxiom_iff (a : Axiom) : elAxiom a = true ↔ EL.AxiomOk a := by
  constructor
  · intro h
    cases a
    case subObjectPropertyOf =>
      obtain ⟨sub, sup⟩ := (elSubProperty_iff _ _ _).mp h
      exact .subObjectPropertyOf sub sup
    all_goals simp [elAxiom] at h
    all_goals constructor <;>
      first | exact h | exact h.1 | exact h.2 | exact h.1.1 | exact h.1.2
  · intro h
    cases h
    case subObjectPropertyOf sub sup => exact (elSubProperty_iff _ _ _).mpr ⟨sub, sup⟩
    all_goals simp_all [elAxiom]

end Grammar

theorem elAxiomSet_iff (xs : List Axiom) :
    xs.all elAxiom = true ↔ EL.AxiomSet (fun a => a ∈ xs) := by
  simp only [EL.AxiomSet, List.all_eq_true, elAxiom_iff]

theorem elAxioms_iff (o : Ontology) :
    o.axioms.all elAxiom = true ↔ EL.AxiomSet o.written.axioms :=
  elAxiomSet_iff o.axioms

theorem elAxioms_congr {o p : Ontology} (same : o.written.axioms = p.written.axioms) :
    o.axioms.all elAxiom = p.axioms.all elAxiom := by
  apply Bool.eq_iff_iff.mpr
  rw [elAxioms_iff, elAxioms_iff, same]

#print axioms EL.declaration_iff_allowed
#print axioms elDeclaration_iff
#print axioms elAxiom_iff
#print axioms elAxiomSet_iff
#print axioms elAxioms_iff
#print axioms elAxioms_congr

end L4Factoidal.OWL.Profiles
