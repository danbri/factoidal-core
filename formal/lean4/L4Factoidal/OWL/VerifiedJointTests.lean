/-
Controls for the Direct checker under one OWL 2 datatype map.
They vary the external XSD pattern contract separately from the
language-tag grammar, XML syntax and language-filtering policy.
-/
import L4Factoidal.OWL.VerifiedJoint

namespace L4Factoidal.OWL.Mapping.Resolve.Verified.JointTests
open DS RdfBased.JointDatatypes

variable (o : Options)

/-- All certificate requirements can hold simultaneously. The fragment
witness establishes only the laws actually used by the pattern checker. -/
theorem simultaneous :
    let D := direct { o with patterns := fragment }
    (∀ ev : DatatypeCheck.Evidence, ev.requires D) ∧
    (∀ ev : Direct.Evidence, ev.requires D) ∧
    ∀ {xs : List Struct.Axiom} {goal : Option (List Struct.Axiom)}
      (e : Additional xs goal), e.requires D := by
  exact ⟨fun ev => ev.standard _ fragment_supports,
    fun ev => (ev.joint_iff _).mpr (fun _ => fragment_supports),
    fun e => e.joint _⟩

/-- A parameter may admit every form used by the checker but assign
the wrong meaning even to a one-letter pattern. -/
private def rejects : AnyUri.Patterns :=
  { fragment with accepts := fun _ _ => False }

private theorem rejects_fails : ¬ Supports rejects := by
  intro h
  have accepts := h.agreement (.branches ['a']) (by decide) "a" (by decide)
  exact accepts.mpr ((Pattern.Form.branches_iff _ _).mpr (by decide))

/-- Another parameter omits the required form itself. -/
private def missing : AnyUri.Patterns where
  legal s := s = ""
  accepts r s := r = s
  text := by rintro _ rfl; decide
  inhabited := ⟨"",rfl⟩

private theorem missing_fails : ¬ Supports missing := by
  intro h
  have legal := h.legal (.branches ['a']) (by decide)
  exact (by decide : "a" ≠ "") legal

theorem pattern_only :
    let e := Direct.Evidence.existing (.conditional .patternClash)
    ¬ e.requires (direct { o with patterns := rejects }) ∧
    ¬ e.requires (direct { o with patterns := missing }) ∧
    ∀ f : Direct.Evidence, f ≠ e → f.requires (direct o) := by
  intro e
  exact ⟨fun h => rejects_fails ((e.joint_iff _).mp h rfl),
    fun h => missing_fails ((e.joint_iff _).mp h rfl),
    fun f ne => (f.joint_iff o).mpr (fun eq => (ne eq).elim)⟩

#print axioms simultaneous
#print axioms pattern_only
end L4Factoidal.OWL.Mapping.Resolve.Verified.JointTests
