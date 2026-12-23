/-
OWL 2 Conformance §§3.2.3–7. The input table covers every required
purpose in each normative syntax. The profile label is never an input
to aggregation. Functional prefix checks apply to written declarations.
-/
import L4Factoidal.OWL.JointProfileReadings
import L4Factoidal.OWL.JointProfileHeaders

namespace L4Factoidal.OWL.JointIdentification.Tests
open L4Factoidal.RDF Struct Profiles Profiles.Identification JointFamily JointProfileHeaders

#guard aggregate [] == .pending
#guard aggregate [none] == .pending
#guard aggregate [some .certified,none] == .pending
#guard aggregate [some .certified,some .pending] == .pending
#guard aggregate [none,some .certified,some .excluded] == .excluded
#guard aggregate [some .excluded,some .excluded,some .pending] == .excluded
#guard aggregate [some .certified,some .certified] == .certified

private def builtin := [("owl","http://www.w3.org/2002/07/owl#")]
private def once := [("ex","https://example.org/")]
private def changed := [("ex","https://elsewhere.example/")]

#guard names []
#guard names once
#guard !names builtin
#guard !names (once ++ once)
#guard !names (once ++ changed)
#guard FS.Prefix.check .tolerant builtin
#guard FS.Prefix.check .tolerant (once ++ once)
#guard !FS.Prefix.check .tolerant (once ++ changed)
#guard !FS.Prefix.check .strict builtin

private def premise : Input Unit := ⟨.premise,.rdfXml True True,(),True⟩
private def other : Input Unit := ⟨.nonConclusion,.functional builtin True,(),True⟩
private def test : Test Unit := ⟨fun d => d = premise ∨ d = other, fun _ => True⟩

/-- A single non-conclusion redeclares a reserved prefix. No change to
a family, datatype interpretation or IRI policy can repair the header. -/
theorem nonConclusion {V : Type} (iri : String → Prop) (D : DS.DatatypeMap V) (p : Profile)
    (candidate : Input Unit → DL.Family Unit → Prop) : ¬test.AdmitsProfile iri D p candidate :=
  excludes_all iri D p (d := other) ⟨.inr rfl,trivial⟩
    (ds := builtin) (grammar := True) rfl (by decide +kernel)

/-- In the absence of a header diagnostic, a missing row gives no
evidence for either polarity. Even a missing sibling cannot hide
a known exclusion. -/
theorem missing (x : Reading) (p : Profile) :
    identify [(premise,some x),(other,none)] p =
      if x.profile p = .excluded then .excluded else .pending := by
  unfold identify
  simp only [List.map_cons,List.map_nil,Option.map_some,Option.map_none]
  cases x.profile p <;> decide

#print axioms nonConclusion
#print axioms missing
end L4Factoidal.OWL.JointIdentification.Tests
