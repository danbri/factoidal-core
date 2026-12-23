/-
For a resolved OWL 2 RDF family, decide §5.8 on all axioms at the
root. Every imported ontology still needs its own checks. Failure
for this witness alone does not exclude an alternative population.
-/
import L4Factoidal.OWL.MappingResolveDirect
import L4Factoidal.OWL.TypingCheck

namespace L4Factoidal.OWL.Mapping.Resolve.Result
open L4Factoidal.RDF Struct Struct.Structural

variable {V : Type} {r : Retrieval} {start : WfIri} (out : Result r start)

theorem typing_spec :
    (TypingCheck.check out.logical).Spec (out.family.identities out.root) := by
  apply TypingCheck.closure
  change image axiomId out.logical.written.axioms = image axiomId (out.family.axiomSet out.root)
  rw [out.logical_eq]

theorem typing_required {standard : DS.DatatypeMap V}
    (valid : out.family.Conditions standard out.root) :
    (TypingCheck.check out.logical).typed = true :=
  out.typing_spec.typed.mpr valid.atRoot.closure.typing

#print axioms typing_spec
#print axioms typing_required
end L4Factoidal.OWL.Mapping.Resolve.Result
