/-
OWL 2 Direct Semantics §§2.3.7–2.5. Transport a checked certificate on
the enumerated logical axioms to the axiom sets of resolved families.
The finite object domain is a choice made by one client. The statements
about satisfiability and entailment quantify over arbitrary domains.
-/
import L4Factoidal.OWL.MappingResolveDirect
import L4Factoidal.OWL.FiniteVerification

namespace L4Factoidal.OWL.Mapping.Resolve.Result
open L4Factoidal.RDF Struct

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
variable {r s : Retrieval} {start other : WfIri}

theorem verify_consistency (p : Result r start)
    (e : Verification.Evidence p.logical.axioms none) :
    e.answer = true ↔ DS.Satisfiable v (p.family.axiomSet p.root) := by
  rw [← p.logical_eq]
  exact Verification.consistency_sound v e

theorem verify_entailment (p : Result r start) (q : Result s other)
    (scope : StructuralCheck.InScope v q.logical)
    (e : Verification.Evidence p.logical.axioms (some q.logical.axioms)) :
    e.answer = true ↔ DS.Entails v (p.family.axiomSet p.root) (q.family.axiomSet q.root) := by
  rw [← p.logical_eq, ← q.logical_eq]
  exact Verification.entailment_sound v e scope

variable {standard : DS.DatatypeMap V} (C : DS.Context standard)

/-- §2.5. Map agreement comes from the shared context. The client must
also establish that every name is in scope and every literal denotes. -/
def theory (p : Result r start) (sp : StructuralCheck.InScope C.vocab p.logical) :
    C.Theory :=
  ⟨p.family.axiomSet p.root, by rw [← p.logical_eq]; exact sp⟩

theorem consistency_context (p : Result r start) (sp : StructuralCheck.InScope C.vocab p.logical)
    (e : Verification.Evidence p.logical.axioms none) :
    e.answer = true ↔ C.Consistent (p.theory C sp) :=
  p.verify_consistency C.vocab e

theorem entailment_context (p : Result r start) (q : Result s other)
    (sp : StructuralCheck.InScope C.vocab p.logical)
    (sq : StructuralCheck.InScope C.vocab q.logical)
    (e : Verification.Evidence p.logical.axioms (some q.logical.axioms)) :
    e.answer = true ↔ C.Consequence (p.theory C sp) (q.theory C sq) :=
  p.verify_entailment C.vocab q sq e

#print axioms consistency_context
#print axioms entailment_context
#print axioms verify_consistency
#print axioms verify_entailment
end L4Factoidal.OWL.Mapping.Resolve.Result
