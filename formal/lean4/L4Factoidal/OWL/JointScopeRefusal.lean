/-
A positive diagnostic for one cause of logical scope failure in a
written OWL 2 document. A failed search says nothing. In particular,
a lexical occurrence in an annotation cannot trigger this test.
-/
import L4Factoidal.OWL.XmlCanonicalCheck
import L4Factoidal.OWL.JointScope

namespace L4Factoidal.OWL.JointScope
open Struct DS RdfBased.JointDatatypes

private def rejected : Axiom → Option String
  | .dataPropertyAssertion _ _ _ l | .negativeDataPropertyAssertion _ _ _ l =>
    if XmlCanonicalCheck.reject l then some l.val.lexicalForm else none
  | _ => none

def rejectedXml (p : Struct.Ontology) := (p.axioms.filterMap rejected).eraseDups

theorem rejected_congr {p q : Struct.Ontology} (same : ∀ a, a ∈ p.axioms ↔ a ∈ q.axioms)
    (s : String) : s ∈ rejectedXml p ↔ s ∈ rejectedXml q := by
  simp only [rejectedXml,List.mem_eraseDups,List.mem_filterMap,same]

variable (o : Options) (law : XmlLiteral.CanonicalStart o.xml)

include law

theorem outside (v : Vocabulary (direct o)) {p : Struct.Ontology} {s : String}
    (bad : s ∈ rejectedXml p) : ¬ StructuralCheck.InScope v p := by
  intro scope
  rw [rejectedXml,List.mem_eraseDups,List.mem_filterMap] at bad
  obtain ⟨a,mem,eq⟩ := bad
  have ha := scope a mem
  cases a <;> simp only [rejected] at eq <;> try contradiction
  all_goals
    rw [Scope.axiom] at ha
    split at eq
    · rename_i denied
      exact XmlCanonicalCheck.sound o law denied ha.2.2
    · contradiction

/-- Applies to this resolved reading. A statement about every possible
mapping of the source would additionally require a uniqueness argument. -/
theorem excludes_conditions {r : Mapping.Resolve.Retrieval} {start : RDF.WfIri}
    {p : Mapping.Resolve.Result r start} {s : String}
    (bad : s ∈ rejectedXml p.logical) : ¬ p.family.Conditions (direct o) p.root := by
  intro dl
  apply outside o law (vocab o) bad
  rw [StructuralCheck.InScope, p.logical_eq]
  exact dl.scope

#print axioms rejected_congr
#print axioms outside
#print axioms excludes_conditions
end L4Factoidal.OWL.JointScope
