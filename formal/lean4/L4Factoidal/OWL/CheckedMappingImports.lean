/-
OWL 2 Structural Specification §3.6 and Direct Semantics §§2.1–2.5
(2012). Use the resolved family itself to witness CP 1–6. The logical
axioms passed to the structural checker must be its full axiom closure.
When changing the Table 5 reading, agreement concerns population of
the family after inclusion of any headerless graphs.
-/
import L4Factoidal.OWL.CheckedStructure
import L4Factoidal.OWL.MappingFirstTasks
import L4Factoidal.OWL.MappingFirstFamilyCheck

namespace L4Factoidal.OWL.CheckedStructure.Source
open L4Factoidal.RDF Mapping RdfBased.JointDatatypes

variable {r : Resolve.Retrieval} {start : WfIri} (out : Resolve.Result r start)
    {mode : Policy} {o : Options} {xml : Prop}

/-- Soundness.
Says: The accepted source supplies a DL input on the resolver's
retrieval under any Table 5 reading that preserves population there.
Does not say: The selected family is the only possible population. -/
theorem resolved_input {reading : FirstReading} (law : mode.Allows o)
    (ok : (resolved out).accepts mode = true) (syntaxOk : xml)
    (same : reading.Agrees (r.source start xml)) :
    reading.DLInput (r.source start xml) (JointScope.vocab o) (resolved out).theory := by
  refine ⟨syntaxOk,scope law ok,?_⟩
  apply (FirstReading.admits_iff _ _ same _).mpr
  exact out.admits _ ⟨conditions law ok (resolved_valid out),out.logical_eq.symm⟩

/-- Specialisation.
Says: The resolver uses the IRI-or-blank reading throughout the
imports closure, so this case needs no extra comparison.
Does not say: The resolver succeeds on every OWL 2 DL document. -/
theorem resolved_input_base (law : mode.Allows o) (ok : (resolved out).accepts mode = true)
    (syntaxOk : xml) :
    FirstReading.DLInput .iriOrBlank (r.source start xml) (JointScope.vocab o)
      (resolved out).theory :=
  resolved_input out law ok syntaxOk
    (fun F root doc => FirstReading.populated_iriOrBlank F start root doc)

/-- Transfer.
Says: A positive comparison on the actual retrieval table justifies
the same axiom closure under the any-object reading of Table 5.
Does not say: Agreement on the unexpanded root alone suffices. -/
theorem resolved_input_broad {docs : FirstCheck.Documents} (law : mode.Allows o)
    (ok : (resolved out).accepts mode = true) (syntaxOk : xml)
    (fetch_eq : r.fetch = HeaderFailureCheck.den (FirstCheck.fetch docs))
    (agrees : FirstCheck.agreeAt docs start = true) :
    FirstReading.DLInput .anyObject (r.source start xml) (JointScope.vocab o)
      (resolved out).theory := by
  apply resolved_input out law ok syntaxOk
  intro F root doc
  simp only [Resolve.Retrieval.source,fetch_eq]
  exact FirstCheck.agreeAt_sound agrees F root doc

#print axioms resolved_input
#print axioms resolved_input_base
#print axioms resolved_input_broad
end L4Factoidal.OWL.CheckedStructure.Source
