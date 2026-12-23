/-
Conditional document evidence. The checked steps start with the
Functional Syntax reader's result. The prefix policy, IRIs and graph
mapping are separate from the answer under RDF-Based Semantics.
-/
import L4Factoidal.OWL.PrefixRefinement
import L4Factoidal.OWL.MappingForwardValidity
import L4Factoidal.OWL.RdfBased.ForwardCheck

namespace L4Factoidal.OWL.RdfBased.ForwardCheck
open L4Factoidal.RDF Spec2004 Mapping.ForwardData JointDatatypes

def document (text : String) (mode : FS.Prefix.Mode) (reason : Reason) : Bool :=
  decide (FS.Prefix.diagnose text mode = some true) &&
    (FS.parseOntology text).any fun u => Check.iris u && check u reason

/-- Conditional soundness.
Says: The selected prefix policy holds, a translation exists and all
translations are valid and inconsistent under the stated IRI and datatype
hypotheses.
Does not say: The reader recognises the full grammar or verifies profile
membership. -/
theorem document_sound (o : Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool)
    {text : String} {mode : FS.Prefix.Mode} {reason : Reason}
    (ok : document text mode reason = true) :
    (∃ ds, FS.Prefix.extract text = some ds ∧
      FS.Prefix.Accepts (fun s => isAbsoluteIri s = true) mode ds) ∧
    ∃ u, FS.parseOntology text = some u ∧ (∃ g, Maps u.written g) ∧
      ((∀ i, Check.Required u.written i → isAbsoluteIri i.val = true → iri i) →
      ∀ g, Maps u.written g → g.Valid (rdf o iri tag r).syntaxRules ∧
        ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = g)) := by
  obtain ⟨pre,body⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨(FS.Prefix.diagnose_iff text mode).mp (of_decide_eq_true pre),?_⟩
  cases parsed : FS.parseOntology text with
  | none => simp [parsed] at body
  | some u =>
    rw [parsed,Option.any_some] at body
    obtain ⟨guarded,hit⟩ := Bool.and_eq_true_iff.mp body
    obtain ⟨existsMap,all⟩ := sound o iri tag r multiple hit
    exact ⟨u,rfl,existsMap,fun accept g m => ⟨Check.valid accept guarded m,all g m⟩⟩

#print axioms document_sound
end L4Factoidal.OWL.RdfBased.ForwardCheck
