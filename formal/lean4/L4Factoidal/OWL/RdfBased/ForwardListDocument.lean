/-
Typed enumerations in Functional Syntax. The IRI premise covers the
nested terms of the complete mapping, including the final list cell.
-/
import L4Factoidal.OWL.RdfBased.ForwardDocument
import L4Factoidal.OWL.MappingForwardListsValidity
import L4Factoidal.OWL.RdfBased.ForwardListCheck

namespace L4Factoidal.OWL.RdfBased.ForwardListCheck
open L4Factoidal.RDF Spec2004 Mapping.ForwardLists JointDatatypes

def document (text : String) (mode : FS.Prefix.Mode) (reason : Reason) : Bool :=
  ForwardReader.review text mode (fun u => Check.iris u && check u reason)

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
  obtain ⟨header,u,parsed,accepted⟩ := (ForwardReader.review_iff ..).mp ok
  obtain ⟨guarded,hit⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨existsMap,all⟩ := sound o iri tag r multiple hit
  exact ⟨header,u,parsed,existsMap,fun accept g m => ⟨Check.valid accept guarded m,all g m⟩⟩

#print axioms document_sound
end L4Factoidal.OWL.RdfBased.ForwardListCheck
