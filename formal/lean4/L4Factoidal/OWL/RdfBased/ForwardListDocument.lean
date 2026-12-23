/-
Typed enumerations and datatype restrictions in Functional Syntax.
The IRI premise covers the nested terms of the complete mapping,
including the final list cell and its facet argument.
-/
import L4Factoidal.OWL.RdfBased.ForwardDocument
import L4Factoidal.OWL.MappingForwardListsValidity
import L4Factoidal.OWL.RdfBased.ForwardListCheck
import L4Factoidal.OWL.RdfBased.ForwardFacetCheck

namespace L4Factoidal.OWL.RdfBased
open L4Factoidal.RDF Spec2004 Mapping.ForwardLists JointDatatypes

namespace ForwardReader

def Reviewed (o : Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) (text : String) (mode : FS.Prefix.Mode) : Prop :=
    (∃ ds, FS.Prefix.extract text = some ds ∧
      FS.Prefix.Accepts (fun s => isAbsoluteIri s = true) mode ds) ∧
    ∃ u, FS.parseOntology text = some u ∧ (∃ g, Maps u.written g) ∧
      ((∀ i, Check.Required u.written i → isAbsoluteIri i.val = true → iri i) →
      ∀ g, Maps u.written g → g.Valid (rdf o iri tag r).syntaxRules ∧
        ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = g))

theorem reviewed (o : Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) {test : Struct.Ontology → Bool}
    (sound : ∀ {u}, test u = true → (∃ g, Maps u.written g) ∧
      ∀ g, Maps u.written g → ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = g))
    {text : String} {mode : FS.Prefix.Mode}
    (ok : review text mode (fun u => Check.iris u && test u) = true) :
    Reviewed o iri tag r multiple text mode := by
  obtain ⟨header,u,parsed,accepted⟩ := (review_iff ..).mp ok
  obtain ⟨guarded,hit⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨existsMap,all⟩ := sound hit
  exact ⟨header,u,parsed,existsMap,fun accept g m => ⟨Check.valid accept guarded m,all g m⟩⟩

#print axioms reviewed
end ForwardReader

namespace ForwardListCheck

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
    ForwardReader.Reviewed o iri tag r multiple text mode :=
  ForwardReader.reviewed o iri tag r multiple (test := fun u => check u reason)
    (fun hit => sound o iri tag r multiple hit) ok

#print axioms document_sound
end ForwardListCheck

namespace ForwardFacetCheck

def document (text : String) (mode : FS.Prefix.Mode) : Bool :=
  ForwardReader.review text mode (fun u => Check.iris u && check u)

/-- Conditional soundness under the printed guard.
Says: Every translation of the recovered structure lacks a model under
the joint map. The same prefix and IRI requirements apply as for lists.
Does not say: the source text is a legal OWL 2 DL document. -/
theorem document_sound (o : Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) {text : String} {mode : FS.Prefix.Mode}
    (ok : document text mode = true) :
    ForwardReader.Reviewed o iri tag r multiple text mode :=
  ForwardReader.reviewed o iri tag r multiple (test := check) (sound o iri tag r multiple) ok

#print axioms document_sound
end ForwardFacetCheck
end L4Factoidal.OWL.RdfBased
