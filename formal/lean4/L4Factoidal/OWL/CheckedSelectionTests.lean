/-
Controls for the partial structural API. A missing document, a failed
search and a reported failure have different roles. The ontology checks
also exercise §3.1.2 on positive and negative labels with one premise.
-/
import L4Factoidal.OWL.CheckedSelection

namespace L4Factoidal.OWL.CheckedStructure.Tests
open L4Factoidal.RDF Struct Profiles.Identification RdfBased.JointDatatypes

private def a : WfIri := ⟨"urn:checked:a",rfl⟩
private def b : WfIri := ⟨"urn:checked:b",rfl⟩
private def same : Ontology := { axioms :=
  [.declaration [] .namedIndividual a,.declaration [] .namedIndividual b,
   .sameIndividual [] [.named a,.named b]] }

private def cfg : Config := {}
private def input : Purpose → Option Source
  | .premise | .conclusion => Source.standalone {}
  | .nonConclusion => Source.standalone same
  | .input => none

-- An equality has a model and also a counterexample on an empty
-- premise. OWL does not impose distinctness of the two names.
#guard cfg.reading .consistency input == ⟨some true,none⟩
#guard cfg.reading .positive input == ⟨some true,some true⟩
#guard cfg.reading .negative input == ⟨some false,some true⟩
#guard (cfg.reading .consistency input).judge .consistency == some true
#guard (cfg.reading .inconsistency input).judge .inconsistency == some false
#guard (cfg.reading .positive input).judge .positive == some true
#guard (cfg.reading .negative input).judge .negative == some true

private def missing : Purpose → Option Source
  | .conclusion => none
  | r => input r

#guard (cfg.reading .positive missing).judge .positive == none
#guard cfg.reading .negative missing == cfg.reading .negative input
#guard (cfg.reading .positive (fun _ => none)).answer == none
#guard (cfg.ask (Source.standalone {}) (some none)).answer == none
#guard (cfg.ask none (some (Source.standalone {}))).answer == none

-- A raw entailment answer alone cannot validate either task.
#guard (Review.mk (some true) none).judge .positive == none
#guard (Review.mk (some false) none).judge .negative == none
#guard (Review.mk (some true) (some false)).judge .positive == some false
#guard (Review.mk (some false) (some false)).judge .negative == some false
#guard (Review.mk (some true) none).judge .negative == some false
#guard (Review.mk (some false) none).judge .positive == some false

#guard response none none == .unknown
#guard response none (some false) == .definite false
#guard response (some .parsing) (some true) == .error
#guard response (some .lexicalLimit) none == .error
#guard response (some .computation) (some false) == .error
#guard response (some .unsupportedDatatype) none == .error

-- The modelled DL conditions are checked on the ontology sources,
-- including the multiplicity of an unordered collection.
private def repeated : Ontology := { axioms :=
  [.declaration [] .namedIndividual a,.sameIndividual [] [.named a,.named a]] }
#guard (Source.standalone repeated).isSome
#guard ((Source.standalone repeated).bind cfg.consistency).isNone

/-- Exclusion.
Says: No selection can use a matching conclusion supplied only in
RDF/XML to complete a Functional Syntax entailment test.
Does not say: Such a conclusion cannot be serialised in Functional Syntax. -/
theorem wrong_form {Id : Type} {test : Test Id}
    (required : test.normative .functional)
    (onlyXml : ∀ d, test.supplied d → d.purpose = .conclusion → d.form.kind = .rdfXml)
    (denotes : Input Id → DS.Ontology → Prop) (chosen : Conformance.Task.Readings) :
    ¬ Conformance.Task.Selects .positive test denotes chosen := by
  apply Conformance.Task.no_selection _ _ _ _ required (role := .conclusion) (.inr rfl)
  intro d present kind purpose
  rw [onlyXml d present purpose] at kind
  contradiction

#print axioms wrong_form
end L4Factoidal.OWL.CheckedStructure.Tests
