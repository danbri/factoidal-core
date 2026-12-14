/-
OWL 2 Conformance §§2.1.1, 3.1.1.1 and 3.2. A second normative
serialisation is another obligation, even for the same root.
-/
import L4Factoidal.OWL.ProfileIdentification

namespace L4Factoidal.OWL.Profiles.Identification.Tests
open Struct FS.Prefix

variable {V : Type} (iri : String → Prop) (F : DL.Family Unit)
  (standard : DS.DatatypeMap V) (p : Profile)

private def xml : Input Unit := ⟨.premise, .rdfXml True True, (), True⟩

-- The spelling of the IRI is the standard one. Merely declaring this
-- prefix is already forbidden in the 2012 functional-style syntax.
private def redundant : Input Unit :=
  ⟨.premise, .functional [("owl", "http://www.w3.org/2002/07/owl#")] True, (), True⟩

private def exampleTest (norm : Syntax → Prop) : Test Unit :=
  ⟨fun d => d = xml ∨ d = redundant, norm⟩

theorem one_syntax :
    (exampleTest (· = .rdfXml)).InProfile iri F standard p ↔ p.Conditions F standard () := by
  constructor
  · intro h
    exact (h xml ⟨.inl rfl, rfl⟩).2
  · rintro h d ⟨(rfl|rfl), hd⟩
    · exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, h⟩
    · cases hd

private def excludes (p : Profile) : Labels := ⟨fun _ => False, (· = p)⟩

theorem two_syntaxes :
    Accurate iri F standard p (exampleTest (fun _ => True)) (excludes p) false := by
  apply (accurate_negative_iff ..).mpr
  refine ⟨⟨rfl, id⟩, redundant, ⟨.inr rfl, trivial⟩, ?_⟩
  intro h
  exact h.1.1.1.2.2 _ (List.mem_singleton_self _) (by unfold Reserved; decide)

-- A non-conclusion cannot silently go unchecked.
theorem schema_required (t : Test Unit)
    (h : t.Required ⟨.nonConclusion, .owlXml False, (), True⟩) :
    ¬ t.InProfile iri F standard p :=
  fun positive => (positive _ h).1.1

theorem mapping_required (t : Test Unit)
    (h : t.Required ⟨.conclusion, .rdfXml True False, (), True⟩) :
    ¬ t.InProfile iri F standard p :=
  fun positive => (positive _ h).1.1.2

theorem no_inputs (b : Bool) (l : Labels) :
    ¬ Accurate iri F standard p ⟨fun _ => False, fun _ => True⟩ l b := by
  rintro ⟨⟨d, hd⟩, _⟩
  exact hd.1

example : ¬ ∃ b, Labels.Expected ⟨fun _ => False, fun _ => False⟩ p b :=
  (Labels.no_expectation ..).mpr Iff.rfl
example : ¬ ∃ b, Labels.Expected ⟨fun _ => True, fun _ => True⟩ p b :=
  (Labels.no_expectation ..).mpr Iff.rfl

#print axioms one_syntax
#print axioms two_syntaxes
#print axioms schema_required
#print axioms mapping_required
#print axioms no_inputs

end L4Factoidal.OWL.Profiles.Identification.Tests
