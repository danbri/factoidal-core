/-
Controls for the infinitude consequence of OWL 2 RDF-Based Semantics
Tables 5.3, 5.9 and 5.15. A model of the rows used by the proof
exercises their existential requirements, including assertions about
the assertion properties themselves. No claim is made here about
the remaining OWL or datatype conditions.
-/
import L4Factoidal.OWL.RdfBased.NegativeInfinity

namespace L4Factoidal.OWL.RdfBased.NegativeInfinityTests
open L4Factoidal.RDF RL NegativeInfinity

private inductive Resource where
  | name (u : WfIri)
  | claim (subject property target : Resource)
  deriving DecidableEq

open Resource

/-- Each potential assertion has its own resource with prescribed
source and target. The middle link is present exactly when the edge
is absent. Its definition recurses on the strictly smaller subject,
even when the asserted property is owl:assertionProperty itself. -/
private def edge (a p b : Resource) : Prop :=
  if p = name owlSameAs then a = b
  else if p = name owlDifferentFrom then a ≠ b
  else if p = name RDFS.rdfType then
    b = name RDFS.rdfProperty ∨ b = name VocabularyTables.owlNegativePropertyAssertion
  else match a with
    | name _ => False
    | claim x q y =>
      if p = name owlSourceIndividual then x = b
      else if p = name owlTargetIndividual then y = b
      else p = name owlAssertionProperty ∧ q = b ∧ ¬ edge x q y

private def model : RDF.Interp where
  idom := Resource
  idomWit := name RDFS.rdfNil
  iIri := name
  iLit _ := name RDFS.rdfNil
  iTt := claim
  iext p a b := edge a p b

private theorem same : CondSameAsIdentity model := by
  change ∀ a b : Resource, edge a (name owlSameAs) b ↔ a = b
  intro a b
  rw [edge.eq_def, if_pos rfl]

private theorem diff (a b : Resource) :
    model.iext (model.iIri owlDifferentFrom) a b ↔ a ≠ b := by
  change edge a (name owlDifferentFrom) b ↔ a ≠ b
  rw [edge.eq_def,if_neg (by decide),if_pos rfl]

private theorem property (a : Resource) :
    icext model a (model.iIri RDFS.rdfProperty) := by
  change edge a (name RDFS.rdfType) (name RDFS.rdfProperty)
  rw [edge.eq_def,if_neg (by decide),if_neg (by decide),if_pos rfl]
  exact .inl rfl

private theorem assertion_iff (z a p b : Resource) :
    NegativeIndividual model z a p b ↔ z = claim a p b ∧ ¬ edge a p b := by
  cases z with
  | name u =>
    change (False ∧ _ ∧ _) ↔ name u = claim a p b ∧ _
    simp
  | claim x q y =>
    change (x = a ∧ (name owlAssertionProperty = name owlAssertionProperty ∧
      q = p ∧ ¬ edge x q y) ∧ y = b) ↔ claim x q y = claim a p b ∧ ¬ edge a p b
    constructor
    · rintro ⟨rfl,⟨_,rfl,absent⟩,rfl⟩
      exact ⟨rfl,absent⟩
    · rintro ⟨eq,absent⟩
      cases eq
      exact ⟨rfl,⟨rfl,rfl,absent⟩,rfl⟩

private theorem pattern : Pattern model :=
  of_rows same diff (property _) (property _)
    (fun z a p b h => ((assertion_iff z a p b).mp h).2)
    (fun a p b _ miss => ⟨claim a p b,(assertion_iff ..).mpr ⟨rfl,miss⟩⟩)

-- A second negative assertion can refer to the first witness and
-- to its own vocabulary. The assertionProperty edge to a wrong
-- property is absent, so the second witness has all three links.
example (a : Resource) :
    let z := claim a (name owlDifferentFrom) a
    NegativeIndividual model z a (name owlDifferentFrom) a ∧
    NegativeIndividual model (claim z (name owlAssertionProperty) (name owlSameAs))
      z (name owlAssertionProperty) (name owlSameAs) := by
  refine ⟨(assertion_iff ..).mpr ⟨rfl,fun h => (diff _ _).mp h rfl⟩,
    (assertion_iff ..).mpr ⟨rfl,?_⟩⟩
  intro hit
  change name owlAssertionProperty = name owlAssertionProperty ∧
    name owlDifferentFrom = name owlSameAs ∧ _ at hit
  exact (by decide : name owlDifferentFrom ≠ name owlSameAs) hit.2.1

example (xs : List Resource) : ∃ x, x ∉ xs := pattern.outside xs

-- The obstruction does not require supplying numerical parameters.
example (i : RDF.Interp) (h : Pattern i) {n : Nat} (e : Fin n → i.idom)
    (all : ∀ x, ∃ k, e k = x) : False := h.not_surjective e all

#print axioms pattern
end L4Factoidal.OWL.RdfBased.NegativeInfinityTests
