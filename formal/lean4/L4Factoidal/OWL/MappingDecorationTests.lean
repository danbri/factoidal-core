/-
Controls for OWL 2 Structural Specification §2.1 and Direct Semantics §1.
-/
import L4Factoidal.OWL.MappingDecoration

namespace L4Factoidal.OWL.Mapping.Tests
open L4Factoidal.RDF Struct Structural

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def x : Annotation := .mk [] p (.iri q)
private def y : Annotation := .mk [] q (.anon "source")
private def nested : Annotation := .mk [x, y, y] p (.iri p)
private def swapped : Annotation := .mk [y, x] p (.iri p)

example : decorate [nested] (.annotationAssertion [x] p (.named q) (.anon "a")) =
    .annotationAssertion [nested] p (.named q) (.anon "a") := rfl

/-- Order and repetition disappear independently at both depths. -/
theorem two_levels (a : Axiom) :
    axiomId (decorate [x, nested, nested] a) = axiomId (decorate [swapped, x] a) := by
  have same : annotationId nested = annotationId swapped := by
    rw [nested, swapped, annotationId_eq_iff]
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    funext i
    simp [images, image, members, or_comm]
  rw [decorate_id_iff]
  refine ⟨?_, rfl⟩
  funext i
  simp [images, image, members, same, or_comm]

/-- The annotated axiom really is a different structural object. -/
theorem different_structure (a : Axiom) :
    axiomId (decorate [nested] a) ≠ axiomId (decorate [] a) := by
  intro h
  have eq := (decorate_id_iff _ _ _ _ |>.mp h).1
  have mem : images annotationId [nested] (annotationId nested) := ⟨nested, by simp [members], rfl⟩
  rw [eq] at mem
  simp [images, image, members] at mem

private def metadata : DS.Ontology := members [
  .declaration [nested] .annotationProperty p,
  .annotationAssertion [x] p (.named q) (.anon "a"),
  .subAnnotationPropertyOf [] p q,
  .annotationPropertyDomain [] q p,
  .annotationPropertyRange [] q q]

private theorem metadata_only : ∀ a, metadata a → Inert a := by
  intro a ha
  simp [metadata, members] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact True.intro

private def copies (P : DS.Ontology) : DS.Ontology :=
  Decorations P (fun _ xs => xs = [] ∨ xs = [nested])

private theorem duplicate_with_metadata (P : DS.Ontology) :
    Correspond P (fun a => copies P a ∨ metadata a) :=
  (correspond_decorations (fun _ xs => xs = [] ∨ xs = [nested])
    (fun _ _ => ⟨[], Or.inl rfl⟩)).trans (correspond_add_inert _ metadata_only)

variable {V Obj Data : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
variable (I : DS.Interpretation v Obj Data)

example (a : Axiom) : I.holds (decorate [nested] a) ↔ I.holds (decorate [] a) := by simp

example (P : DS.Ontology) : I.Model (fun a => copies P a ∨ metadata a) ↔ I.Model P :=
  (duplicate_with_metadata P).symm.model I

example (P : DS.Ontology) :
    DS.Satisfiable v P ↔ DS.Satisfiable v (fun a => copies P a ∨ metadata a) :=
  (duplicate_with_metadata P).satisfiable v

example (P Q : DS.Ontology) :
    DS.Entails v P Q ↔ DS.Entails v (fun a => copies P a ∨ metadata a)
      (image (decorate []) Q) :=
  (duplicate_with_metadata P).entails v (correspond_map Q (fun _ => []))

/-- Losing a logical assertion can change modelhood even when the
assertion is annotated and its individual is anonymous. -/
private def conflict : DS.Ontology :=
  fun a => a = .classAssertion [nested] (.cls DS.nothing) (.anon "a")

theorem omission : I.Model (fun _ => False) ∧ ¬ I.Model conflict := by
  refine ⟨I.satisfies_model (fun _ h => h.elim), ?_⟩
  rintro ⟨σ, h⟩
  have hs := h _ (Eq.refl _)
  rw [DS.Interpretation.holds, DS.Interpretation.expr] at hs
  exact I.nothing (σ "a") hs

theorem incomplete_choice : ¬ Correspond conflict (Decorations conflict (fun _ _ => False)) := by
  intro h
  obtain ⟨_, ⟨⟨_, _, _, impossible, _⟩, _⟩, _⟩ :=
    (correspond_iff.mp h).1 _ ⟨rfl, fun h => h⟩
  exact impossible

#print axioms two_levels
#print axioms duplicate_with_metadata
#print axioms omission
#print axioms incomplete_choice

end L4Factoidal.OWL.Mapping.Tests
