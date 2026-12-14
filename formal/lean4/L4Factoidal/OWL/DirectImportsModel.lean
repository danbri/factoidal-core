/-
OWL 2 Structural Specification §§3.4–3.5, 5.6.2 and Direct Semantics
§§2.3.7–2.4, second edition (11 December 2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Each source has its own anonymous assignment. All sources share the
object and data domains and all the other interpretation components.
A source reached more than once has a single set of local axioms.
After standardisation apart these conditions are equivalent to one
assignment on the union. The proof works with infinitely many sources.
-/
import L4Factoidal.OWL.DirectLocality
import L4Factoidal.OWL.DirectOntologyLaws

namespace L4Factoidal.OWL.DS
open Struct Struct.Imports

variable {V Obj Data Id : Type} {D : DatatypeMap V} {v : Vocabulary D}

namespace Interpretation

variable (I : Interpretation v Obj Data)
variable (edge : Id → Id → Prop) (root : Id) (sources : Id → Ontology)

/-- The edge relation can be supplied by Imports.Directly. It is
independent of retrieval order and import traversal strategy. The
anonymous names of the sources can still coincide at this boundary. -/
def ModelsImports : Prop := ∀ o, Closure edge root o → I.Model (sources o)

theorem modelsImports_congr {P Q : Id → Ontology}
    (same : ∀ o, Closure edge root o →
      Structural.SameElements Structural.axiomId (P o) (Q o)) :
    I.ModelsImports edge root P ↔ I.ModelsImports edge root Q :=
  ⟨fun h o ho => (I.model_congr (same o ho)).mp (h o ho),
   fun h o ho => (I.model_congr (same o ho)).mpr (h o ho)⟩

/-- A single assignment for the union always restricts to witnesses
for the sources. The converse requires disjoint anonymous scopes. -/
theorem modelsImports_of_union (h : I.Model (fun a => ∃ o, Closure edge root o ∧ sources o a)) :
    I.ModelsImports edge root sources :=
  fun o ho => I.model_subset h (fun _ ha => ⟨o, ho, ha⟩)

/-- A source can reuse a label in multiple axioms, so the same
assignment must serve all of its axioms. Separation across sources
lets us choose a single global assignment. -/
private theorem glue (fallback : String → Obj) {uses : Axiom → String → Prop}
    (apart : Apart uses sources) (σ : Id → String → Obj) :
    ∃ τ : String → Obj, ∀ o a b, sources o a → uses a b → σ o b = τ b := by
  classical
  let admits (b : String) (o : Id) := ∃ a, sources o a ∧ uses a b
  refine ⟨fun b => if h : ∃ o, admits b o then σ h.choose b else fallback b, ?_⟩
  intro o a b ha hb
  have hex : ∃ p, admits b p := ⟨o, a, ha, hb⟩
  simp only [dif_pos hex]
  obtain ⟨a', ha', hb'⟩ := hex.choose_spec
  exact congrArg (fun p => σ p b) (apart o _ _ _ b ha ha' hb hb')

/-- The premise about uses is checked by Scope.axiom over a restricted
vocabulary. Understating the anonymous names in a logical axiom would
invalidate that premise. Annotations impose no logical conditions. -/
theorem model_axiomClosure_iff {uses : Axiom → String → Prop}
    (apart : Apart uses sources)
    (scope : ∀ o, Closure edge root o → ∀ a, sources o a →
      Scope.axiom (Scope.localVocab v (uses a)) a) :
    I.Model (axiomClosure edge root sources uses apart) ↔
      I.ModelsImports edge root sources := by
  refine ⟨I.modelsImports_of_union edge root sources, ?_⟩
  intro h
  have localWitnesses : ∀ o, ∃ σ, Closure edge root o → (I.reassign σ).Satisfies (sources o) := by
    intro o
    by_cases ho : Closure edge root o
    · obtain ⟨σ, ok⟩ := h o ho
      exact ⟨σ, fun _ => ok⟩
    · exact ⟨I.anonymous, fun bad => False.elim (ho bad)⟩
  obtain ⟨σ, ok⟩ := Classical.axiomOfChoice localWitnesses
  obtain ⟨τ, agrees⟩ := glue sources I.anonymous apart σ
  refine ⟨τ, ?_⟩
  rintro a ⟨o, ho, ha⟩
  have eq : ∀ b, uses a b → σ o b = τ b := fun b => agrees o a b ha
  exact (I.holds_local (scope o ho a ha) eq).mp (ok o ho a ha)

/-- The same statement when the axiom closure uses the identities of
Structural Specification §2.1. -/
theorem modelIds_axiomClosure_iff {uses : Axiom → String → Prop}
    (apart : Apart uses sources)
    (scope : ∀ o, Closure edge root o → ∀ a, sources o a →
      Scope.axiom (Scope.localVocab v (uses a)) a) :
    I.modelIds (Structural.image Structural.axiomId
      (axiomClosure edge root sources uses apart)) ↔
      I.ModelsImports edge root sources :=
  (I.modelIds_image _).trans (I.model_axiomClosure_iff edge root sources apart scope)

#print axioms modelsImports_congr
#print axioms model_axiomClosure_iff
#print axioms modelIds_axiomClosure_iff

end Interpretation
end L4Factoidal.OWL.DS
