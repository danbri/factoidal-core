import L4Factoidal.OWL.MappingAnnotationProperties
import L4Factoidal.OWL.MappingDecoration

/-!
Finite matcher for the last five rows of OWL 2 Mapping Table 16.
The caller supplies the definedness of AP. This per-triple operation
does not consume the graph or choose between Tables 16 and 17.
-/
namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF Struct

def annotationPropertyAxiom (ap : WfIri → Bool) (t : Triple) : Option Axiom :=
  match t with
  | ⟨.iri x, p, .iri y⟩ =>
    if p = rdfType ∧ (y = owlDeprecatedClass ∨ y = owlDeprecatedProperty) then
      some (deprecatedAxiom x)
    else if p = rdfsSubPropertyOf ∧ ap x ∧ ap y then
      some (.subAnnotationPropertyOf [] x y)
    else if p = rdfsDomain ∧ ap x then
      some (.annotationPropertyDomain [] x y)
    else if p = rdfsRange ∧ ap x then
      some (.annotationPropertyRange [] x y)
    else none
  | _ => none

theorem annotationPropertyAxiom_iff (ap : WfIri → Bool) (t : Triple) (a : Axiom) :
    annotationPropertyAxiom ap t = some a ↔
      AnnotationPropertyAxiom (fun i => ap i = true) t a := by
  constructor
  · intro h
    unfold annotationPropertyAxiom at h
    split at h <;> try contradiction
    split at h
    · rename_i e
      cases h
      rcases e with ⟨rfl, rfl | rfl⟩
      · exact .deprecatedClass _
      · exact .deprecatedProperty _
    split at h
    · rename_i e
      cases h
      obtain ⟨rfl, hx, hy⟩ := e
      exact .subProperty hx hy
    split at h
    · rename_i e
      cases h
      obtain ⟨rfl, hx⟩ := e
      exact .domain hx
    split at h
    · rename_i e
      cases h
      obtain ⟨rfl, hx⟩ := e
      exact .range hx
    contradiction
  · intro h
    cases h <;> simp_all +decide [annotationPropertyAxiom]

theorem annotationPropertyAxiom_none (ap : WfIri → Bool) (t : Triple) :
    annotationPropertyAxiom ap t = none ↔
      ¬ ∃ a, AnnotationPropertyAxiom (fun i => ap i = true) t a := by
  simp only [← annotationPropertyAxiom_iff]
  cases annotationPropertyAxiom ap t <;> simp

theorem annotationPropertyAxiom_inert {ap : WfIri → Bool} {t : Triple} {a : Axiom}
    (h : annotationPropertyAxiom ap t = some a) : Inert a := by
  cases (annotationPropertyAxiom_iff ..).mp h <;> exact True.intro

#print axioms annotationPropertyAxiom_iff
#print axioms annotationPropertyAxiom_none
#print axioms annotationPropertyAxiom_inert

end L4Factoidal.OWL.Mapping
