/-
OWL 2 Structural Specification §§3.4, 5.6.2, 8–10 and Direct Semantics
§§1, 2.1, 2.4 (Second Edition, 11 December 2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Occurrence in a written axiom, for standardisation apart. The label
is the structural node ID of an anonymous individual. In particular a
literal or IRI spelled like a node ID does not introduce that individual.
-/
import L4Factoidal.OWL.DirectLocality

namespace L4Factoidal.OWL.Struct.DL
open DS

/-- An annotation may itself carry annotations of arbitrary depth. -/
def annotationUses (b : String) : Annotation → Prop
  | .mk nested _ value =>
      value = .anon b ∨ ∃ a, ∃ _ : a ∈ nested, annotationUses b a

def annotationsUse (anns : List Annotation) (b : String) : Prop :=
  ∃ a ∈ anns, annotationUses b a

/-- The two individual positions in class expressions are enumerations
and object value restrictions. A filler can contain either position. -/
def exprUses (b : String) : ClassExpr → Prop
  | .intersection cs | .union cs => ∃ c, ∃ _ : c ∈ cs, exprUses b c
  | .complement c | .someValuesFrom _ c | .allValuesFrom _ c => exprUses b c
  | .oneOf is => Individual.anon b ∈ is
  | .hasValue _ i => i = .anon b
  | .minCard _ _ oc | .maxCard _ _ oc | .exactCard _ _ oc =>
    ∃ c, ∃ _ : c ∈ oc, exprUses b c
  | .cls _ | .hasSelf _ | .dataSomeValuesFrom .. | .dataAllValuesFrom ..
  | .dataHasValue .. | .dataMinCard .. | .dataMaxCard .. | .dataExactCard .. => False

/-- All occurrences in the axiom, including annotations. In an annotation
assertion the subject may be an IRI and the value anonymous or vice versa. -/
def uses (a : Axiom) (b : String) : Prop :=
  match a with
  | .subClassOf anns c d => annotationsUse anns b ∨ exprUses b c ∨ exprUses b d
  | .equivalentClasses anns cs | .disjointClasses anns cs | .disjointUnion anns _ cs =>
    annotationsUse anns b ∨ ∃ c ∈ cs, exprUses b c
  | .objectPropertyDomain anns _ c | .objectPropertyRange anns _ c
  | .dataPropertyDomain anns _ c | .hasKey anns c _ _ => annotationsUse anns b ∨ exprUses b c
  | .sameIndividual anns is | .differentIndividuals anns is =>
    annotationsUse anns b ∨ Individual.anon b ∈ is
  | .classAssertion anns c i => annotationsUse anns b ∨ exprUses b c ∨ i = .anon b
  | .objectPropertyAssertion anns _ i j | .negativeObjectPropertyAssertion anns _ i j =>
    annotationsUse anns b ∨ i = .anon b ∨ j = .anon b
  | .dataPropertyAssertion anns _ i _ | .negativeDataPropertyAssertion anns _ i _ =>
    annotationsUse anns b ∨ i = .anon b
  | .annotationAssertion anns _ subject value =>
    annotationsUse anns b ∨ subject = .anon b ∨ value = .anon b
  | .declaration anns _ _ | .subObjectPropertyOf anns _ _ | .equivalentObjectProperties anns _
  | .disjointObjectProperties anns _ | .inverseObjectProperties anns _ _
  | .objectPropertyCharacteristic anns _ _ | .subDataPropertyOf anns _ _
  | .equivalentDataProperties anns _ | .disjointDataProperties anns _
  | .dataPropertyRange anns _ _ | .functionalDataProperty anns _
  | .datatypeDefinition anns _ _ | .subAnnotationPropertyOf anns _ _
  | .annotationPropertyDomain anns _ _ | .annotationPropertyRange anns _ _ =>
    annotationsUse anns b

variable {V : Type} {D : DatatypeMap V} {v : Vocabulary D} {S : String → Prop}

private theorem prop_local {p : ObjPropExpr} (h : Scope.prop v p) :
    Scope.prop (Scope.localVocab v S) p := by
  cases p <;> exact h

private theorem range_local {r : DataRange} (h : Scope.range v r) :
    Scope.range (Scope.localVocab v S) r := by
  induction r using Scope.range.induct with
  | case2 rs ih | case3 rs ih =>
    rw [Scope.range] at h ⊢
    exact fun r hr => ih r hr (h r hr)
  | case4 r ih => rw [Scope.range] at h ⊢; exact ih h
  | _ => rw [Scope.range] at h ⊢; exact h

private theorem expr_local {c : ClassExpr} (h : Scope.expr v c)
    (incl : ∀ b, exprUses b c → S b) : Scope.expr (Scope.localVocab v S) c := by
  induction c using Scope.expr.induct with
  | case2 cs ih | case3 cs ih =>
    rw [Scope.expr] at h ⊢
    exact fun d hd => ih d hd (h d hd) (fun b hb => incl b (by rw [exprUses]; exact ⟨d, hd, hb⟩))
  | case4 c ih =>
    rw [Scope.expr] at h ⊢
    exact ih h (fun b hb => incl b (by rw [exprUses]; exact hb))
  | case5 is =>
    rw [Scope.expr] at h ⊢
    exact fun i hi => ⟨h i hi, fun b e => incl b (by rw [exprUses]; exact e ▸ hi)⟩
  | case6 p c ih | case7 p c ih =>
    rw [Scope.expr] at h ⊢
    exact ⟨prop_local h.1, ih h.2 (fun b hb => incl b (by rw [exprUses]; exact hb))⟩
  | case8 p i =>
    rw [Scope.expr] at h ⊢
    exact ⟨prop_local h.1, h.2, fun b e => incl b (by rw [exprUses]; exact e)⟩
  | case9 => rw [Scope.expr] at h ⊢; exact prop_local h
  | case10 n p oc ih | case11 n p oc ih | case12 n p oc ih =>
    rw [Scope.expr] at h ⊢
    exact ⟨prop_local h.1, fun d hd => ih d hd (h.2 d hd)
      (fun b hb => incl b (by rw [exprUses]; exact ⟨d, hd, hb⟩))⟩
  | case13 | case14 =>
    rw [Scope.expr] at h ⊢
    exact ⟨h.1, h.2.1, range_local h.2.2⟩
  | case16 | case17 | case18 =>
    rw [Scope.expr] at h ⊢
    exact ⟨h.1, fun r hr => range_local (h.2 r hr)⟩
  | _ => rw [Scope.expr] at h ⊢; exact h

/-- A restriction retaining all occurring labels preserves the logical
vocabulary premises. In particular, declarations and annotations need no
logical denotations, even though their anonymous labels occur in Ax. -/
theorem scope_of_uses {a : Axiom} (h : Scope.axiom v a)
    (incl : ∀ b, uses a b → S b) : Scope.axiom (Scope.localVocab v S) a := by
  cases a with
  | subClassOf =>
    exact ⟨expr_local h.1 (fun b e => incl b (.inr (.inl e))),
      expr_local h.2 (fun b e => incl b (.inr (.inr e)))⟩
  | equivalentClasses | disjointClasses =>
    exact fun c hc => expr_local (h c hc) (fun b e => incl b (.inr ⟨c, hc, e⟩))
  | disjointUnion =>
    exact ⟨h.1, fun c hc => expr_local (h.2 c hc) (fun b e => incl b (.inr ⟨c, hc, e⟩))⟩
  | subObjectPropertyOf _ sub _ =>
    cases sub with
    | single => exact ⟨prop_local h.1, prop_local h.2⟩
    | chain => exact ⟨fun p hp => prop_local (h.1 p hp), prop_local h.2⟩
  | inverseObjectProperties => exact ⟨prop_local h.1, prop_local h.2⟩
  | equivalentObjectProperties | disjointObjectProperties =>
    exact fun p hp => prop_local (h p hp)
  | objectPropertyDomain | objectPropertyRange =>
    exact ⟨prop_local h.1, expr_local h.2 (fun b e => incl b (.inr e))⟩
  | objectPropertyCharacteristic => exact prop_local h
  | dataPropertyDomain => exact ⟨h.1, expr_local h.2 (fun b e => incl b (.inr e))⟩
  | dataPropertyRange | datatypeDefinition => exact ⟨h.1, range_local h.2⟩
  | hasKey =>
    exact ⟨expr_local h.1 (fun b e => incl b (.inr e)), fun p hp => prop_local (h.2.1 p hp), h.2.2⟩
  | sameIndividual | differentIndividuals =>
    exact fun i hi => ⟨h i hi, fun b e => incl b (.inr (e ▸ hi))⟩
  | classAssertion =>
    exact ⟨expr_local h.1 (fun b e => incl b (.inr (.inl e))),
      h.2, fun b e => incl b (.inr (.inr e))⟩
  | objectPropertyAssertion | negativeObjectPropertyAssertion =>
    exact ⟨prop_local h.1, ⟨h.2.1, fun b e => incl b (.inr (.inl e))⟩,
      h.2.2, fun b e => incl b (.inr (.inr e))⟩
  | dataPropertyAssertion | negativeDataPropertyAssertion =>
    exact ⟨h.1, ⟨h.2.1, fun b e => incl b (.inr e)⟩, h.2.2⟩
  | _ => exact h

/-- Locality for the concrete occurrence relation of §§3.4 and 5.6.2. -/
theorem scope_uses {a : Axiom} (h : Scope.axiom v a) :
    Scope.axiom (Scope.localVocab v (uses a)) a :=
  scope_of_uses h (fun _ e => e)

namespace OccurrenceTests
open L4Factoidal.RDF

/-- An IRI in the subject slot, an anonymous value and a further node ID
two levels deep in annotations. The two labels may coincide. -/
theorem annotation_assertion (p i : WfIri) (x y b : String) :
    uses (.annotationAssertion [.mk [.mk [] p (.anon x)] p (.iri i)] p (.named i) (.anon y)) b
      ↔ x = b ∨ y = b := by
  simp [uses, annotationsUse, annotationUses]

theorem annotation_subject (p : WfIri) (l : WfLiteral) (x b : String) :
    uses (.annotationAssertion [] p (.anon x) (.lit l)) b ↔ x = b := by
  simp [uses, annotationsUse]

theorem declaration (p i : WfIri) (x b : String) :
    uses (.declaration [.mk [] p (.anon x)] .cls i) b ↔ x = b := by
  simp [uses, annotationsUse, annotationUses]

theorem nested_fillers (p : ObjPropExpr) (i : WfIri) (x y z b : String) :
    uses (.classAssertion [] (.minCard 2 p (some (.intersection
      [.hasValue p (.anon x), .oneOf [.named i, .anon y]]))) (.anon z)) b
      ↔ (x = b ∨ y = b) ∨ z = b := by
  simp [uses, annotationsUse, exprUses, eq_comm]

theorem negative (p : ObjPropExpr) (x y b : String) :
    uses (.negativeObjectPropertyAssertion [] p (.anon x) (.anon y)) b ↔ x = b ∨ y = b := by
  simp [uses, annotationsUse]

end OccurrenceTests

#print axioms scope_of_uses
#print axioms scope_uses
#print axioms OccurrenceTests.annotation_assertion
#print axioms OccurrenceTests.nested_fillers

end L4Factoidal.OWL.Struct.DL
