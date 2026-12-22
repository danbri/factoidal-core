/-
Executable structural comparison of OWL 2 annotations and axioms.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Structural_Specification

The criterion is equality of the §2.1 identities in StructuralEquivalence.
No interpretation, entailment regime or OWL 2 DL restrictions enter here.
-/
import L4Factoidal.OWL.StructuralComparison

namespace L4Factoidal.OWL.Struct.Structural
open L4Factoidal.RDF

/-- Comparing the fields separately keeps casts from constructor injectivity
in proofs, so a closed decision can reduce in the kernel. -/
private def byFields {p q : Prop} (h : p = q) [Decidable q] : Decidable p :=
  decidable_of_iff' q (iff_of_eq h)

local instance : DecidableEq ValueId := by
  intro x y
  cases x <;> cases y <;> first | apply isFalse; intro h; contradiction | skip
  · exact byFields (ValueId.iri.injEq ..)
  · exact byFields (ValueId.anon.injEq ..)
  · exact byFields (ValueId.lit.injEq ..)

/-- Figure 22. An annotation may itself carry an unordered set of annotations. -/
def annotationDecision : (x y : Annotation) → Decidable (annotationId x = annotationId y)
  | .mk xs p a, .mk ys q b => by
    refine @decidable_of_iff _ _ (annotationId_eq_iff xs ys p q a b).symm ?_
    exact @instDecidableAnd _ _ inferInstance
      (compareImages annotationId xs ys (fun x hx y => annotationDecision x y))
termination_by x _ => sizeOf x
decreasing_by
  have := List.sizeOf_lt_of_mem hx
  simp
  omega

local instance : DecidableEq Individual := by
  intro x y
  cases x <;> cases y <;> first | apply isFalse; intro h; contradiction | skip
  · exact byFields (Individual.named.injEq ..)
  · exact byFields (Individual.anon.injEq ..)

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> first | apply isFalse; intro h; contradiction | skip
  · exact byFields (ObjPropExpr.prop.injEq ..)
  · exact byFields (ObjPropExpr.inverse.injEq ..)

local instance {α : Type} [DecidableEq α] (xs ys : List α) :
    Decidable (members xs = members ys) := by
  have h (zs : List α) : images id zs = members zs := by
    funext y
    simp [images, image, members]
  refine @decidable_of_iff _ (images id xs = images id ys) ?_ ?_
  · simp only [h]
  · exact compareImages id xs ys (fun _ _ _ => inferInstance)

local instance (xs ys : List Annotation) :
    Decidable (images annotationId xs = images annotationId ys) :=
  compareImages annotationId xs ys (fun x _ y => annotationDecision x y)

local instance (xs ys : List ClassExpr) :
    Decidable (images classId xs = images classId ys) :=
  compareImages classId xs ys (fun x _ y => classDecision x y)

attribute [local instance] classDecision rangeDecision

set_option maxHeartbeats 2600000 in
/-- Decide the identity of every axiom constructor, including its annotations.
Ordered associations (property chains) use list equality. Unordered associations
use mutual coverage, recursively comparing the identities of their operands. -/
def axiomDecision (x y : Axiom) : Decidable (axiomId x = axiomId y) := by
  cases x <;> cases y <;> first | apply isFalse; intro h; contradiction | skip
  · exact byFields (AxiomId.declaration.injEq ..)
  · exact byFields (AxiomId.subClassOf.injEq ..)
  · exact byFields (AxiomId.equivalentClasses.injEq ..)
  · exact byFields (AxiomId.disjointClasses.injEq ..)
  · exact byFields (AxiomId.disjointUnion.injEq ..)
  · exact byFields (AxiomId.subObjectPropertyOf.injEq ..)
  · exact byFields (AxiomId.equivalentObjectProperties.injEq ..)
  · exact byFields (AxiomId.disjointObjectProperties.injEq ..)
  · exact byFields (AxiomId.inverseObjectProperties.injEq ..)
  · exact byFields (AxiomId.objectPropertyDomain.injEq ..)
  · exact byFields (AxiomId.objectPropertyRange.injEq ..)
  · exact byFields (AxiomId.objectPropertyCharacteristic.injEq ..)
  · exact byFields (AxiomId.subDataPropertyOf.injEq ..)
  · exact byFields (AxiomId.equivalentDataProperties.injEq ..)
  · exact byFields (AxiomId.disjointDataProperties.injEq ..)
  · exact byFields (AxiomId.dataPropertyDomain.injEq ..)
  · exact byFields (AxiomId.dataPropertyRange.injEq ..)
  · exact byFields (AxiomId.functionalDataProperty.injEq ..)
  · exact byFields (AxiomId.datatypeDefinition.injEq ..)
  · exact byFields (AxiomId.hasKey.injEq ..)
  · exact byFields (AxiomId.sameIndividual.injEq ..)
  · exact byFields (AxiomId.differentIndividuals.injEq ..)
  · exact byFields (AxiomId.classAssertion.injEq ..)
  · exact byFields (AxiomId.objectPropertyAssertion.injEq ..)
  · exact byFields (AxiomId.negativeObjectPropertyAssertion.injEq ..)
  · exact byFields (AxiomId.dataPropertyAssertion.injEq ..)
  · exact byFields (AxiomId.negativeDataPropertyAssertion.injEq ..)
  · exact byFields (AxiomId.annotationAssertion.injEq ..)
  · exact byFields (AxiomId.subAnnotationPropertyOf.injEq ..)
  · exact byFields (AxiomId.annotationPropertyDomain.injEq ..)
  · exact byFields (AxiomId.annotationPropertyRange.injEq ..)

def sameAxiom (x y : Axiom) : Bool := @decide _ (axiomDecision x y)

theorem sameAxiom_iff (x y : Axiom) : sameAxiom x y = true ↔ axiomId x = axiomId y :=
  @decide_eq_true_iff _ (axiomDecision x y)

#print axioms annotationDecision
#print axioms sameAxiom_iff

end L4Factoidal.OWL.Struct.Structural
