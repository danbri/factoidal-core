/-
An executable decision for OWL 2 Structural Specification §2.1.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Structural_Specification

Recursion follows the written operands. At a set association, coverage
in both directions decides equality of the images in the quotient.
There is no ordering on the identities and no canonical string key.
-/
import L4Factoidal.OWL.StructuralEquivalence

namespace L4Factoidal.OWL.Struct.Structural
open L4Factoidal.RDF

variable {α β : Type}

/-- Decide equality of two finite images from comparisons on their operands. -/
def compareImages (f : α → β) (xs ys : List α)
    (eq : ∀ x ∈ xs, ∀ y : α, Decidable (f x = f y)) :
    Decidable (images f xs = images f ys) := by
  let test := fun (x : {a // a ∈ xs}) y => @decide _ (eq x.val x.property y)
  let b := xs.attach.all (fun x => ys.any (test x)) &&
    ys.all (fun y => xs.attach.any fun x => test x y)
  apply decidable_of_iff (b = true)
  rw [images, images, image_eq_iff]
  simp [b, test, List.all_eq_true, List.any_eq_true, Subtype.exists, members]

private def compareList [DecidableEq β] (f : α → β) (xs ys : List α) :
    Decidable (images f xs = images f ys) :=
  compareImages f xs ys (fun _ _ _ => inferInstance)

private theorem single (f : α → β) (a b : α) :
    image f (fun z => z = a) = image f (fun z => z = b) ↔ f a = f b := by
  simp [image_eq_iff]

private theorem optional (f : α → β) (a b : Option α) :
    image f (fun z => a = some z) = image f (fun z => b = some z) ↔
    a.map f = b.map f := by
  cases a <;> cases b <;> simp [image_eq_iff]

private def compareOption (f : α → β) (a b : Option α)
    (eq : ∀ x, a = some x → ∀ y, Decidable (f x = f y)) :
    Decidable (a.map f = b.map f) := by
  cases a <;> cases b <;> simp only [Option.map, Option.some.injEq]
  all_goals first | infer_instance | exact eq _ rfl _

private def rangeStep (x y : DataRange)
    (down : ∀ d : DataRange, sizeOf d < sizeOf x → ∀ e : DataRange, Decidable (rangeId d = rangeId e)) :
    Decidable (rangeId x = rangeId y) := by
  rw [rangeId_eq_iff]
  cases x <;> cases y <;> simp only [rangeView, RangeHead.datatype.injEq,
    RangeHead.oneOf.injEq, RangeHead.restriction.injEq, single, true_and, and_true,
    false_and, reduceCtorEq, eq_self]
  all_goals first
    | infer_instance
    | exact compareList literalId _ _
    | exact compareImages rangeId _ _ (fun d hd z => down d (by have := List.sizeOf_lt_of_mem hd; simp <;> omega) z)
    | exact down _ (by simp <;> omega) _
    | exact @instDecidableAnd _ _ inferInstance (compareList facetId _ _)

def rangeDecision (x y : DataRange) : Decidable (rangeId x = rangeId y) :=
  rangeStep x y (fun d _ z => rangeDecision d z)
termination_by sizeOf x

local instance : DecidableEq Individual := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

local instance : DecidableEq ObjPropExpr := by
  intro x y
  cases x <;> cases y <;> simp <;> infer_instance

private def compareMembers (xs ys : List Individual) :
    Decidable (members xs = members ys) := by
  have h (zs : List Individual) : images id zs = members zs := by
    funext y
    simp [images, image, members]
  rw [← h xs, ← h ys]
  exact compareList id xs ys

set_option maxHeartbeats 1900000 in
private def classStep (x y : ClassExpr)
    (down : ∀ d : ClassExpr, sizeOf d < sizeOf x → ∀ e : ClassExpr, Decidable (classId d = classId e)) :
    Decidable (classId x = classId y) := by
  rw [classId_eq_iff]
  cases x <;> cases y <;> simp only [classView, ClassHead.cls.injEq, ClassHead.oneOf.injEq,
    ClassHead.someValuesFrom.injEq, ClassHead.allValuesFrom.injEq, ClassHead.hasValue.injEq,
    ClassHead.hasSelf.injEq, ClassHead.minCard.injEq, ClassHead.maxCard.injEq, ClassHead.exactCard.injEq,
    ClassHead.dataSomeValuesFrom.injEq, ClassHead.dataAllValuesFrom.injEq, ClassHead.dataHasValue.injEq,
    ClassHead.dataMinCard.injEq, ClassHead.dataMaxCard.injEq, ClassHead.dataExactCard.injEq,
    single, optional, true_and, and_true, false_and, reduceCtorEq, eq_self]
  all_goals first
    | infer_instance
    | exact compareMembers _ _
    | exact compareImages classId _ _ (fun d hd z =>
        down d (by have := List.sizeOf_lt_of_mem hd; simp <;> omega) z)
    | exact down _ (by simp <;> omega) _
    | exact @instDecidableAnd _ _ inferInstance (down _ (by simp <;> omega) _)
    | exact @instDecidableAnd _ _ inferInstance (compareOption classId _ _
        (fun d hd => down d (by subst_vars; simp <;> omega)))
    | exact @instDecidableAnd _ _ inferInstance (rangeDecision _ _)
    | exact @instDecidableAnd _ _ inferInstance
        (@instDecidableAnd _ _ inferInstance (compareOption rangeId _ _ (fun d _ => rangeDecision d)))

def classDecision (x y : ClassExpr) : Decidable (classId x = classId y) :=
  classStep x y (fun d _ z => classDecision d z)
termination_by sizeOf x

def sameRange (x y : DataRange) : Bool := @decide _ (rangeDecision x y)

def sameClass (x y : ClassExpr) : Bool := @decide _ (classDecision x y)

theorem sameRange_iff (x y : DataRange) : sameRange x y = true ↔ rangeId x = rangeId y :=
  @decide_eq_true_iff _ (rangeDecision x y)

theorem sameClass_iff (x y : ClassExpr) : sameClass x y = true ↔ classId x = classId y :=
  @decide_eq_true_iff _ (classDecision x y)

#print axioms sameRange_iff
#print axioms sameClass_iff

end L4Factoidal.OWL.Struct.Structural
