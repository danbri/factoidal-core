/-
OWL 2 Structural Specification (2012), §§5.8.1–2, 6.1, 8–10.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Entity_Declarations_and_Typing

Finite enumerations on written axioms. The specification uses
structural identities and sets of operands. Membership in the output
lists is invariant under repetition and reordering in set-valued
associations. The two orientations of a property share its IRI.
-/
import L4Factoidal.OWL.EntityTyping

namespace L4Factoidal.OWL.TypingCheck
open Struct Struct.Structural Struct.DL L4Factoidal.RDF

/-! ## Object properties -/

private def classProperties : ClassExpr → List ObjPropExpr
  | .intersection cs | .union cs => cs.flatMap fun c => classProperties c
  | .complement c => classProperties c
  | .someValuesFrom p c | .allValuesFrom p c => p :: classProperties c
  | .hasSelf p | .hasValue p _ => [p]
  | .minCard _ p c | .maxCard _ p c | .exactCard _ p c =>
    match c with
    | none => [p]
    | some d => p :: classProperties d
  | .cls _ | .oneOf _ | .dataSomeValuesFrom .. | .dataAllValuesFrom ..
  | .dataHasValue .. | .dataMinCard .. | .dataMaxCard .. | .dataExactCard .. => []

/-- A child of a structural identity has a representative among the
written children. This step accounts for set-valued associations. -/
private theorem classUses_node (p : ObjPropExpr) (c : ClassExpr) :
    ClassUses p (classId c) ↔ headUses p (classView c).label ∨
      ∃ d, (classView c).children d ∧ ClassUses p (classId d) := by
  constructor
  · intro h
    cases h with
    | here head => exact .inl head
    | child mem use =>
      obtain ⟨d,child,rfl⟩ := mem
      exact .inr ⟨d,child,use⟩
  · rintro (head | ⟨d,child,use⟩)
    · exact .here head
    · exact .child ⟨d,child,rfl⟩ use

private theorem classProperties_iff (p : ObjPropExpr) (c : ClassExpr) :
    p ∈ classProperties c ↔ ClassUses p (classId c) := by
  induction c using classProperties.induct with
  | case1 cs ih | case2 cs ih =>
    rw [classUses_node]
    simp only [classProperties,List.mem_flatMap,classView,headUses,members,false_or]
    exact exists_congr fun d => and_congr_right (ih d)
  | _ =>
    rw [classUses_node]
    simp [classProperties, classView, headUses, *]

/-- Keep chain entries, key properties and their orientations until
after checking membership against the structural Uses predicate. -/
private def expressions : Axiom → List ObjPropExpr
  | .declaration _ k i => if k = .objectProperty then [.prop i] else []
  | .subClassOf _ c d => classProperties c ++ classProperties d
  | .equivalentClasses _ cs | .disjointClasses _ cs | .disjointUnion _ _ cs =>
    cs.flatMap classProperties
  | .subObjectPropertyOf _ sub sup => subOperands sub ++ [sup]
  | .equivalentObjectProperties _ ps | .disjointObjectProperties _ ps => ps
  | .inverseObjectProperties _ p q => [p,q]
  | .objectPropertyDomain _ p c | .objectPropertyRange _ p c => p :: classProperties c
  | .objectPropertyCharacteristic _ _ p | .objectPropertyAssertion _ p _ _
  | .negativeObjectPropertyAssertion _ p _ _ => [p]
  | .dataPropertyDomain _ _ c | .classAssertion _ c _ => classProperties c
  | .hasKey _ c ps _ => classProperties c ++ ps
  | .subDataPropertyOf .. | .equivalentDataProperties .. | .disjointDataProperties ..
  | .dataPropertyRange .. | .functionalDataProperty .. | .datatypeDefinition ..
  | .sameIndividual .. | .differentIndividuals .. | .dataPropertyAssertion ..
  | .negativeDataPropertyAssertion .. | .annotationAssertion ..
  | .subAnnotationPropertyOf .. | .annotationPropertyDomain .. | .annotationPropertyRange .. => []

private theorem exists_images {A B : Type} (f : A → B) (xs : List A) (P : B → Prop) :
    (∃ y, images f xs y ∧ P y) ↔ ∃ x ∈ xs, P (f x) := by
  constructor
  · rintro ⟨_,⟨x,mem,rfl⟩,h⟩
    exact ⟨x,mem,h⟩
  · rintro ⟨x,mem,h⟩
    exact ⟨_,⟨x,mem,rfl⟩,h⟩

private theorem expressions_iff (a : Axiom) (p : ObjPropExpr) :
    p ∈ expressions a ↔ Uses p (axiomId a) := by
  cases a <;> simp [expressions,axiomId,Uses,exists_images,members,
    List.mem_ite_nil_right,classProperties_iff]

private def propertyName : ObjPropExpr → WfIri
  | .prop i | .inverse i => i

/-- Object property IRIs in typed positions of the axiom, including
those in class expressions and inverses. -/
def objects (a : Axiom) : List WfIri := (expressions a).map propertyName

theorem objects_iff (a : Axiom) (i : WfIri) :
    i ∈ objects a ↔ Entity.inAxiom (axiomId a) .objectProperty i := by
  rw [objects,List.mem_map,Entity.inAxiom,← expressions_iff,← expressions_iff]
  constructor
  · rintro ⟨(_|_),mem,rfl⟩
    · exact .inl mem
    · exact .inr mem
  · rintro (mem | mem)
    · exact ⟨_,mem,rfl⟩
    · exact ⟨_,mem,rfl⟩

/-! ## Annotation properties -/

private def nested : Annotation → List WfIri
  | .mk children p _ => p :: children.flatMap fun a => nested a

private def mentions (i : WfIri) : AnnotationId → Prop :=
  Datatype.Contains (Arity.node annotationView) (fun p => i = p.1)

private theorem nested_iff (i : WfIri) (a : Annotation) :
    i ∈ nested a ↔ mentions i (annotationId a) := by
  induction a using nested.induct with
  | case1 children p v ih =>
    rw [nested,List.mem_cons,List.mem_flatMap]
    constructor
    · rintro (eq | ⟨a,mem,h⟩)
      · exact .here eq
      · exact .child ⟨a,mem,rfl⟩ ((ih a mem).mp h)
    · intro h
      cases h with
      | here eq => exact .inl eq
      | child mem use =>
        obtain ⟨a,child,rfl⟩ := mem
        exact .inr ⟨a,child,(ih a child).mpr use⟩

/-- Every axiom can have annotations. The subject and IRI value of
an AnnotationAssertion and the bare IRIs in annotation domains and
ranges are not annotation property positions. -/
def annotations : Axiom → List WfIri
  | .declaration a k i => (if k = .annotationProperty then [i] else []) ++ a.flatMap nested
  | .annotationAssertion a p _ _ | .annotationPropertyDomain a p _
  | .annotationPropertyRange a p _ => p :: a.flatMap nested
  | .subAnnotationPropertyOf a p q => p :: q :: a.flatMap nested
  | .subClassOf a .. | .equivalentClasses a .. | .disjointClasses a .. | .disjointUnion a ..
  | .subObjectPropertyOf a .. | .equivalentObjectProperties a .. | .disjointObjectProperties a ..
  | .inverseObjectProperties a .. | .objectPropertyDomain a .. | .objectPropertyRange a ..
  | .objectPropertyCharacteristic a .. | .subDataPropertyOf a .. | .equivalentDataProperties a ..
  | .disjointDataProperties a .. | .dataPropertyDomain a .. | .dataPropertyRange a ..
  | .functionalDataProperty a .. | .datatypeDefinition a .. | .hasKey a .. | .sameIndividual a ..
  | .differentIndividuals a .. | .classAssertion a .. | .objectPropertyAssertion a ..
  | .negativeObjectPropertyAssertion a .. | .dataPropertyAssertion a ..
  | .negativeDataPropertyAssertion a .. => a.flatMap nested

theorem annotations_iff (a : Axiom) (i : WfIri) :
    i ∈ annotations a ↔ Entity.inAxiom (axiomId a) .annotationProperty i := by
  cases a <;> simp [annotations,axiomId,Entity.inAxiom,Entity.annotationUse,Entity.annotationBody,
    Datatype.annotations,List.mem_ite_nil_right,exists_images,nested_iff,mentions,or_assoc]

#print axioms objects_iff
#print axioms annotations_iff
end L4Factoidal.OWL.TypingCheck
