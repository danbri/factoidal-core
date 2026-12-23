/-
Executable datatype occurrences for OWL 2 Structural Specification
§§5.8 and 11.2. Enumerate on written trees, then prove membership
against the occurrence relation on structural identities. Literal
positions use the datatype after §5.7 abbreviation expansion.
-/
import L4Factoidal.OWL.GlobalDatatypes

namespace L4Factoidal.OWL.TypingCheck
open Struct Struct.Structural Struct.DL L4Factoidal.RDF

/-- One step on a written representative of a structural identity.
The same argument covers ranges, classes and annotation trees. -/
private theorem contains_iff {α β : Type} (v : α → View α β) (P : β → Prop) (x : α) :
    Datatype.Contains (Arity.node v) P (View.identity v x) ↔
      P (v x).label ∨ ∃ y, (v x).children y ∧
        Datatype.Contains (Arity.node v) P (View.identity v y) := by
  constructor
  · intro h
    cases h with
    | here p => exact .inl p
    | child mem down =>
      obtain ⟨y,hy,rfl⟩ := mem
      exact .inr ⟨y,hy,down⟩
  · rintro (p | ⟨y,hy,down⟩)
    · exact .here p
    · exact .child ⟨y,hy,rfl⟩ down

private theorem exists_images {α β : Type} (f : α → β) (xs : List α) (P : β → Prop) :
    (∃ y, images f xs y ∧ P y) ↔ ∃ x ∈ xs, P (f x) := by
  constructor
  · rintro ⟨_,⟨x,h,rfl⟩,ok⟩
    exact ⟨x,h,ok⟩
  · rintro ⟨x,h,ok⟩
    exact ⟨_,⟨x,h,rfl⟩,ok⟩

/-- All datatype occurrences in a data range, including the types of
enumerated literals and of literals in facet restrictions. -/
def rangeTypes : DataRange → List WfIri
  | .datatype t => [t]
  | .intersection rs | .union rs => rs.flatMap fun r => rangeTypes r
  | .complement r => rangeTypes r
  | .oneOf ls => ls.map fun l => (literalId l).1.1
  | .restriction t fs => t :: fs.map fun f => (facetId f).2.1.1

private theorem range_iff (r : DataRange) (i : WfIri) :
    Datatype.inRange (rangeId r) i ↔ Datatype.rangeLabel i (rangeView r).label ∨
      ∃ s, (rangeView r).children s ∧ Datatype.inRange (rangeId s) i :=
  contains_iff rangeView (Datatype.rangeLabel i) r

theorem mem_range (r : DataRange) (i : WfIri) :
    i ∈ rangeTypes r ↔ Datatype.inRange (rangeId r) i := by
  induction r using rangeTypes.induct <;> rw [range_iff] <;>
    simp only [rangeTypes,rangeView,Datatype.rangeLabel,members,exists_images,List.not_mem_nil,
      List.mem_cons,List.mem_map,List.mem_flatMap,false_and,exists_false,or_false,false_or,
      exists_eq_left',eq_comm]
  all_goals first
    | assumption
    | rename_i ih; exact exists_congr fun r => and_congr_right (ih r)

private def classTypes : ClassExpr → List WfIri
  | .intersection cs | .union cs => cs.flatMap fun c => classTypes c
  | .complement c | .someValuesFrom _ c | .allValuesFrom _ c => classTypes c
  | .minCard _ _ o | .maxCard _ _ o | .exactCard _ _ o =>
    match o with
    | some c => classTypes c
    | none => []
  | .dataSomeValuesFrom _ r | .dataAllValuesFrom _ r => rangeTypes r
  | .dataHasValue _ l => [(literalId l).1.1]
  | .dataMinCard _ _ o | .dataMaxCard _ _ o | .dataExactCard _ _ o => o.toList.flatMap rangeTypes
  | .cls _ | .oneOf _ | .hasValue .. | .hasSelf _ => []

private theorem class_iff (c : ClassExpr) (i : WfIri) :
    Datatype.inClass (classId c) i ↔ Datatype.classLabel i (classView c).label ∨
      ∃ x, (classView c).children x ∧ Datatype.inClass (classId x) i :=
  contains_iff classView (Datatype.classLabel i) c

private theorem mem_class (c : ClassExpr) (i : WfIri) :
    i ∈ classTypes c ↔ Datatype.inClass (classId c) i := by
  induction c using classTypes.induct <;> rw [class_iff] <;>
    simp only [classTypes,classView,Datatype.classLabel,members,mem_range,List.mem_singleton,
      List.not_mem_nil,List.mem_flatMap,false_and,exists_false,or_false,false_or,exists_eq_left,
      Option.some.injEq,reduceCtorEq,exists_eq_left']
  all_goals first
    | assumption
    | rename_i ih; exact exists_congr fun x => and_congr_right (ih x)
    | rename_i o; cases o <;> simp

private def valueTypes : AnnValue → List WfIri
  | .lit l => [(literalId l).1.1]
  | .iri _ | .anon _ => []

private theorem mem_value (v : AnnValue) (i : WfIri) :
    i ∈ valueTypes v ↔ Datatype.inValue (valueId v) i := by
  cases v <;> simp [valueTypes,valueId,Datatype.inValue]

private def annotationTypes : Annotation → List WfIri
  | .mk nested _ v => valueTypes v ++ nested.flatMap fun a => annotationTypes a

private theorem mem_annotation (a : Annotation) (i : WfIri) :
    i ∈ annotationTypes a ↔ Datatype.inAnnotation (annotationId a) i := by
  induction a using annotationTypes.induct with
  | case1 nested p v ih =>
    rw [annotationTypes,List.mem_append,mem_value,List.mem_flatMap]
    refine Iff.trans ?_ (contains_iff annotationView (fun pair => Datatype.inValue pair.2 i)
      (.mk nested p v)).symm
    exact or_congr Iff.rfl (exists_congr fun x => and_congr_right (ih x))

/-- Enumerate the datatype positions of a written axiom, including
nested annotations. Only membership in this list is significant. -/
def datatypes : Axiom → List WfIri
  | .declaration a k t => (if k = .datatype then [t] else []) ++ a.flatMap annotationTypes
  | .subClassOf a c d => (classTypes c ++ classTypes d) ++ a.flatMap annotationTypes
  | .equivalentClasses a cs | .disjointClasses a cs | .disjointUnion a _ cs =>
    cs.flatMap classTypes ++ a.flatMap annotationTypes
  | .objectPropertyDomain a _ c | .objectPropertyRange a _ c
  | .dataPropertyDomain a _ c | .hasKey a c _ _ | .classAssertion a c _ =>
    classTypes c ++ a.flatMap annotationTypes
  | .dataPropertyRange a _ r => rangeTypes r ++ a.flatMap annotationTypes
  | .datatypeDefinition a t r => (t :: rangeTypes r) ++ a.flatMap annotationTypes
  | .dataPropertyAssertion a _ _ l | .negativeDataPropertyAssertion a _ _ l =>
    (literalId l).1.1 :: a.flatMap annotationTypes
  | .annotationAssertion a _ _ v => valueTypes v ++ a.flatMap annotationTypes
  | .subObjectPropertyOf a .. | .equivalentObjectProperties a ..
  | .disjointObjectProperties a .. | .inverseObjectProperties a .. | .objectPropertyCharacteristic a ..
  | .subDataPropertyOf a .. | .equivalentDataProperties a .. | .disjointDataProperties a ..
  | .functionalDataProperty a .. | .sameIndividual a .. | .differentIndividuals a ..
  | .objectPropertyAssertion a .. | .negativeObjectPropertyAssertion a ..
  | .subAnnotationPropertyOf a .. | .annotationPropertyDomain a .. | .annotationPropertyRange a .. =>
    a.flatMap annotationTypes

theorem datatypes_iff (a : Axiom) (i : WfIri) :
    i ∈ datatypes a ↔ Datatype.inAxiom (axiomId a) i := by
  cases a <;>
    simp only [datatypes,axiomId,Datatype.inAxiom,Datatype.inBody,Datatype.annotations,
      List.mem_append,List.mem_cons,List.mem_flatMap,exists_images,mem_range,mem_class,
      mem_value,mem_annotation,false_or]
  split <;> simp_all

#print axioms mem_range
#print axioms datatypes_iff
end L4Factoidal.OWL.TypingCheck
