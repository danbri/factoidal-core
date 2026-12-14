/-
Executable annotation checks for one written ontology. The independent
profile conditions live in ProfileAnnotations. Their source-level
predicates apply separately to each source of an import closure.
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/
-/
import L4Factoidal.OWL.ProfileAnnotations
import L4Factoidal.OWL.Profiles

namespace L4Factoidal.OWL.Profiles
open Struct Struct.Structural AnnotationRules

namespace AnnotationCheck

/-- The first association of every axiom is its annotation set. -/
private def attached : Axiom → List Annotation
  | .declaration a .. | .subClassOf a .. | .equivalentClasses a ..
  | .disjointClasses a .. | .disjointUnion a .. | .subObjectPropertyOf a ..
  | .equivalentObjectProperties a .. | .disjointObjectProperties a ..
  | .inverseObjectProperties a .. | .objectPropertyDomain a ..
  | .objectPropertyRange a .. | .objectPropertyCharacteristic a ..
  | .subDataPropertyOf a .. | .equivalentDataProperties a ..
  | .disjointDataProperties a .. | .dataPropertyDomain a .. | .dataPropertyRange a ..
  | .functionalDataProperty a .. | .datatypeDefinition a .. | .hasKey a ..
  | .sameIndividual a .. | .differentIndividuals a .. | .classAssertion a ..
  | .objectPropertyAssertion a .. | .negativeObjectPropertyAssertion a ..
  | .dataPropertyAssertion a .. | .negativeDataPropertyAssertion a ..
  | .annotationAssertion a .. | .subAnnotationPropertyOf a ..
  | .annotationPropertyDomain a .. | .annotationPropertyRange a .. => a

private theorem attached_eq (a : Axiom) :
    DL.Datatype.annotations (axiomId a) = images annotationId (attached a) := by
  cases a <;> rfl

private def walk (value : AnnValue → Bool) : Annotation → Bool
  | .mk anns _ v => value v && anns.attach.all (fun a => walk value a.val)
termination_by a => sizeOf a
decreasing_by
  have := List.sizeOf_lt_of_mem a.property
  simp_wf
  omega

private def body (subject : Individual → Bool) (value : AnnValue → Bool) : Axiom → Bool
  | .annotationAssertion _ _ s v => subject s && value v
  | _ => true

private def check (subject : Individual → Bool) (value : AnnValue → Bool) (o : Ontology) : Bool :=
  o.annotations.all (walk value) &&
    o.axioms.all fun a => (attached a).all (walk value) && body subject value a

section Agreement

variable {subject : Individual → Bool} {value : AnnValue → Bool}
    {S : Individual → Prop} {V : ValueId → Prop}
    (hs : ∀ s, subject s = true ↔ S s) (hv : ∀ v, value v = true ↔ V (valueId v))

include hv

private theorem walk_iff (a : Annotation) : walk value a = true ↔ tree V (annotationId a) := by
  cases a with
  | mk anns p v =>
    rw [walk, Bool.and_eq_true, List.all_eq_true, tree_iff, hv]
    apply and_congr_right
    intro _
    constructor
    · intro all x hx
      exact (walk_iff x).mp (all ⟨x,hx⟩ (List.mem_attach ..))
    · intro all x _
      exact (walk_iff x.val).mpr (all x.val x.property)
termination_by sizeOf a
decreasing_by
  all_goals
    first | have := List.sizeOf_lt_of_mem hx | have := List.sizeOf_lt_of_mem x.property
    simp_wf
    omega

include hs

private theorem axiom_iff (a : Axiom) :
    ((attached a).all (walk value) && body subject value a) = true ↔
      onAxiom S V (axiomId a) := by
  unfold onAxiom
  rw [Bool.and_eq_true, List.all_eq_true, attached_eq]
  apply and_congr
  · constructor
    · rintro ok _ ⟨x, hx, rfl⟩
      exact (walk_iff hv x).mp (ok x hx)
    · intro ok x hx
      exact (walk_iff hv x).mpr (ok _ ⟨x, hx, rfl⟩)
  · cases a <;> simp [axiomId, body, hs, hv]

private theorem check_iff (o : Ontology) :
    check subject value o = true ↔ onSource S V o.written := by
  rw [source_iff]
  rw [check, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  apply and_congr
  · exact forall_congr' fun a => forall_congr' fun _ => walk_iff hv a
  · exact forall_congr' fun a => forall_congr' fun _ => axiom_iff hs hv a

end Agreement

private def typed (dts : List String) : AnnValue → Bool
  | .lit l => litOk dts l
  | .iri _ | .anon _ => true

private def noAnon : AnnValue → Bool
  | .anon _ => false
  | .iri _ | .lit _ => true

def datatypes (dts : List String) := check (fun _ => true) (typed dts)
def names := check isNamed noAnon

theorem datatypes_iff (dts : List String) (o : Ontology) :
    datatypes dts o = true ↔ Profiles.Annotations (· ∈ dts) o.written := by
  apply check_iff (S := fun _ => True) (V := allowedValue (· ∈ dts)) (fun _ => by simp)
  intro v
  cases v with
  | lit l => exact (litOk_iff dts l).trans (literal_iff _ l).symm
  | iri | anon => simp [typed, allowedValue, valueId]

theorem names_iff (o : Ontology) : names o = true ↔ NamedAnnotations o.written := by
  apply check_iff (V := noAnonymous) isNamed_iff
  intro v
  cases v <;> simp [noAnon, noAnonymous, valueId]

end AnnotationCheck

def elAnnotations (o : Ontology) : Bool :=
  AnnotationCheck.datatypes elDatatypes o && AnnotationCheck.names o

def qlAnnotations (o : Ontology) : Bool :=
  AnnotationCheck.datatypes qlDatatypes o && AnnotationCheck.names o

def rlAnnotations (o : Ontology) : Bool := AnnotationCheck.datatypes rlDatatypes o

theorem elAnnotations_iff (o : Ontology) : elAnnotations o = true ↔ EL.Annotations o.written := by
  rw [elAnnotations, Bool.and_eq_true, AnnotationCheck.datatypes_iff, AnnotationCheck.names_iff]
  rfl

theorem qlAnnotations_iff (o : Ontology) : qlAnnotations o = true ↔ QL.Annotations o.written :=
  elAnnotations_iff o

theorem rlAnnotations_iff (o : Ontology) : rlAnnotations o = true ↔ RL.Annotations o.written :=
  AnnotationCheck.datatypes_iff rlDatatypes o

#print axioms elAnnotations_iff
#print axioms qlAnnotations_iff
#print axioms rlAnnotations_iff

end L4Factoidal.OWL.Profiles
