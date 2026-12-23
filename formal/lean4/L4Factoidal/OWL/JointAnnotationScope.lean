/-
OWL 2 Structural Specification §§5.7 and 10 (2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/

A finite client for the annotation part of DL.Family.MapConditions.
Annotation literals must belong to the lexical space even when the
Direct Semantics gives their annotations no truth conditions.
The requirements are sufficient. A refusal leaves validity open.
-/
import L4Factoidal.OWL.JointScope
import L4Factoidal.OWL.FamilySyntaxCheck
import L4Factoidal.OWL.MappingDecoration

namespace L4Factoidal.OWL.JointAnnotationScope
open Struct Struct.Structural Struct.DL RdfBased.JointDatatypes
open JointScope (Needs Met met_append met_flatMap)

variable (o : Options)

def value : AnnValue → Needs
  | .lit l => JointScope.literalNeeds l
  | .iri _ | .anon _ => []

theorem value_sound (v : AnnValue) (h : Met o (value v)) :
    ValueAllowed (direct o) (valueId v) := by
  cases v with
  | iri | anon => trivial
  | lit l =>
    obtain ⟨w,denotes⟩ := JointScope.literal_sound o (l := l) h
    have dir := DS.DatatypeMap.value_direction (D := direct o) (l := l)
      (by rw [denotes]; simp)
    rw [DS.DatatypeMap.value,if_pos dir] at denotes
    exact ⟨by simp [literalId,dir],w,denotes⟩

/-- Ontology annotation names have their own structural check.
AxiomAnnotations also requires the property at every node to be permitted. -/
def tree (names : Bool) : Annotation → Needs
  | .mk nested p v =>
    (if names && !VocabularyCheck.permitted .annotationProperty p then [.unsupported] else []) ++
      value v ++ nested.flatMap (fun a => tree names a)

theorem tree_sound (names : Bool) (a : Annotation) (h : Met o (tree names a)) :
    Arity.AllNodes (Arity.node annotationView)
      (fun head _ => (names = true → Permitted .annotationProperty head.1) ∧
        ValueAllowed (direct o) head.2) (annotationId a) := by
  induction a using tree.induct with
  | case1 nested p v ih =>
    rw [tree,met_append,met_append,met_flatMap] at h
    rw [Arity.allNodes_iff]
    refine ⟨⟨?_,value_sound o v h.1.2⟩,?_⟩
    · intro active
      apply (VocabularyCheck.permitted_iff .annotationProperty p).mp
      cases valid : VocabularyCheck.permitted .annotationProperty p with
      | true => rfl
      | false => exact False.elim (h.1.1 .unsupported (by simp [active,valid]))
    · rintro _ ⟨x,hx,rfl⟩
      exact ih x hx (h.2 x hx)

theorem ontology_annotation (a : Annotation) (h : Met o (tree false a)) :
    AnnotationValues (direct o) (annotationId a) := by
  obtain ⟨S,root,closed⟩ := tree_sound o false a h
  exact ⟨S,root,fun x hx => ⟨(closed x hx).1.2,(closed x hx).2⟩⟩

theorem axiom_annotation (a : Annotation) (h : Met o (tree true a)) :
    AnnotationAllowed (direct o) (annotationId a) := by
  obtain ⟨S,root,closed⟩ := tree_sound o true a h
  exact ⟨S,root,fun x hx => ⟨⟨(closed x hx).1.1 rfl,(closed x hx).1.2⟩,(closed x hx).2⟩⟩

def assertion : Axiom → Needs
  | .annotationAssertion _ _ _ v => value v
  | _ => []

def axiomNeeds (a : Axiom) : Needs :=
  (Mapping.annotations a).flatMap (tree true) ++ assertion a

theorem axiom_sound (a : Axiom) (h : Met o (axiomNeeds a)) :
    AxiomAnnotations (direct o) (axiomId a) := by
  rw [axiomNeeds,met_append,met_flatMap] at h
  constructor
  · rw [show Datatype.annotations (axiomId a) = images annotationId (Mapping.annotations a) by
          cases a <;> rfl]
    rintro _ ⟨x,hx,rfl⟩
    exact axiom_annotation o x (h.1 x hx)
  · cases a with
    | annotationAssertion _ _ _ v => exact value_sound o v h.2
    | _ => trivial

def requirements (d : Ontology) : Needs :=
  (d.annotations.flatMap (tree false) ++ d.axioms.flatMap axiomNeeds).eraseDups

theorem requirements_congr {d e : Ontology}
    (anns : ∀ a, d.written.annotations a ↔ e.written.annotations a)
    (axs : ∀ a, d.written.axioms a ↔ e.written.axioms a)
    (r : JointScope.Requirement) : r ∈ requirements d ↔ r ∈ requirements e := by
  simp only [Ontology.written] at anns axs
  simp only [requirements,List.mem_eraseDups,List.mem_append,List.mem_flatMap,anns,axs]

theorem sound {d : Ontology} (h : Met o (requirements d)) :
    (∀ a, d.written.annotations a → AnnotationValues (direct o) (annotationId a)) ∧
    (∀ a, d.written.axioms a → AxiomAnnotations (direct o) (axiomId a)) := by
  constructor
  · intro a mem
    exact ontology_annotation o a fun r hr => h r (List.mem_eraseDups.mpr
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,mem,hr⟩)))
  · intro a mem
    exact axiom_sound o a fun r hr => h r (List.mem_eraseDups.mpr
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,mem,hr⟩)))

#print axioms value_sound
#print axioms tree_sound
#print axioms ontology_annotation
#print axioms axiom_annotation
#print axioms axiom_sound
#print axioms requirements_congr
#print axioms sound
end L4Factoidal.OWL.JointAnnotationScope
