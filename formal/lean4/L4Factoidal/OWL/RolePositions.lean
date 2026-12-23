/-
OWL 2 Structural Specification (2012), §11.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Collect the property expressions to which the simplicity condition
applies. Computing which expressions are simple in the axiom closure
is a separate task.
-/
import L4Factoidal.OWL.GlobalPositions
import L4Factoidal.OWL.GlobalRoles
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.RolePositions
open Struct Struct.Structural Struct.DL Struct.DL.Position

private def expr : ClassExpr → List ObjPropExpr
  | .intersection cs | .union cs => cs.flatMap fun c => expr c
  | .complement c | .someValuesFrom _ c | .allValuesFrom _ c => expr c
  | .hasSelf p => [p]
  | .minCard _ p o | .maxCard _ p o | .exactCard _ p o =>
    match o with
    | none => [p]
    | some c => p :: expr c
  | .cls _ | .oneOf _ | .hasValue .. | .dataSomeValuesFrom .. | .dataAllValuesFrom ..
  | .dataHasValue .. | .dataMinCard .. | .dataMaxCard .. | .dataExactCard .. => []

private theorem gather {α : Type} (xs : List α) (f : α → List ObjPropExpr)
    (P : ObjPropExpr → Prop) :
    (∀ p ∈ xs.flatMap f, P p) ↔ ∀ x ∈ xs, ∀ p ∈ f x, P p := by
  constructor
  · exact fun h x hx p hp => h p (List.mem_flatMap.mpr ⟨x, hx, hp⟩)
  · intro h p hp
    obtain ⟨x, hx, mem⟩ := List.mem_flatMap.mp hp
    exact h x hx p mem

private theorem expr_iff (c : ClassExpr) (P : ObjPropExpr → Prop) :
    (∀ p ∈ expr c, P p) ↔ InClass (simpleRoot P) (classId c) := by
  induction c using expr.induct with
  | case1 cs ih | case2 cs ih =>
    rw [inClass_iff]
    simp only [expr, gather, simpleRoot, classView, true_and, members]
    exact forall_congr' fun x => forall_congr' fun hx => ih x hx
  | _ =>
    rw [inClass_iff]
    simp [expr, classView, simpleRoot, *]

private theorem named (P : ObjPropExpr → Prop) (i : RDF.WfIri) :
    InClass (simpleRoot P) (classId (.cls i)) := by
  rw [inClass_iff]
  simp [classView, simpleRoot]

private def positions : Axiom → List ObjPropExpr
  | .subClassOf _ c d => expr c ++ expr d
  | .equivalentClasses _ cs | .disjointClasses _ cs | .disjointUnion _ _ cs => cs.flatMap expr
  | .objectPropertyDomain _ _ c | .objectPropertyRange _ _ c | .dataPropertyDomain _ _ c
  | .hasKey _ c _ _ | .classAssertion _ c _ => expr c
  | .disjointObjectProperties _ ps => ps
  | .objectPropertyCharacteristic _ ch p =>
    match ch with
    | .functional | .inverseFunctional | .irreflexive | .asymmetric => [p]
    | .reflexive | .symmetric | .transitive => []
  | .declaration .. | .subObjectPropertyOf .. | .equivalentObjectProperties ..
  | .inverseObjectProperties .. | .subDataPropertyOf .. | .equivalentDataProperties ..
  | .disjointDataProperties .. | .dataPropertyRange .. | .functionalDataProperty ..
  | .datatypeDefinition .. | .sameIndividual .. | .differentIndividuals ..
  | .objectPropertyAssertion .. | .negativeObjectPropertyAssertion .. | .dataPropertyAssertion ..
  | .negativeDataPropertyAssertion .. | .annotationAssertion .. | .subAnnotationPropertyOf ..
  | .annotationPropertyDomain .. | .annotationPropertyRange .. => []

private theorem all_images (cs : List ClassExpr) (Q : ClassId → Prop) :
    (∀ x, images classId cs x → Q x) ↔ ∀ c ∈ cs, Q (classId c) := by
  constructor
  · exact fun h c hc => h _ ⟨c, hc, rfl⟩
  · rintro h _ ⟨c, hc, rfl⟩
    exact h c hc

private theorem positions_iff (a : Axiom) (P : ObjPropExpr → Prop) :
    (∀ p ∈ positions a, P p) ↔ simpleAxiom P (axiomId a) ∧
      EveryClass (InClass (simpleRoot P)) (axiomId a) := by
  cases a with
  | objectPropertyCharacteristic _ ch _ =>
    cases ch <;> simp [positions, axiomId, simpleAxiom, EveryClass]
  | _ => simp [-List.mem_flatMap, positions, gather, expr_iff, axiomId, simpleAxiom,
      EveryClass, all_images, named, members, or_imp, forall_and]

/-- Inverses retain their orientation. Nested restrictions contribute
even below an unrestricted role, including in the class of a key. -/
def required (o : Ontology) : List ObjPropExpr := o.axioms.flatMap positions

theorem required_iff (o : Ontology) (P : ObjPropExpr → Prop) :
    (∀ p ∈ required o, P p) ↔ SimplePositions P (ontologyId o.written).axioms := by
  rw [required, gather]
  constructor
  · rintro h _ ⟨a, ha, rfl⟩
    exact (positions_iff a P).mp (h a ha)
  · exact fun h a ha => (positions_iff a P).mpr (h _ ⟨a, ha, rfl⟩)

/-- An occurrence at any descendant also occurs in the surrounding
class expression. This supplies the closed set for InClass. -/
private theorem class_uses (c : ClassId) {P : ObjPropExpr → Prop}
    (inc : ∀ p, ClassUses p c → P p) : InClass (simpleRoot P) c := by
  refine ⟨fun d => ∀ p, ClassUses p d → P p, inc, fun d hd => ⟨?_, ?_⟩⟩
  · have here (p) (use : headUses p (Arity.node classView d).label) := hd p (.here use)
    cases e : (Arity.node classView d).label <;> rw [e] at here <;>
      first | trivial | exact here _ rfl
  · exact fun _ edge p use => hd p (.child edge use)

private theorem uses (a : AxiomId) :
    simpleAxiom (fun p => Uses p a) a ∧ EveryClass (InClass (simpleRoot fun p => Uses p a)) a := by
  constructor
  · cases a with
    | disjointObjectProperties => exact fun _ h => h
    | objectPropertyCharacteristic _ ch _ => cases ch <;> first | trivial | rfl
    | _ => trivial
  · cases a with
    | subClassOf =>
      exact ⟨class_uses _ (fun _ h => .inl h), class_uses _ (fun _ h => .inr h)⟩
    | equivalentClasses | disjointClasses =>
      exact fun c hc => class_uses c (fun _ h => ⟨c, hc, h⟩)
    | disjointUnion =>
      exact ⟨named _ _, fun c hc => class_uses c (fun _ h => ⟨c, hc, h⟩)⟩
    | objectPropertyDomain | objectPropertyRange => exact class_uses _ (fun _ h => .inr h)
    | dataPropertyDomain | classAssertion => exact class_uses _ (fun _ h => h)
    | hasKey => exact class_uses _ (fun _ h => .inl h)
    | _ => trivial

theorem present (o : Ontology) {p : ObjPropExpr} (h : p ∈ required o) :
    AllOPE (ontologyId o.written).axioms p := by
  obtain ⟨a, ha, mem⟩ := List.mem_flatMap.mp h
  exact ⟨_, ⟨a, ha, rfl⟩, .inl ((positions_iff a _).mpr (uses (axiomId a)) p mem)⟩

#print axioms required_iff
#print axioms present
end L4Factoidal.OWL.RolePositions
