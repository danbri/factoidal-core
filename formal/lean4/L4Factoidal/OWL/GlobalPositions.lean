/-
OWL 2 Structural Specification §11.2, second edition, 11 December 2012.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Restrictions on owl:topDataProperty and simple roles. The input Ax is
the axiom closure after disambiguation and standardisation apart. The
§11.1 simplicity predicate must be taken over that same closure. Typing,
arity, property hierarchy regularity, datatype and anonymous individual
conditions are separate judgements.
-/
import L4Factoidal.OWL.StructuralArity

namespace L4Factoidal.OWL.Struct.DL
open Structural

namespace Position

/-- Check the immediate positions at every depth. In particular, a
filler of a number restriction is checked according to its own root. -/
def InClass (P : ClassHead → Prop) : ClassId → Prop :=
  Arity.AllNodes (Arity.node classView) (fun head _ => P head)

theorem inClass_iff (P : ClassHead → Prop) (c : ClassExpr) :
    InClass P (classId c) ↔ P (classView c).label ∧
      ∀ d, (classView c).children d → InClass P (classId d) := by
  unfold InClass
  rw [Arity.allNodes_iff]
  apply and_congr Iff.rfl
  constructor
  · exact fun h d hd => h _ ⟨d, hd, rfl⟩
  · rintro h _ ⟨d, hd, rfl⟩
    exact h d hd

/-- All class expression fields of an axiom. The defined class in
DisjointUnion is a named class, hence has no nested restrictions. -/
def EveryClass (P : ClassId → Prop) : AxiomId → Prop
  | .subClassOf _ c d => P c ∧ P d
  | .equivalentClasses _ cs | .disjointClasses _ cs => ∀ c, cs c → P c
  | .disjointUnion _ i cs => P (classId (.cls i)) ∧ ∀ c, cs c → P c
  | .objectPropertyDomain _ _ c | .objectPropertyRange _ _ c | .dataPropertyDomain _ _ c
  | .hasKey _ c _ _ | .classAssertion _ c _ => P c
  | .declaration .. | .subObjectPropertyOf .. | .equivalentObjectProperties ..
  | .disjointObjectProperties .. | .inverseObjectProperties .. | .objectPropertyCharacteristic ..
  | .subDataPropertyOf .. | .equivalentDataProperties .. | .disjointDataProperties ..
  | .dataPropertyRange .. | .functionalDataProperty .. | .datatypeDefinition ..
  | .sameIndividual .. | .differentIndividuals .. | .objectPropertyAssertion ..
  | .negativeObjectPropertyAssertion .. | .dataPropertyAssertion ..
  | .negativeDataPropertyAssertion .. | .annotationAssertion ..
  | .subAnnotationPropertyOf .. | .annotationPropertyDomain .. | .annotationPropertyRange .. => True

/-- Figures 10 and 11. Every data-property coordinate counts. -/
def topDataRoot : ClassHead → Prop
  | .dataSomeValuesFrom ps _ | .dataAllValuesFrom ps _ => DS.topData ∉ ps
  | .dataHasValue p _ | .dataMinCard _ p _ | .dataMaxCard _ p _ | .dataExactCard _ p _ =>
    p ≠ DS.topData
  | .cls _ | .intersection | .union | .complement | .oneOf _ | .someValuesFrom _
  | .allValuesFrom _ | .hasValue .. | .hasSelf _ | .minCard .. | .maxCard .. | .exactCard .. => True

/-- §5.8.1 distinguishes declarations in Ax from the implicit built-in
declarations of Table 5. We take §11.2 literally for an explicit data
property declaration in Ax. A built-in declaration supplied only by
Table 5 is outside Ax. A bare annotation IRI is not a use of the data
property. Other uses of reserved vocabulary have separate restrictions. -/
def topDataAxiom : AxiomId → Prop
  | .declaration _ .dataProperty p => p ≠ DS.topData
  | .declaration _ _ _ => True
  | .subDataPropertyOf _ sub _ => sub ≠ DS.topData
  | .equivalentDataProperties _ ps | .disjointDataProperties _ ps | .hasKey _ _ _ ps =>
    ¬ ps DS.topData
  | .dataPropertyDomain _ p _ | .dataPropertyRange _ p _ | .functionalDataProperty _ p
  | .dataPropertyAssertion _ p _ _ | .negativeDataPropertyAssertion _ p _ _ => p ≠ DS.topData
  | .subClassOf .. | .equivalentClasses .. | .disjointClasses .. | .disjointUnion ..
  | .subObjectPropertyOf .. | .equivalentObjectProperties .. | .disjointObjectProperties ..
  | .inverseObjectProperties .. | .objectPropertyDomain .. | .objectPropertyRange ..
  | .objectPropertyCharacteristic .. | .datatypeDefinition .. | .sameIndividual ..
  | .differentIndividuals .. | .classAssertion .. | .objectPropertyAssertion ..
  | .negativeObjectPropertyAssertion .. | .annotationAssertion ..
  | .subAnnotationPropertyOf .. | .annotationPropertyDomain .. | .annotationPropertyRange .. => True

/-- §11.2, first list. A number restriction constrains its own
object property expression, including an inverse and even at n = 0.
A nested existential or universal has its own unrestricted role slot. -/
def simpleRoot (simple : ObjPropExpr → Prop) : ClassHead → Prop
  | .hasSelf p | .minCard _ p | .maxCard _ p | .exactCard _ p => simple p
  | .cls _ | .intersection | .union | .complement | .oneOf _ | .someValuesFrom _
  | .allValuesFrom _ | .hasValue .. | .dataSomeValuesFrom .. | .dataAllValuesFrom ..
  | .dataHasValue .. | .dataMinCard .. | .dataMaxCard .. | .dataExactCard .. => True

/-- §11.2, second list. Key properties themselves are unrestricted by
this clause. The key class is checked by EveryClass. -/
def simpleAxiom (simple : ObjPropExpr → Prop) : AxiomId → Prop
  | .disjointObjectProperties _ ps => ∀ p, ps p → simple p
  | .objectPropertyCharacteristic _ ch p =>
    match ch with
    | .functional | .inverseFunctional | .irreflexive | .asymmetric => simple p
    | .reflexive | .symmetric | .transitive => True
  | .declaration .. | .subClassOf .. | .equivalentClasses .. | .disjointClasses ..
  | .disjointUnion .. | .subObjectPropertyOf .. | .equivalentObjectProperties ..
  | .inverseObjectProperties .. | .objectPropertyDomain .. | .objectPropertyRange ..
  | .subDataPropertyOf .. | .equivalentDataProperties .. | .disjointDataProperties ..
  | .dataPropertyDomain .. | .dataPropertyRange .. | .functionalDataProperty ..
  | .datatypeDefinition .. | .hasKey .. | .sameIndividual .. | .differentIndividuals ..
  | .classAssertion .. | .objectPropertyAssertion .. | .negativeObjectPropertyAssertion ..
  | .dataPropertyAssertion .. | .negativeDataPropertyAssertion .. | .annotationAssertion ..
  | .subAnnotationPropertyOf .. | .annotationPropertyDomain .. | .annotationPropertyRange .. => True

end Position
open Position

/-- §11.2. The only permitted data-property position for
owl:topDataProperty is the superproperty of a data inclusion. -/
def TopData (ax : AxiomId → Prop) : Prop :=
  ∀ a, ax a → topDataAxiom a ∧ EveryClass (InClass topDataRoot) a

/-- §11.2. Check both the axiom forms and all nested class expressions. -/
def SimplePositions (simple : ObjPropExpr → Prop) (ax : AxiomId → Prop) : Prop :=
  ∀ a, ax a → simpleAxiom simple a ∧ EveryClass (InClass (simpleRoot simple)) a

theorem TopData.subset {ax bx : AxiomId → Prop} (ok : TopData ax)
    (sub : ∀ a, bx a → ax a) : TopData bx := fun a ha => ok a (sub a ha)

private theorem inClass_mono {s t : ObjPropExpr → Prop} (inc : ∀ p, s p → t p)
    (x : ClassId) (h : InClass (simpleRoot s) x) : InClass (simpleRoot t) x := by
  have root (c : ClassHead) : simpleRoot s c → simpleRoot t c := by
    cases c <;> simp only [simpleRoot] <;> first | exact inc _ | exact id
  obtain ⟨S, hx, closed⟩ := h
  exact ⟨S, hx, fun c hc => ⟨root _ (closed c hc).1, (closed c hc).2⟩⟩

/-- Passing to a subset of the axioms preserves these conditions when
the set of simple roles grows. The inclusion is an explicit premise. -/
theorem SimplePositions.weaken {ax bx : AxiomId → Prop} {s t : ObjPropExpr → Prop}
    (ok : SimplePositions s ax) (sub : ∀ a, bx a → ax a) (inc : ∀ p, s p → t p) :
    SimplePositions t bx := by
  intro a ha
  obtain ⟨atRoot, classes⟩ := ok a (sub a ha)
  constructor
  · cases a with
    | disjointObjectProperties => exact fun p hp => inc p (atRoot p hp)
    | objectPropertyCharacteristic _ ch p =>
      cases ch <;> first | exact inc p atRoot | trivial
    | _ => trivial
  · have mono := inClass_mono inc
    cases a <;> simp only [EveryClass] at classes ⊢
    all_goals first
      | trivial
      | exact mono _ classes
      | exact ⟨mono _ classes.1, mono _ classes.2⟩
      | exact fun c hc => mono c (classes c hc)
      | exact ⟨mono _ classes.1, fun c hc => mono c (classes.2 c hc)⟩

#print axioms inClass_iff
#print axioms TopData.subset
#print axioms SimplePositions.weaken

end L4Factoidal.OWL.Struct.DL
