/-
OWL 2 Structural Specification §§5.8, 8–10 (11 December 2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Entity_Declarations_and_Typing

A finite enumeration of the positions specified by Entity.inBody.
Membership reflects structural identity even when the written tree
repeats operands. Multiplicities play no role in typing.
-/
import L4Factoidal.OWL.EntityTyping

namespace L4Factoidal.OWL.TypingCheck
open Struct Struct.Structural Struct.DL L4Factoidal.RDF

private def individual : Individual → List (EntityKind × WfIri)
  | .named i => [(.namedIndividual, i)]
  | .anon _ => []

private theorem mem_individual (a : Individual) (k : EntityKind) (i : WfIri) :
    (k, i) ∈ individual a ↔ k = .namedIndividual ∧ a = .named i := by
  cases a <;> simp [individual, eq_comm]

private theorem mem_individuals (xs : List Individual) (k : EntityKind) (i : WfIri) :
    (k, i) ∈ xs.flatMap individual ↔ k = .namedIndividual ∧ Individual.named i ∈ xs := by
  simp [mem_individual, and_left_comm]

private def dataProperties (ps : List WfIri) : List (EntityKind × WfIri) :=
  ps.map fun p => (.dataProperty, p)

private theorem mem_dataProperties (ps : List WfIri) (k : EntityKind) (i : WfIri) :
    (k, i) ∈ dataProperties ps ↔ k = .dataProperty ∧ i ∈ ps := by
  rw [dataProperties, List.mem_map]
  constructor
  · rintro ⟨p, hp, eq⟩
    cases eq
    exact ⟨rfl, hp⟩
  · rintro ⟨rfl, hi⟩
    exact ⟨i, hi, rfl⟩

private def expr : ClassExpr → List (EntityKind × WfIri)
  | .intersection cs | .union cs => cs.flatMap fun c => expr c
  | .complement c | .someValuesFrom _ c | .allValuesFrom _ c => expr c
  | .minCard _ _ qual | .maxCard _ _ qual | .exactCard _ _ qual =>
    match qual with
    | none => []
    | some c => expr c
  | .cls c => [(.cls, c)]
  | .oneOf xs => xs.flatMap individual
  | .hasValue _ a => individual a
  | .hasSelf _ => []
  | .dataSomeValuesFrom ps _ | .dataAllValuesFrom ps _ => dataProperties ps
  | .dataHasValue p _ | .dataMinCard _ p _ | .dataMaxCard _ p _ | .dataExactCard _ p _ =>
    [(.dataProperty, p)]

/-- Read a path of structural children on the given representative.
Every immediate child identity has a preimage among the written operands. -/
private theorem inClass_iff (c : ClassExpr) (k : EntityKind) (i : WfIri) :
    Entity.inClass k i (classId c) ↔ Entity.atClass k i (classView c).label ∨
      ∃ d, (classView c).children d ∧ Entity.inClass k i (classId d) := by
  constructor
  · intro h
    cases h with
    | here hit => exact .inl hit
    | child edge hit =>
      obtain ⟨d, hd, rfl⟩ := edge
      exact .inr ⟨d, hd, hit⟩
  · rintro (hit | ⟨d, hd, hit⟩)
    · exact .here hit
    · exact .child ⟨d, hd, rfl⟩ hit

private theorem mem_expr (c : ClassExpr) (k : EntityKind) (i : WfIri) :
    (k, i) ∈ expr c ↔ Entity.inClass k i (classId c) := by
  induction c using expr.induct with
  | case1 cs ih | case2 cs ih =>
    rw [inClass_iff]
    simp only [expr, List.mem_flatMap, classView, Entity.atClass, false_or, members]
    exact exists_congr fun d => and_congr_right (ih d)
  | case3 _ ih | case4 _ _ ih | case5 _ _ ih
  | case7 _ _ _ ih | case9 _ _ _ ih | case11 _ _ _ ih =>
    rw [inClass_iff]
    simpa [expr, classView, Entity.atClass] using ih
  | _ =>
    rw [inClass_iff]
    simp [-List.mem_flatMap, expr, classView, Entity.atClass, members, mem_individual,
      mem_individuals, mem_dataProperties]

private theorem mem_exprs (cs : List ClassExpr) (k : EntityKind) (i : WfIri) :
    (k, i) ∈ cs.flatMap expr ↔ ∃ d, images classId cs d ∧ Entity.inClass k i d := by
  simp only [List.mem_flatMap, mem_expr]
  constructor
  · rintro ⟨c, hc, hit⟩
    exact ⟨_, ⟨c, hc, rfl⟩, hit⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, hit⟩
    exact ⟨c, hc, hit⟩

/-- Explicit declarations of every kind, plus all class, data property
and named individual uses. Object property, datatype and annotation
property uses are separate clauses of Entity.inAxiom. -/
def body (a : Axiom) : List (EntityKind × WfIri) :=
  match a with
  | .declaration _ k i => [(k, i)]
  | .subClassOf _ c d => expr c ++ expr d
  | .equivalentClasses _ cs | .disjointClasses _ cs => cs.flatMap expr
  | .disjointUnion _ t cs => (.cls, t) :: cs.flatMap expr
  | .objectPropertyDomain _ _ c | .objectPropertyRange _ _ c => expr c
  | .subDataPropertyOf _ p q => dataProperties [p, q]
  | .equivalentDataProperties _ ps | .disjointDataProperties _ ps => dataProperties ps
  | .dataPropertyDomain _ p c => (.dataProperty, p) :: expr c
  | .dataPropertyRange _ p _ | .functionalDataProperty _ p => [(.dataProperty, p)]
  | .hasKey _ c _ ps => expr c ++ dataProperties ps
  | .sameIndividual _ xs | .differentIndividuals _ xs => xs.flatMap individual
  | .classAssertion _ c a => expr c ++ individual a
  | .objectPropertyAssertion _ _ a b | .negativeObjectPropertyAssertion _ _ a b =>
    individual a ++ individual b
  | .dataPropertyAssertion _ p a _ | .negativeDataPropertyAssertion _ p a _ =>
    (.dataProperty, p) :: individual a
  | .subObjectPropertyOf .. | .equivalentObjectProperties .. | .disjointObjectProperties ..
  | .inverseObjectProperties .. | .objectPropertyCharacteristic .. | .datatypeDefinition ..
  | .annotationAssertion .. | .subAnnotationPropertyOf .. | .annotationPropertyDomain ..
  | .annotationPropertyRange .. => []

theorem body_iff (a : Axiom) (k : EntityKind) (i : WfIri) :
    (k, i) ∈ body a ↔ Entity.inBody k i (axiomId a) := by
  cases a <;> simp [-List.mem_flatMap, body, axiomId, Entity.inBody, mem_expr, mem_exprs,
    mem_individual, mem_individuals, mem_dataProperties, members, and_or_left]

#print axioms body_iff
end L4Factoidal.OWL.TypingCheck
