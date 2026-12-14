/-
OWL 2 Structural Specification §11.2, second edition, 11 December 2012.
Controls on the structural occurrence restrictions. Simplicity is an
input, independent of the §11.1 hierarchy used to establish it.
-/
import L4Factoidal.OWL.GlobalPositions

namespace L4Factoidal.OWL.Struct.DL.Position.Tests
open Structural L4Factoidal.RDF

private def one (a : Axiom) : AxiomId → Prop := fun k => k = axiomId a
private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩

private theorem top_one (a : Axiom) :
    TopData (one a) ↔ topDataAxiom (axiomId a) ∧
      EveryClass (InClass topDataRoot) (axiomId a) :=
  ⟨fun h => h _ rfl, by rintro h _ rfl; exact h⟩

private theorem simple_one (s : ObjPropExpr → Prop) (a : Axiom) :
    SimplePositions s (one a) ↔ simpleAxiom s (axiomId a) ∧
      EveryClass (InClass (simpleRoot s)) (axiomId a) :=
  ⟨fun h => h _ rfl, by rintro h _ rfl; exact h⟩

/-- Only the superproperty slot has an exception. An inclusion of
the top property in itself uses both slots and therefore fails. -/
theorem data_inclusion (sub sup : WfIri) :
    TopData (one (.subDataPropertyOf [] sub sup)) ↔ sub ≠ DS.topData := by
  rw [top_one]
  exact and_iff_left trivial

theorem data_order :
    TopData (one (.subDataPropertyOf [] p DS.topData)) ∧
      ¬ TopData (one (.subDataPropertyOf [] DS.topData p)) ∧
      ¬ TopData (one (.subDataPropertyOf [] DS.topData DS.topData)) := by
  simp only [data_inclusion]
  exact ⟨by decide, fun h => h rfl, fun h => h rfl⟩

/-- Table 5's implicit declarations are outside Ax. A declaration
actually present in Ax is tested against §11.2. -/
theorem explicit_declaration :
    TopData (fun _ => False) ∧ ¬ TopData (one (.declaration [] .dataProperty DS.topData)) :=
  ⟨fun _ h => False.elim h, fun h => (h _ rfl).1 rfl⟩

theorem annotation_iri :
    TopData (one (.annotationAssertion [] p (.named q) (.iri DS.topData))) :=
  (top_one _).mpr ⟨trivial, trivial⟩

theorem data_assertions (l : WfLiteral) :
    ¬ TopData (one (.dataPropertyAssertion [] DS.topData (.named p) l)) ∧
      ¬ TopData (one (.negativeDataPropertyAssertion [] DS.topData (.named p) l)) :=
  ⟨fun h => (h _ rfl).1 rfl, fun h => (h _ rfl).1 rfl⟩

theorem data_key :
    ¬ TopData (one (.hasKey [] (.cls DS.thing) [] [p, DS.topData])) := by
  intro h
  exact (h _ rfl).1 (by simp [members])

/-- The illegal data property is inside the qualifier of a cardinality
restriction, inside an axiom with several class expressions. -/
theorem nested_data :
    ¬ TopData (one (.equivalentClasses [] [.cls p, .maxCard 2 (.prop q)
      (some (.dataAllValuesFrom [DS.topData] (.datatype xsdString)))])) := by
  let inner := ClassExpr.dataAllValuesFrom [DS.topData] (.datatype xsdString)
  let outer := ClassExpr.maxCard 2 (.prop q) (some inner)
  intro h
  have all := (h _ rfl).2
  have allowed : InClass topDataRoot (classId outer) :=
    all _ ⟨outer, by simp [members, outer, inner], rfl⟩
  have next := ((inClass_iff _ _).mp allowed).2 inner rfl
  exact ((inClass_iff _ _).mp next).1 List.mem_cons_self

variable (s : ObjPropExpr → Prop)

private theorem class_one (c : ClassExpr) :
    SimplePositions s (one (.classAssertion [] c (.named q))) ↔
      InClass (simpleRoot s) (classId c) := by
  rw [simple_one]
  exact and_iff_right trivial

/-- An existential, universal or has-value restriction allows a
non-simple role. An outer cardinality does not change those slots. -/
theorem nested_unrestricted (r t : ObjPropExpr) (n : Nat) :
    SimplePositions s (one (.classAssertion []
      (.exactCard n r (some (.someValuesFrom t (.allValuesFrom t (.hasValue t (.named p))))))
      (.named q))) ↔ s r := by
  rw [class_one, inClass_iff]
  refine ⟨And.left, fun hr => ⟨hr, ?_⟩⟩
  intro c hc
  have eq : ClassExpr.someValuesFrom t (.allValuesFrom t (.hasValue t (.named p))) = c :=
    Option.some.inj hc
  subst c
  rw [inClass_iff]
  refine ⟨trivial, ?_⟩
  rintro _ rfl
  rw [inClass_iff]
  refine ⟨trivial, ?_⟩
  rintro _ rfl
  rw [inClass_iff]
  exact ⟨trivial, fun _ h => False.elim h⟩

/-- Conversely, intervening constructors cannot hide a non-simple
role in ObjectHasSelf. The inverse is supplied to the predicate intact. -/
theorem nested_self :
    SimplePositions s (one (.hasKey []
      (.complement (.someValuesFrom (.prop q) (.hasSelf (.inverse p)))) [.prop q] [])) ↔
      s (.inverse p) := by
  rw [simple_one]
  change (True ∧ InClass (simpleRoot s)
    (classId (.complement (.someValuesFrom (.prop q) (.hasSelf (.inverse p)))))) ↔ _
  rw [true_and, inClass_iff]
  simp only [classView, simpleRoot, true_and, forall_eq]
  rw [inClass_iff]
  simp only [classView, simpleRoot, true_and, forall_eq]
  rw [inClass_iff]
  simp [classView, simpleRoot]

/-- There is no exception for a minimum of zero or an absent qualifier. -/
theorem unqualified (r : ObjPropExpr) :
    (SimplePositions s (one (.classAssertion [] (.minCard 0 r none) (.named q))) ↔ s r) ∧
    (SimplePositions s (one (.classAssertion [] (.maxCard 0 r none) (.named q))) ↔ s r) := by
  constructor <;> rw [class_one, inClass_iff] <;> simp [classView, simpleRoot]

theorem characteristics (r : ObjPropExpr) :
    (SimplePositions s (one (.objectPropertyCharacteristic [] .functional r)) ↔ s r) ∧
    (SimplePositions s (one (.objectPropertyCharacteristic [] .inverseFunctional r)) ↔ s r) ∧
    (SimplePositions s (one (.objectPropertyCharacteristic [] .asymmetric r)) ↔ s r) ∧
    (SimplePositions s (one (.objectPropertyCharacteristic [] .irreflexive r)) ↔ s r) ∧
    SimplePositions s (one (.objectPropertyCharacteristic [] .reflexive r)) ∧
    SimplePositions s (one (.objectPropertyCharacteristic [] .symmetric r)) ∧
    SimplePositions s (one (.objectPropertyCharacteristic [] .transitive r)) := by
  simp [simple_one, axiomId, simpleAxiom, EveryClass]

theorem disjoint_roles (r t : ObjPropExpr) :
    SimplePositions s (one (.disjointObjectProperties [] [r, t])) ↔ s r ∧ s t := by
  simp [simple_one, axiomId, simpleAxiom, EveryClass, members]

#print axioms data_inclusion
#print axioms explicit_declaration
#print axioms nested_data
#print axioms nested_unrestricted
#print axioms nested_self
#print axioms unqualified
#print axioms characteristics
#print axioms disjoint_roles

end L4Factoidal.OWL.Struct.DL.Position.Tests
