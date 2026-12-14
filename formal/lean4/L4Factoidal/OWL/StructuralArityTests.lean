/-
OWL 2 Structural Specification §2.1 and §§7–10, second edition,
11 December 2012. Tests of multiplicities on disambiguated syntax.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
-/
import L4Factoidal.OWL.StructuralArity

namespace L4Factoidal.OWL.Struct.Arity.Tests
open Structural L4Factoidal.RDF

private def p : WfIri := ⟨"urn:p", rfl⟩
private def q : WfIri := ⟨"urn:q", rfl⟩
private def a : ClassExpr := .cls p
private def b : ClassExpr := .cls q

private theorem cls_ok (c : WfIri) : expr (.cls c) :=
  (expr_iff _).mpr ⟨trivial, fun _ h => False.elim h⟩

private theorem distinct : classId a ≠ classId b := by
  intro h
  exact (by decide : p ≠ q) (ClassHead.cls.inj ((classId_eq_iff _ _).mp h).1)

/-- Two occurrences of a single structural object leave one member. -/
theorem disjoint_collapsed (x y : ClassExpr) (h : classId x = classId y) :
    ¬ Arity.axiom (.disjointClasses [] [x, y]) := by
  rw [disjoint_iff]
  simp [h]

theorem repeated_class :
    ¬ Arity.axiom (.disjointClasses [] [a, a]) := disjoint_collapsed a a rfl

/-- Different written trees can still identify the same operand. -/
theorem permuted_class :
    ¬ Arity.axiom (.disjointClasses [] [.union [a, b], .union [b, a]]) := by
  apply disjoint_collapsed
  rw [classId_eq_iff]
  refine ⟨rfl, ?_⟩
  have eq : members [a, b] = members [b, a] := by
    funext x
    simp [members, or_comm]
  exact congrArg (image classId) eq

/-- A third occurrence does no harm when two distinct classes remain. -/
theorem two_classes : Arity.axiom (.disjointClasses [] [a, b, a]) := by
  rw [disjoint_iff]
  refine ⟨⟨a, by simp, b, by simp, distinct⟩, ?_⟩
  simp [a, b, cls_ok]

/-- The left-hand class of a disjoint union is a separate association. -/
theorem disjoint_union :
    ¬ Arity.axiom (.disjointUnion [] p [b, b]) ∧
      Arity.axiom (.disjointUnion [] DS.thing [a, b, a]) :=
  ⟨disjoint_collapsed b b rfl, two_classes⟩

/-- The arity test reaches a malformed union inside a restriction. -/
theorem nested_union :
    ¬ Arity.axiom (.classAssertion [] (.someValuesFrom (.prop p) (.union [a, a])) (.named q)) := by
  intro h
  have inner := ((expr_iff (.someValuesFrom (.prop p) (.union [a, a]))).mp h.2).2 _ rfl
  exact repeated_class ((disjoint_iff _ _).mpr ((union_iff _).mp inner))

/-- The data range at a nested cardinality restriction is checked too. -/
theorem nested_empty_range :
    ¬ expr (.dataMinCard 1 p (some (.oneOf []))) := by
  intro h
  have ranges : ∀ d ∈ some (rangeId (.oneOf [])), rangeIdOk d := ((expr_iff _).mp h).1
  have empty := ((range_iff (.oneOf [])).mp (ranges _ rfl)).1
  obtain ⟨_, _, hmem, _⟩ := empty
  exact List.not_mem_nil hmem

theorem repeated_range :
    ¬ range (.intersection [.datatype p, .datatype p]) := by
  intro h
  have two : Two (images rangeId [.datatype p, .datatype p]) := ((range_iff _).mp h).1
  simpa using (two_images_iff _ _).mp two

theorem restriction_pairs (f : WfIri) (l : WfLiteral) :
    range (.restriction p [(f, l)]) ∧ ¬ range (.restriction p []) := by
  constructor
  · exact (range_iff _).mpr
      ⟨⟨_, _, List.mem_cons_self, rfl⟩, fun _ h => False.elim h⟩
  · intro h
    obtain ⟨_, _, hmem, _⟩ := ((range_iff _).mp h).1
    exact List.not_mem_nil hmem

/-- Both written positions count even when they contain the same role. -/
theorem transitive_chain (r : ObjPropExpr) :
    Arity.axiom (.subObjectPropertyOf [] (.chain [r, r]) r) :=
  (chain_iff _ _ _).mpr (Nat.le_refl 2)

theorem chain_order (r s : ObjPropExpr) :
    Arity.axiom (.subObjectPropertyOf [] (.chain [r, s]) r) ∧
      Arity.axiom (.subObjectPropertyOf [] (.chain [s, r]) r) :=
  ⟨(chain_iff _ _ _).mpr (Nat.le_refl 2), (chain_iff _ _ _).mpr (Nat.le_refl 2)⟩

theorem chain_forms (r : ObjPropExpr) :
    Arity.axiom (.subObjectPropertyOf [] (.single r) r) ∧
    ¬ Arity.axiom (.subObjectPropertyOf [] (.chain []) r) ∧
    ¬ Arity.axiom (.subObjectPropertyOf [] (.chain [r]) r) := by
  rw [chain_iff, chain_iff]
  exact ⟨⟨trivial, Nat.le_refl 1⟩, by decide, (by decide : ¬ 2 ≤ 1)⟩

/-- The explicit-chain production has to be checked before forgetting
how a one-element sequence was written (Figure 14). -/
theorem chain_syntax_matters (r : ObjPropExpr) :
    let a := Axiom.subObjectPropertyOf [] (.single r) r
    let b := Axiom.subObjectPropertyOf [] (.chain [r]) r
    axiomId a = axiomId b ∧ Arity.axiom a ∧ ¬ Arity.axiom b :=
  ⟨rfl, (chain_forms r).1, (chain_forms r).2.2⟩

/-- Figure 10 counts positions, so a repeated data property is still
a two-coordinate tuple. OWL 2 supplies only unary data ranges. -/
theorem data_coordinates :
    expr (.dataSomeValuesFrom [p] (.datatype q)) ∧
    ¬ expr (.dataSomeValuesFrom [p, p] (.datatype q)) ∧
    ¬ expr (.dataAllValuesFrom [] (.datatype q)) := by
  have ok : range (.datatype q) :=
    (range_iff _).mpr ⟨trivial, fun _ h => False.elim h⟩
  refine ⟨(expr_iff _).mpr ⟨⟨rfl, ok⟩, fun _ h => False.elim h⟩, ?_, ?_⟩
  · intro h
    exact (by decide : 2 ≠ 1) ((expr_iff _).mp h).1.1
  · intro h
    exact (by decide : 0 ≠ 1) ((expr_iff _).mp h).1.1

/-- The second edition's §9.5 prose strengthens the BNF. -/
theorem key_groups :
    ¬ Arity.axiom (.hasKey [] a [] []) ∧
      Arity.axiom (.hasKey [] a [.prop p] []) ∧
      Arity.axiom (.hasKey [] a [] [q]) := by
  simp [key_iff, a, cls_ok]

/-- Repetition of an annotation is permitted and has no bearing
on the independent lower bound on individuals. -/
theorem annotation_occurrences (ann : Annotation) :
    Arity.axiom (.differentIndividuals [ann, ann] [.named p, .named q]) ∧
      ¬ Arity.axiom (.sameIndividual [ann, ann] [.named p, .named p]) := by
  constructor
  · exact ⟨trivial, .named p, by simp [members], .named q, by simp [members],
      fun h => (by decide : p ≠ q) (Individual.named.inj h)⟩
  · intro h
    have two : Two (members [Individual.named p, .named p]) := h.2
    simp [Two, members] at two

#print axioms disjoint_collapsed
#print axioms permuted_class
#print axioms two_classes
#print axioms disjoint_union
#print axioms nested_union
#print axioms nested_empty_range
#print axioms transitive_chain
#print axioms chain_forms
#print axioms data_coordinates
#print axioms key_groups
#print axioms annotation_occurrences

end L4Factoidal.OWL.Struct.Arity.Tests
