/-
OWL 2 Structural Specification §§2.1, 8.1.1 and 9.1.2.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
OWL 2 Mapping to RDF Graphs §3.2.5, Tables 16 and 17.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

A pair of written operands gives two members of a UML set association
exactly when their structural identities differ. Axiom annotations may
change the identity of the axiom without changing this multiplicity.
-/
import L4Factoidal.OWL.StructuralArity
import L4Factoidal.OWL.MappingDecoration

namespace L4Factoidal.OWL.Mapping.ArityObstruction
open Struct Struct.Structural

variable {o : OntologyDen Axiom Annotation} {anns : Annotations} {c d : ClassExpr}

/-- Multiplicity criterion.
Says: a pair of expressions realises the lower bound precisely when the
two expressions have distinct structural identities.
Does not say: the two class extensions must differ. -/
theorem two_iff (c d : ClassExpr) :
    Arity.Two (images classId [c,d]) ↔ classId c ≠ classId d := by
  rw [Arity.two_images_iff]
  constructor
  · rintro ⟨x,hx,y,hy,ne⟩ eq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact ne (by simp [eq])
  · exact fun ne => ⟨c,by simp,d,by simp,ne⟩

/-- Structural criterion.
Says: a binary equivalence checks both class expressions and the number
of distinct operands regardless of the axiom annotation set.
Does not say: satisfying this test suffices for membership in OWL 2 DL. -/
theorem equivalent_iff (anns : Annotations) (c d : ClassExpr) :
    Arity.axiomIdOk (decorateId anns (axiomId (.equivalentClasses [] [c,d]))) ↔
      classId c ≠ classId d ∧ Arity.expr c ∧ Arity.expr d := by
  change Arity.classGroup (images classId [c,d]) ↔ _
  rw [Arity.classGroup_images, ← Arity.two_images_iff, two_iff]
  simp

/-- Structural criterion.
Says: an intersection with two structurally identical operands fails the
multiplicity condition, including when their written forms differ.
Does not say: intersecting a class with itself changes its extension. -/
theorem intersection_bad (eq : classId c = classId d) :
    ¬ Arity.expr (.intersection [c,d]) := by
  intro ok
  exact (two_iff c d).mp ((Arity.expr_iff _).mp ok).1 eq

/-- Axiom obstruction.
Says: repeated use of the same operand fails the equivalence arity test.
Does not say: its projected logical equivalence is false. -/
theorem self_id :
    ¬ Arity.axiomIdOk (decorateId anns (axiomId (.equivalentClasses [] [c,c]))) :=
  fun ok => ((equivalent_iff anns c c).mp ok).1 rfl

/-- Axiom obstruction.
Says: an invalid repeated intersection on the right excludes the axiom.
Does not say: the other operand fails any check. -/
theorem right_id :
    ¬ Arity.axiomIdOk (decorateId anns
      (axiomId (.equivalentClasses [] [d,.intersection [c,c]]))) :=
  fun ok => intersection_bad rfl ((equivalent_iff anns _ _).mp ok).2.2

/-- Axiom obstruction.
Says: an invalid repeated intersection on the left excludes the axiom.
Does not say: there is an order on the equivalence association. -/
theorem left_id :
    ¬ Arity.axiomIdOk (decorateId anns
      (axiomId (.equivalentClasses [] [.intersection [c,c],d]))) :=
  fun ok => intersection_bad rfl ((equivalent_iff anns _ _).mp ok).2.1

/-- Ontology obstruction.
Says: one occurrence of this structural axiom identity rules out arity
validity in every ontology containing it, including annotated readings.
Does not say: the input graph cannot be parsed into a structural object. -/
theorem self_equivalence
    (mem : (ontologyId o).axioms (decorateId anns (axiomId (.equivalentClasses [] [c,c])))) :
    ¬ Arity.ontology o :=
  fun ok => self_id (((Arity.ontology_iff o).mp ok).2 _ mem)

/-- Ontology obstruction.
Says: a repeated intersection in the right operand excludes the ontology.
Does not say: all mappings of a graph necessarily include this axiom. -/
theorem intersection_right (mem : (ontologyId o).axioms
    (decorateId anns (axiomId (.equivalentClasses [] [d,.intersection [c,c]])))) :
    ¬ Arity.ontology o :=
  fun ok => right_id (((Arity.ontology_iff o).mp ok).2 _ mem)

/-- Ontology obstruction.
Says: a repeated intersection in the left operand excludes the ontology.
Does not say: the ontology has no direct model. -/
theorem intersection_left (mem : (ontologyId o).axioms
    (decorateId anns (axiomId (.equivalentClasses [] [.intersection [c,c],d])))) :
    ¬ Arity.ontology o :=
  fun ok => left_id (((Arity.ontology_iff o).mp ok).2 _ mem)

#print axioms two_iff
#print axioms equivalent_iff
#print axioms intersection_bad
#print axioms self_id
#print axioms right_id
#print axioms left_id
#print axioms self_equivalence
#print axioms intersection_right
#print axioms intersection_left
end L4Factoidal.OWL.Mapping.ArityObstruction
