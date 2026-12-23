/-
Finite check for the datatype classification clause of OWL 2
Structural Specification §11.2. Dependency ordering is independent.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure
-/
import L4Factoidal.OWL.DatatypeOccurrences
import L4Factoidal.OWL.DatatypeVocabulary
import L4Factoidal.OWL.StructuralAxiomComparison
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.DatatypeDefinitionCheck
open Struct Struct.Structural Struct.DL L4Factoidal.RDF

private def defines (d : WfIri) : Axiom → Bool
  | .datatypeDefinition _ t _ => t == d
  | _ => false

private theorem defines_iff (d : WfIri) (a : Axiom) :
    defines d a = true ↔ ∃ ns r, axiomId a = .datatypeDefinition ns d r := by
  cases a <;> simp [defines, axiomId, Subtype.ext_iff]

private theorem definitions (d : WfIri) (o : Ontology) :
    images axiomId (o.axioms.filter (defines d)) =
      Datatype.defines (ontologyId o.written).axioms d := by
  funext a
  apply propext
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨mem, defn⟩ := List.mem_filter.mp hx
    exact ⟨⟨x, mem, rfl⟩, (defines_iff d x).mp defn⟩
  · rintro ⟨⟨x, mem, rfl⟩, defn⟩
    exact ⟨x, List.mem_filter.mpr ⟨mem, (defines_iff d x).mpr defn⟩, rfl⟩

private theorem empty_iff (xs : List Axiom) :
    xs.isEmpty = true ↔ ∀ a, ¬ images axiomId xs a := by
  cases xs with
  | nil => simp [images, image, members]
  | cons x xs => exact iff_of_false Bool.false_ne_true (fun h => h _ ⟨x, .head _, rfl⟩)

/-- Repeated presentations of a single definition are permitted. Its
annotations and the range are both part of the structural identity. -/
private def unique : List Axiom → Bool
  | [] => false
  | a :: xs => xs.all fun b => sameAxiom b a

private theorem unique_iff (xs : List Axiom) :
    unique xs = true ↔ ∃ a, images axiomId xs a ∧ ∀ b, images axiomId xs b → b = a := by
  cases xs with
  | nil => simp [unique, images, image, members]
  | cons x xs =>
    rw [unique, List.all_eq_true]
    constructor
    · intro all
      refine ⟨_, ⟨x, .head _, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rcases List.mem_cons.mp hy with rfl | h
      · rfl
      · exact (sameAxiom_iff y x).mp (all y h)
    · rintro ⟨a, _, only⟩ y hy
      exact (sameAxiom_iff y x).mpr ((only _ ⟨y, .tail _ hy, rfl⟩).trans
        (only _ ⟨x, .head _, rfl⟩).symm)

private def classified (o : Ontology) (d : WfIri) : Bool :=
  let xs := o.axioms.filter (defines d)
  if d = DS.rdfsLiteral ∨ StandardDatatype d then xs.isEmpty else unique xs

private theorem classified_iff (o : Ontology) (d : WfIri) :
    classified o d = true ↔ Datatype.Classified StandardDatatype (ontologyId o.written).axioms d := by
  by_cases lit : d = DS.rdfsLiteral
  · subst d
    simp only [classified, Datatype.Classified, not_standard_literal, eq_self, ne_eq,
      not_true_eq_false, not_false_eq_true, if_true, false_and, true_and,
      or_false, empty_iff, definitions]
  by_cases std : StandardDatatype d <;>
    simp only [classified, Datatype.Classified, lit, std, ne_eq, false_or, not_true_eq_false,
      not_false_eq_true, if_false, if_true, true_and, false_and, or_false, empty_iff,
      unique_iff, definitions]

private theorem occurs_iff (o : Ontology) (d : WfIri) :
    d ∈ (o.axioms.flatMap TypingCheck.datatypes).eraseDups ↔
      Datatype.occurs (ontologyId o.written).axioms d := by
  simp only [List.mem_eraseDups, List.mem_flatMap, TypingCheck.datatypes_iff]
  constructor
  · rintro ⟨a, ha, occ⟩
    exact ⟨_, ⟨a, ha, rfl⟩, occ⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, occ⟩
    exact ⟨a, ha, occ⟩

/-- Test the supplied finite axiom set. For an imports closure, use
the combined axioms after standardising anonymous individuals apart. -/
def check (o : Ontology) : Bool :=
  (o.axioms.flatMap TypingCheck.datatypes).eraseDups.all (classified o)

theorem check_iff (o : Ontology) :
    check o = true ↔ ∀ d, Datatype.occurs (ontologyId o.written).axioms d →
      Datatype.Classified StandardDatatype (ontologyId o.written).axioms d := by
  simp only [check, List.all_eq_true, occurs_iff, classified_iff]

#print axioms check_iff
end L4Factoidal.OWL.DatatypeDefinitionCheck
