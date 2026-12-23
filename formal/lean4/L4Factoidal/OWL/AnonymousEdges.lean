/-
OWL 2 Structural Specification §11.2, second edition (2012).
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Read positive object assertions from a finite axiom closure whose
anonymous individuals are already standardised apart. Adjacency
depends on endpoints alone. Uniqueness and attachment counts depend
on the structural identity of the entire assertion.
-/
import L4Factoidal.OWL.GlobalAnonymous
import L4Factoidal.OWL.StructuralAxiomComparison
import L4Factoidal.OWL.Structure

namespace L4Factoidal.OWL.AnonymousEdges
open Struct Struct.Structural Struct.DL

private def pairs : Axiom → List (String × String)
  | .objectPropertyAssertion _ _ (.anon x) (.anon y) => [(x, y), (y, x)]
  | _ => []

private theorem pairs_iff (a : Axiom) (x y : String) :
    (x, y) ∈ pairs a ↔ Anon.Joins (.anon x) (.anon y) (axiomId a) := by
  cases a with
  | objectPropertyAssertion _ _ i j =>
    cases i <;> cases j <;> simp [pairs, axiomId, Anon.Joins, eq_comm, and_comm]
  | _ => simp [pairs, axiomId, Anon.Joins]

/-- Both orientations of an anonymous edge are present. A self-loop
is retained so that the separate forest test can detect it. -/
def edges (o : Ontology) : List (String × String) :=
  (o.axioms.flatMap pairs).eraseDups

theorem mem_edges (o : Ontology) (x y : String) :
    (x, y) ∈ edges o ↔ Anon.Edge (ontologyId o.written).axioms x y := by
  simp only [edges, List.mem_eraseDups, List.mem_flatMap, pairs_iff]
  constructor
  · rintro ⟨a, ha, joins⟩
    exact ⟨_, ⟨a, ha, rfl⟩, joins⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, joins⟩
    exact ⟨a, ha, joins⟩

private def attached : Axiom → List String
  | .objectPropertyAssertion _ _ (.anon x) (.named _)
  | .objectPropertyAssertion _ _ (.named _) (.anon x) => [x]
  | _ => []

private theorem attached_iff (a : Axiom) (x : String) :
    x ∈ attached a ↔ ∃ i, Anon.Joins (.anon x) (.named i) (axiomId a) := by
  cases a with
  | objectPropertyAssertion _ _ i j =>
    cases i <;> cases j <;> simp [attached, axiomId, Anon.Joins, eq_comm]
  | _ => simp [attached, axiomId, Anon.Joins]

/-- All anonymous labels with at least one attachment to a named
individual. This includes labels isolated in the anonymous graph. -/
def names (o : Ontology) : List String := (o.axioms.flatMap attached).eraseDups

theorem attached_mem (o : Ontology) {x : String} {a : AxiomId}
    (h : Anon.Attachment (ontologyId o.written).axioms x a) : x ∈ names o := by
  obtain ⟨⟨w, hw, rfl⟩, joins⟩ := h
  rw [names, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨w, hw, (attached_iff w x).mpr joins⟩

private def atMostOne : List Axiom → Bool
  | [] => true
  | a :: xs => xs.all fun b => sameAxiom b a

private theorem atMostOne_iff (xs : List Axiom) :
    atMostOne xs = true ↔ Anon.AtMostOne (images axiomId xs) := by
  cases xs with
  | nil => simp [atMostOne, Anon.AtMostOne, images, image, members]
  | cons a xs =>
    rw [atMostOne, List.all_eq_true]
    constructor
    · intro all
      have eq (b) (hb : images axiomId (a :: xs) b) : b = axiomId a := by
        obtain ⟨c, hc, rfl⟩ := hb
        rcases List.mem_cons.mp hc with rfl | mem
        · rfl
        · exact (sameAxiom_iff c a).mp (all c mem)
      exact fun b c hb hc => (eq b hb).trans (eq c hc).symm
    · intro one b hb
      exact (sameAxiom_iff b a).mpr (one _ _ ⟨b, .tail _ hb, rfl⟩ ⟨a, .head _, rfl⟩)

private theorem select_iff (o : Ontology) (f : Axiom → Bool) (P : AxiomId → Prop)
    (ok : ∀ a, f a = true ↔ P (axiomId a)) :
    atMostOne (o.axioms.filter f) = true ↔
      Anon.AtMostOne (fun a => (ontologyId o.written).axioms a ∧ P a) := by
  rw [atMostOne_iff]
  apply Iff.of_eq
  apply congrArg Anon.AtMostOne
  funext a
  apply propext
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨mem, test⟩ := List.mem_filter.mp hw
    exact ⟨⟨w, mem, rfl⟩, (ok w).mp test⟩
  · rintro ⟨⟨w, mem, rfl⟩, hit⟩
    exact ⟨w, List.mem_filter.mpr ⟨mem, (ok w).mpr hit⟩, rfl⟩

private def oneEdge (o : Ontology) (x y : String) : Bool :=
  atMostOne (o.axioms.filter fun a => (pairs a).contains (x, y))

private theorem oneEdge_iff (o : Ontology) (x y : String) :
    oneEdge o x y = true ↔ Anon.AtMostOne (fun a =>
      (ontologyId o.written).axioms a ∧ Anon.Joins (.anon x) (.anon y) a) := by
  apply select_iff
  intro a
  rw [List.contains_iff_mem, pairs_iff]

/-- Check all assertions for each pair, including reverse assertions
and those whose annotations or object property expressions differ. -/
def unique (o : Ontology) : Bool :=
  (edges o).all fun e => oneEdge o e.1 e.2

theorem unique_iff (o : Ontology) :
    unique o = true ↔ Anon.Unique (ontologyId o.written).axioms := by
  rw [unique, List.all_eq_true]
  constructor
  · intro all x y a b ha hb
    have mem := (mem_edges o x y).mpr ⟨a, ha⟩
    exact (oneEdge_iff o x y).mp (all _ mem) a b ha hb
  · rintro one ⟨x, y⟩ _
    exact (oneEdge_iff o x y).mpr (one x y)

/-- Count assertions for this anonymous individual across all named
neighbours and both orientations, including the zero-attachment case. -/
def bound (o : Ontology) (x : String) : Bool :=
  atMostOne (o.axioms.filter fun a => (attached a).contains x)

theorem bound_iff (o : Ontology) (x : String) :
    bound o x = true ↔ Anon.AtMostOne (Anon.Attachment (ontologyId o.written).axioms x) := by
  unfold Anon.Attachment
  apply select_iff
  intro a
  rw [List.contains_iff_mem, attached_iff]

#print axioms mem_edges
#print axioms attached_mem
#print axioms unique_iff
#print axioms bound_iff
end L4Factoidal.OWL.AnonymousEdges
