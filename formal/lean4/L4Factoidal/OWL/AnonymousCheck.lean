/-
OWL 2 Structural Specification §11.2, Restrictions on the Usage
of Anonymous Individuals, second edition.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure

Decide the printed conditions on the structural axiom closure.
Use undirected adjacency for the forest and component conditions.
Count complete structural assertions for the two uniqueness tests.
-/
import L4Factoidal.OWL.AnonymousPositions
import L4Factoidal.OWL.AnonymousEdges
import L4Factoidal.OWL.MappingReach

namespace L4Factoidal.OWL.AnonymousCheck
open Struct Struct.Structural Struct.DL AnonymousEdges

private theorem visits (es : List (String × String)) {E : String → String → Prop}
    (rep : ∀ x y, (x,y) ∈ es ↔ E x y) (x y : String) :
    y ∈ Mapping.Reach.vertices es x ↔ Anon.Reach E x y := by
  rw [Mapping.Reach.mem_vertices]
  constructor
  · intro path
    induction path with
    | self => exact .refl
    | step _ e h => exact .step h ((rep ..).mp e)
  · intro path
    induction path with
    | refl => exact .self
    | step _ e h => exact .step h ((rep ..).mpr e)

private def cut (o : Ontology) (x y : String) :=
  (edges o).filter fun e => ¬ ((e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x))

private theorem mem_cut (o : Ontology) (x y u w : String) :
    (u,w) ∈ cut o x y ↔ Anon.Cut (ontologyId o.written).axioms x y u w := by
  simp only [cut,List.mem_filter,mem_edges,decide_eq_true_eq,Anon.Cut]

/-- Removing both directions must disconnect the two endpoints.
For a self-loop the empty walk still connects them. -/
def forest (o : Ontology) : Bool :=
  (edges o).all fun e => !(Mapping.Reach.vertices (cut o e.1 e.2) e.1).contains e.2

theorem forest_iff (o : Ontology) :
    forest o = true ↔ Anon.Forest (ontologyId o.written).axioms := by
  simp only [forest,List.all_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,visits _ (mem_cut o _ _)]
  constructor
  · intro good x y h
    exact good (x,y) ((mem_edges o x y).mpr h)
  · rintro good ⟨x,y⟩ h
    exact good x y ((mem_edges o x y).mp h)

/-- A component needs a vertex with at most one link to a named
individual. A label absent from the attachment list is itself such
a vertex. In particular the bound also covers isolated vertices. -/
def attachments (o : Ontology) : Bool :=
  (names o).all fun x => (Mapping.Reach.vertices (edges o) x).any (bound o)

theorem attachments_iff (o : Ontology) :
    attachments o = true ↔ Anon.NamedBound (ontologyId o.written).axioms := by
  simp only [attachments,List.all_eq_true,List.any_eq_true,
    visits _ (mem_edges o),bound_iff]
  constructor
  · intro good x
    by_cases h : x ∈ names o
    · exact good x h
    · exact ⟨x,.refl,fun _ _ a _ => (h (attached_mem o a)).elim⟩
  · exact fun good x _ => good x

def check (o : Ontology) : Bool :=
  AnonymousPositions.check o && forest o && unique o && attachments o

theorem check_iff (o : Ontology) :
    check o = true ↔ Anonymous (ontologyId o.written).axioms := by
  simp only [check,Bool.and_eq_true,AnonymousPositions.check_iff,forest_iff,
    unique_iff,attachments_iff,Anonymous,and_assoc]

theorem check_congr {o t : Ontology}
    (same : (ontologyId o.written).axioms = (ontologyId t.written).axioms) :
    check o = check t := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff,check_iff,same]

#print axioms forest_iff
#print axioms attachments_iff
#print axioms check_iff
#print axioms check_congr
end L4Factoidal.OWL.AnonymousCheck
