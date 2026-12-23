/-
OWL 2 Structural Specification §11.2, 27 October 2009.
https://www.w3.org/TR/2009/REC-owl2-syntax-20091027/#The_Restrictions_on_the_Axiom_Closure

Test the first edition's existential forest on an axiom closure
already standardised apart. All anonymous occurrences can supply a
root, including occurrences outside object property assertions.
-/
import L4Factoidal.OWL.AnonymousEditions
import L4Factoidal.OWL.AnonymousCheck
import L4Factoidal.OWL.MappingApartCheck

namespace L4Factoidal.OWL.Anonymous2009Check
open Struct Struct.Structural Struct.DL

private theorem positions_iff (o : Ontology) :
    o.axioms.all AnonymousPositions.body = true ↔
      ∀ a, image axiomId o.written.axioms a → Anon.AxiomPositions a := by
  rw [List.all_eq_true]
  constructor
  · rintro ok _ ⟨a,mem,rfl⟩
    exact (AnonymousPositions.body_iff a).mp (ok a mem)
  · exact fun ok a mem => (AnonymousPositions.body_iff a).mpr (ok _ ⟨a,mem,rfl⟩)

private def labels (o : Ontology) : List String :=
  (o.axioms.flatMap Mapping.Anonymous.labels).eraseDups

private theorem mem_labels (o : Ontology) (x : String) :
    x ∈ labels o ↔ Anon2009.vertices o.written.axioms x := by
  simp only [labels,List.mem_eraseDups,List.mem_flatMap,Mapping.Anonymous.mem_labels,
    Anon2009.vertices,Ontology.written]

/-- An empty forest needs no root. Otherwise the witness forest
may join different components of the asserted graph. -/
private def root (o : Ontology) : Bool :=
  let xs := labels o
  xs.isEmpty || xs.any (AnonymousEdges.bound o)

private theorem root_iff (o : Ontology) :
    root o = true ↔ ∀ x, Anon2009.vertices o.written.axioms x →
      ∃ y, Anon2009.vertices o.written.axioms y ∧
        Anon.AtMostOne (Anon.Attachment (image axiomId o.written.axioms) y) := by
  simp only [root,Bool.or_eq_true,List.isEmpty_iff,List.any_eq_true,
    mem_labels,AnonymousEdges.bound_iff]
  constructor
  · rintro (empty | hit) x used
    · have mem := (mem_labels o x).mpr used
      simp [empty] at mem
    · exact hit
  · intro ok
    cases h : labels o with
    | nil => exact .inl rfl
    | cons x xs => exact .inr (ok x ((mem_labels o x).mp (by rw [h]; exact List.mem_cons_self)))

def check (o : Ontology) : Bool :=
  o.axioms.all AnonymousPositions.body && AnonymousCheck.forest o &&
    AnonymousEdges.unique o && root o

theorem check_iff (o : Ontology) : check o = true ↔ Anonymous2009 o.written.axioms := by
  simp only [check,Bool.and_eq_true,positions_iff,AnonymousCheck.forest_iff,
    AnonymousEdges.unique_iff,root_iff,and_assoc,anonymous2009_iff,ontologyId]

theorem of_second {o : Ontology} (ok : AnonymousCheck.check o = true) : check o = true :=
  (check_iff o).mpr (Anonymous.first_edition ((AnonymousCheck.check_iff o).mp ok))

#print axioms check_iff
#print axioms of_second
end L4Factoidal.OWL.Anonymous2009Check
