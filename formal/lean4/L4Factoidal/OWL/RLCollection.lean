/-
OWL 2 Profiles, 11 December 2012, §4.3, LIST[?x, ?e1, ..., ?en].
https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules

The RDF graph is a set. The elements of one collection form a sequence.
Every cons step must have both edges, and the same reading must reach
rdf:nil. Branching may yield several witnesses. There is no requirement
that the graph has a unique reading, or that the cells are distinct.
-/
import L4Factoidal.RDF.GraphDenotation
import L4Factoidal.OWL.Vocabulary

namespace L4Factoidal.OWL.RL

open L4Factoidal.RDF

/-- The empty tail at rdf:nil ends a reading. In the rules requiring
nonempty LIST, selecting a member or requiring a cons excludes that tail. -/
inductive Collection (g : GraphDen) : Term → List Term → Prop where
  | nil : Collection g (.iri rdfNil) []
  | cons {node : Subject} {e tail : Term} {rest : List Term}
      (first : (⟨node, rdfFirst, e⟩ : Triple) ∈ g)
      (next : (⟨node, rdfRest, tail⟩ : Triple) ∈ g)
      (suffix : Collection g tail rest) :
      Collection g node.toTerm (e :: rest)

def Collection.Contains (g : GraphDen) (head item : Term) : Prop :=
  ∃ items, Collection g head items ∧ item ∈ items

theorem Collection.mono {g h : GraphDen} (sub : g ⊆ h) {head : Term} {items : List Term}
    (seq : Collection g head items) : Collection h head items := by
  induction seq with
  | nil => exact .nil
  | cons first next _ ih => exact .cons (sub first) (sub next) ih

end L4Factoidal.OWL.RL
