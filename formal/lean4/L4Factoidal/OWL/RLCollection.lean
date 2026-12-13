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

/-- OWL 2 Profiles, §4.3, Tables 4, 5 and 7. Two positions i < j.
Skipping a prefix chooses i, membership in the remaining suffix chooses
j. The values at i and j may coincide. -/
inductive Earlier {α : Type} (x y : α) : List α → Prop where
  | first {rest : List α} (later : y ∈ rest) : Earlier x y (x :: rest)
  | skip {z : α} {rest : List α} (tail : Earlier x y rest) : Earlier x y (z :: rest)

theorem Earlier.members {α : Type} {x y : α} {xs : List α} (h : Earlier x y xs) :
    x ∈ xs ∧ y ∈ xs := by
  induction h with
  | first hy => exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy⟩
  | skip _ ih => exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

theorem Earlier.map {α β : Type} {x y : α} {xs : List α} (f : α → β)
    (h : Earlier x y xs) : Earlier (f x) (f y) (xs.map f) := by
  induction h with
  | first hy => exact .first (List.mem_map_of_mem hy)
  | skip _ ih => exact .skip ih

theorem earlier_iff {α : Type} (x y : α) (xs : List α) :
    Earlier x y xs ↔ ∃ pre mid post : List α, xs = pre ++ x :: (mid ++ y :: post) := by
  constructor
  · intro h
    induction h with
    | first hy =>
      obtain ⟨mid, post, eq⟩ := List.append_of_mem hy
      exact ⟨[], mid, post, by rw [eq]; rfl⟩
    | @skip z _ _ ih =>
      obtain ⟨pre, mid, post, rfl⟩ := ih
      exact ⟨z :: pre, mid, post, rfl⟩
  · rintro ⟨pre, mid, post, rfl⟩
    induction pre with
    | nil => exact .first (by simp)
    | cons _ _ ih => exact .skip ih

def Collection.Positions (g : GraphDen) (head x y : Term) : Prop :=
  ∃ items, Collection g head items ∧ Earlier x y items

#print axioms earlier_iff

end L4Factoidal.OWL.RL
