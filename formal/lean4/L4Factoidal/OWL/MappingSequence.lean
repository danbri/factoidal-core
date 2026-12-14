/-
OWL 2 Mapping to RDF Graphs, Second Edition, §3, Table 3.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

An occurrence of T(SEQ ...) consumes precisely its first and rest
edges. Table 5 handles rdf:type rdf:List separately and earlier.
GraphLists checks the constraints across occurrences in the input.
-/
import L4Factoidal.OWL.MappingList

namespace L4Factoidal.OWL.Mapping
open L4Factoidal.RDF

def owlComplementOf : WfIri := ⟨"http://www.w3.org/2002/07/owl#complementOf", rfl⟩
def owlThing : WfIri := ⟨"http://www.w3.org/2002/07/owl#Thing", rfl⟩
def owlNothing : WfIri := ⟨"http://www.w3.org/2002/07/owl#Nothing", rfl⟩

/-- Fixing the blank-node bindings makes the footprint the least
graph supporting that pattern. Arbitrary extra triples cannot be
absorbed by a match, even if they have a list cell as subject. -/
structure ListFootprint (h : Term) (c : Collection) (g : GraphDen) : Prop where
  pattern : ListPattern g h c
  least : ∀ {s : GraphDen}, ListPattern s h c → g ⊆ s

/-- Rows using T(SEQ ...) constrain the head and the sequence of
values. The particular list cell names remain existential. -/
def Sequence (head : Term) (members : List Term) (footprint : GraphDen) : Prop :=
  ∃ cells, ListFootprint head ⟨cells, members⟩ footprint

theorem ListFootprint.nil : ListFootprint (.iri rdfNil) .empty ∅ :=
  ⟨.nil, fun _ _ t => False.elim t⟩

theorem Sequence.nil : Sequence (.iri rdfNil) [] ∅ := ⟨[], .nil⟩

variable {s g : GraphDen} {h : Term} {c : Collection}

theorem ListPattern.mono (p : ListPattern g h c) (sub : g ⊆ s) : ListPattern s h c := by
  induction p with
  | nil => exact .nil
  | cons f r _ fresh ih => exact .cons (sub f) (sub r) ih fresh

theorem ListPattern.head_eq (p : ListPattern g h c) :
    h = (c.cells.head?.map Term.bnode).getD (.iri rdfNil) := by
  cases p <;> rfl

theorem ListFootprint.cons (x : BNodeId) (y : Term) (tail : ListFootprint h c g)
    (fresh : x ∉ c.cells) :
    ListFootprint (.bnode x) (.cons x y c)
      ({⟨.bnode x, rdfFirst, y⟩} ∪ {⟨.bnode x, rdfRest, h⟩} ∪ g) := by
  constructor
  · exact .cons (.inl (.inl rfl)) (.inl (.inr rfl))
      (tail.pattern.mono fun _ e => .inr e) fresh
  · intro s p
    cases c
    cases p with
    | @cons _ _ next _ f r more _ =>
      have same : h = next := tail.pattern.head_eq.trans more.head_eq.symm
      cases same
      rintro t ((rfl | rfl) | ht)
      · exact f
      · exact r
      · exact tail.least more ht

theorem ListFootprint.unique (p : ListFootprint h c g) (q : ListFootprint h c s) :
    g = s :=
  GraphDen.ext fun _ => ⟨fun e => p.least q.pattern e, fun e => q.least p.pattern e⟩

theorem Sequence.singleton (x : BNodeId) (y : Term) :
    Sequence (.bnode x) [y]
      ({⟨.bnode x, rdfFirst, y⟩} ∪ {⟨.bnode x, rdfRest, .iri rdfNil⟩}) := by
  have one := ListFootprint.cons x y .nil (by simp [Collection.empty])
  rw [show ∀ g : GraphDen, g ∪ ∅ = g from fun _ => GraphDen.ext fun _ => by simp] at one
  exact ⟨[x], one⟩

theorem Sequence.empty_iff : Sequence h [] g ↔ h = .iri rdfNil ∧ g = ∅ := by
  constructor
  · rintro ⟨cells, f⟩
    have hh := f.pattern.head_eq
    have hc : cells.length = 0 := f.pattern.length
    cases List.eq_nil_of_length_eq_zero hc
    change h = .iri rdfNil at hh
    subst h
    exact ⟨rfl, f.unique .nil⟩
  · rintro ⟨rfl, rfl⟩
    exact .nil

/-- Every Table 3 pattern has such a least graph, even when the
ambient graph contains more triples on the same cells. -/
theorem ListPattern.footprint (p : ListPattern g h c) :
    ∃ side, ListFootprint h c side ∧ side ⊆ g := by
  induction p with
  | nil => exact ⟨_, .nil, fun _ e => False.elim e⟩
  | @cons x y next tail f r _ fresh ih =>
    obtain ⟨side, hs, sub⟩ := ih
    refine ⟨_, .cons x y hs fresh, ?_⟩
    rintro t ((rfl | rfl) | ht)
    · exact f
    · exact r
    · exact sub ht

theorem sequence_iff (ys : List Term) :
    (∃ side, Sequence h ys side ∧ side ⊆ g) ↔
      ∃ cells, ListPattern g h ⟨cells, ys⟩ := by
  constructor
  · rintro ⟨side, ⟨cells, f⟩, sub⟩
    exact ⟨cells, f.pattern.mono sub⟩
  · rintro ⟨cells, p⟩
    obtain ⟨side, f, sub⟩ := p.footprint
    exact ⟨side, ⟨cells, f⟩, sub⟩

#print axioms ListFootprint.cons
#print axioms ListFootprint.unique
#print axioms sequence_iff

end L4Factoidal.OWL.Mapping
