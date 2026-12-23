/-
OWL 2 RDF-Based Semantics (2012) §5, Tables 5.4–5.5 and 5.8–5.10.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Here rdf:rest denotes rdf:type. No type edge reaches rdf:nil, so
the only sequence is empty. The empty case still imposes an iff
condition on owl:oneOf, which agrees with union on that sequence.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenListTables
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumTables

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
open L4Factoidal.RDF RL

variable {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)
local notation "I" => MinimumRole.interp n lit
local notation "J" => interp n lit

/-- Soundness.
Says: this choice of the rest relation admits only the empty sequence.
Does not say: open RDF collections preclude sequences in every model. -/
theorem only_nil {s : U M} {xs : List (U M)} (read : SeqIs J s xs) :
    s = nil ∧ xs = [] := by
  induction xs generalizing s with
  | nil => exact ⟨read,rfl⟩
  | cons x xs ih =>
    obtain ⟨t,_,edge,tail⟩ := read
    obtain ⟨rfl,_⟩ := ih tail
    exact (OpenList.no_rest_nil lit s edge).elim

theorem sequence {s : U M} {xs : List (U M)} (read : SeqIs J s xs) : SeqIs I s xs := by
  obtain ⟨rfl,rfl⟩ := only_nil n lit read
  exact rfl

theorem boolean : BooleanTables J := by
  have h := MinimumRole.boolean n lit
  exact {
    intersectionOf z s cs read := h.intersectionOf z s cs (sequence n lit read)
    datatypeIntersection _ _ _ read ne := (ne (only_nil n lit read).2).elim
    unionOf z s cs read := h.unionOf z s cs (sequence n lit read)
    datatypeUnion _ _ _ read ne := (ne (only_nil n lit read).2).elim
    complementOf := h.complementOf
    datatypeComplementOf z d edge := (no_link lit z d edge).elim
    oneOf z s xs read := by
      obtain ⟨rfl,rfl⟩ := only_nil n lit read
      have union := h.unionOf z nil [] rfl
      simp at union ⊢
      exact union
    datatypeOneOf _ _ _ read ne := (ne (only_nil n lit read).2).elim
  }

theorem relations : RelationTables J := by
  have h := MinimumRole.relations n lit
  exact {
    subClassOf := h.subClassOf
    subPropertyOf := h.subPropertyOf
    domain := h.domain
    range := h.range
    sameAs := h.sameAs
    differentFrom := h.differentFrom
    equivalentClass := h.equivalentClass
    disjointWith := h.disjointWith
    equivalentProperty := h.equivalentProperty
    propertyDisjointWith := h.propertyDisjointWith
    disjointUnionOf z s cs read := h.disjointUnionOf z s cs (sequence n lit read)
    allDifferent s xs read := h.allDifferent s xs (sequence n lit read)
    distinctMembers s xs read := h.distinctMembers s xs (sequence n lit read)
    allDisjointClasses s xs read := h.allDisjointClasses s xs (sequence n lit read)
    allDisjointProperties s xs read := h.allDisjointProperties s xs (sequence n lit read)
  }

#print axioms only_nil
#print axioms sequence
#print axioms boolean
#print axioms relations
end L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
