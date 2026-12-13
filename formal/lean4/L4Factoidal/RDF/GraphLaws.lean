/-
Consequences of RDF 1.1 Semantics §§5.2, 8 on sets of triples.
These tests use no parser, finite graph operations or decision procedure.
-/
import L4Factoidal.RDF.Spec11

namespace L4Factoidal.RDF

namespace GraphDen

theorem subgraph_entails {g h : GraphDen} (sub : h ⊆ g) : g.SimpleEntailsMt h := by
  rintro i ⟨a, ha⟩
  exact ⟨a, fun t ht => ha t (sub ht)⟩

/-- A single assignment must work on both parts of a union. -/
theorem satisfies_union (i : Interp) (g h : GraphDen) :
    Satisfies i (g ∪ h) ↔ ∃ a, HoldsAll i a g ∧ HoldsAll i a h := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun t ht => ha t (.inl ht), fun t ht => ha t (.inr ht)⟩
  · rintro ⟨a, hg, hh⟩
    exact ⟨a, fun t ht => Or.elim ht (hg t) (hh t)⟩

/-- Reusing a blank node in one scope can prevent two satisfactions
from combining. This guards against giving each triple its own witness. -/
theorem shared_blank (p : WfIri) :
    ∃ (i : Interp) (g h : GraphDen), Satisfies i g ∧ Satisfies i h ∧ ¬ Satisfies i (g ∪ h) := by
  let i : Interp := {
    idom := Bool, idomWit := false, iIri := fun _ => false, iLit := fun _ => true,
    iTt := fun _ _ _ => false, iext := fun _ x y => x = y }
  let t : Triple := ⟨.bnode "x", p, .iri p⟩
  let u : Triple := ⟨.bnode "x", p, .literal (Literal.string "v")⟩
  refine ⟨i, {t}, {u}, ⟨fun _ => false, ?_⟩, ⟨fun _ => true, ?_⟩, ?_⟩
  · intro v hv
    rw [(mem_singleton v t).mp hv]
    rfl
  · intro v hv
    rw [(mem_singleton v u).mp hv]
    rfl
  · rintro ⟨a, ha⟩
    have f : a "x" = false := ha t (.inl rfl)
    have tr : a "x" = true := ha u (.inr rfl)
    exact Bool.false_ne_true (f.symm.trans tr)

#print axioms subgraph_entails
#print axioms satisfies_union
#print axioms shared_blank

end GraphDen

namespace Spec11
open L4Factoidal.RDFS

/-- The entire unbounded family of axiomatic triples
`rdf:_n rdf:type rdf:Property`, with n a positive decimal. -/
def memberAxioms : Graph11 :=
  ⟨⟨fun t => ∃ p, IsRdfMemberIri p ∧ t = ⟨.iri p, rdfType, .iri rdfProperty⟩⟩, by
    rintro t ⟨p, _, rfl⟩
    trivial⟩

theorem entails_members {D : DatatypeMap} (g : Graph11) : Entails D Rdf g memberAxioms := by
  intro i hi _
  refine ⟨fun _ => i.idomWit, ?_⟩
  rintro t ⟨p, hp, rfl⟩
  exact ⟨True.intro, hi.container p hp⟩

#print axioms entails_members

end Spec11
end L4Factoidal.RDF
