/-
OWL 2 Mapping to RDF Graphs (2012), §2, Table 1, T(SEQ ...).
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
OWL 2 RDF-Based Semantics (2012), §5, sequence expressions.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The elements are typed literals in the RDF 2004 abstract syntax.
The surrounding mapping supplies fresh blank nodes for the positions
starting at zero. Graphs are sets even when a literal occurs twice.
-/
import L4Factoidal.RDF.Spec2004
import L4Factoidal.OWL.RdfBased.Conditions

namespace L4Factoidal.OWL.Mapping.TypedSequence
open L4Factoidal.RDF Spec2004

/-- The empty sequence has rdf:nil as its main node. -/
def head (cell : Nat → BNodeId) (ts : List Typed) : Object :=
  match ts with
  | [] => .iri RL.rdfNil
  | _ :: _ => .bnode (cell 0)

/-- Each nonempty suffix contributes exactly the two Table 1 statements.
There is no additional rdf:type rdf:List statement in this production. -/
def edges (cell : Nat → BNodeId) (ts : List Typed) : Graph2004 :=
  match ts with
  | [] => fun _ => False
  | t :: more => fun u =>
      u = ⟨.bnode (cell 0), RL.rdfFirst, .typed t⟩ ∨
      u = ⟨.bnode (cell 0), RL.rdfRest, head (cell ∘ Nat.succ) more⟩ ∨
      edges (cell ∘ Nat.succ) more u

/-- Sequence realisation.
Says: one assignment satisfying the emitted statements gives a semantic
sequence in source order and covers every literal in the vocabulary.
Does not say: this sequence is the only reading of the head or that
different cells must denote different resources. -/
theorem realise {i : Interp} {v : Vocabulary} {l : Assignment i}
    {f : BnodeAssignment i.idom} {cell : Nat → BNodeId} {ts : List Typed}
    (ok : ∀ u, edges cell ts u → v.CoversStatement u ∧ Holds l f u) :
    SeqIs i (l.object f (head cell ts)) (ts.map l.typed) ∧ ∀ t ∈ ts, v.typed t := by
  induction ts generalizing cell with
  | nil => exact ⟨rfl, by simp⟩
  | cons t more ih =>
    have first := ok _ (.inl rfl)
    have rest := ok _ (.inr (.inl rfl))
    obtain ⟨tail, names⟩ := ih (cell := cell ∘ Nat.succ) (fun u h => ok u (.inr (.inr h)))
    refine ⟨⟨_, first.2.2, rest.2.2, tail⟩, ?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact first.1.2.2
    · exact names x later

#print axioms realise
end L4Factoidal.OWL.Mapping.TypedSequence
