/-
OWL 2 Mapping to RDF Graphs (2012), §2.1, Table 1, DatatypeRestriction.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/
OWL 2 RDF-Based Semantics (2012), §5, sequences and Table 5.7.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The enclosing mapping supplies fresh blank nodes. Each position uses a
list cell and a separate node bearing the facet and the typed literal.
Repetition of a facet or a literal does not merge positions.
-/
import L4Factoidal.RDF.Spec2004
import L4Factoidal.OWL.RdfBased.Conditions

namespace L4Factoidal.OWL.Mapping.FacetSequence
open L4Factoidal.RDF Spec2004

def head (cell : Nat → BNodeId) (fs : List (WfIri × Typed)) : Object :=
  match fs with
  | [] => .iri RL.rdfNil
  | _ :: _ => .bnode (cell 0)

/-- Table 1 emits first and rest without additional list type statements. -/
def edges (cell : Nat → BNodeId) (fs : List (WfIri × Typed)) : Graph2004 :=
  match fs with
  | [] => fun _ => False
  | a :: more => fun u =>
      u = ⟨.bnode (cell 0), RL.rdfFirst, .bnode (cell 1)⟩ ∨
      u = ⟨.bnode (cell 1), a.1, .typed a.2⟩ ∨
      u = ⟨.bnode (cell 0), RL.rdfRest, head (fun n => cell (n + 2)) more⟩ ∨
      edges (fun n => cell (n + 2)) more u

variable {i : Interp} {v : Vocabulary} {l : Assignment i}
    {f : BnodeAssignment i.idom} {cell : Nat → BNodeId} {fs : List (WfIri × Typed)}
    (ok : ∀ u, edges cell fs u → v.CoversStatement u ∧ Holds l f u)
include ok

/-- Position preservation.
Says: each semantic list member bears the corresponding facet edge
under the same assignment, in the order of the supplied positions.
Does not say: the datatype map admits the facet or its argument. -/
theorem realise_positions :
    ∃ ys, SeqIs i (l.object f (head cell fs)) ys ∧ ys.length = fs.length ∧
      ∀ y a, (y,a) ∈ ys.zip fs → v.iri a.1 ∧ v.typed a.2 ∧
        TypeOf i (i.iIri a.1) RDFS.rdfProperty ∧ i.iext (i.iIri a.1) y (l.typed a.2) := by
  induction fs generalizing cell with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons a more ih =>
    have first := ok _ (.inl rfl)
    have facet := ok _ (.inr (.inl rfl))
    have rest := ok _ (.inr (.inr (.inl rfl)))
    obtain ⟨ys,seq,len,positions⟩ := ih (cell := fun n => cell (n + 2))
      (fun u h => ok u (.inr (.inr (.inr h))))
    refine ⟨f (cell 1) :: ys, ⟨_,first.2.2,rest.2.2,seq⟩, congrArg Nat.succ len, ?_⟩
    intro y b mem
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      exact ⟨facet.1.2.1,facet.1.2.2,facet.2⟩
    · exact positions y b later

/-- Sequence existence.
Says: truth of the emitted statements supplies a sequence of the same length.
Does not say: this sequence exhausts all readings of the head. -/
theorem realise :
    ∃ ys, SeqIs i (l.object f (head cell fs)) ys ∧ ys.length = fs.length := by
  obtain ⟨ys,seq,len,_⟩ := realise_positions ok
  exact ⟨ys,seq,len⟩

#print axioms realise_positions
#print axioms realise
end L4Factoidal.OWL.Mapping.FacetSequence
