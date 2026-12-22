/-
OWL 2 Mapping to RDF Graphs, second edition, §3, Table 3.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

These results concern one requested T(SEQ ...) main node in a graph.
They are independent of whether a mapping rule must use that node, of
the admissible member sorts in the rule, and of any whole-document
judgment. The graph can be infinite.
-/
import L4Factoidal.OWL.MappingSequence

namespace L4Factoidal.OWL.Mapping.ListFailure
open L4Factoidal.RDF

/-- No residual subgraph can supply a Table 3 pattern for this head. -/
def NoSequence (g : GraphDen) (head : Term) : Prop :=
  ∀ ⦃side : GraphDen⦄, side ⊆ g → ∀ members, ¬ Sequence head members side

variable {g : GraphDen} {head : Term} {c : Collection}

theorem noSequence_iff : NoSequence g head ↔ ¬ ∃ a, ListPattern g head a := by
  constructor
  · rintro fail ⟨⟨xs, ys⟩, p⟩
    obtain ⟨side, seq, sub⟩ := (sequence_iff ys).mpr ⟨xs, p⟩
    exact fail sub ys seq
  · rintro fail side sub ys ⟨cells, footprint⟩
    exact fail ⟨_, footprint.pattern.mono sub⟩

theorem NoSequence.not_family (absent : NoSequence g head) {heads : Term → Prop}
    (required : heads head) : ¬ ListFamily g heads :=
  fun family => noSequence_iff.mp absent (family.total head required)

/-- Every cell of a valid pattern starts a valid suffix. -/
theorem suffix (p : ListPattern g head c) {x : BNodeId} (hx : x ∈ c.cells) :
    ∃ tail, ListPattern g (.bnode x) tail := by
  induction p with
  | nil => exact (List.not_mem_nil hx).elim
  | cons f r p fresh ih =>
    rcases List.mem_cons.mp hx with rfl | mem
    · exact ⟨_, .cons f r p fresh⟩
    · exact ih mem

/-- Extending a possible tail preserves existence even if the new cell
already occurs in the tail. In that case its existing suffix avoids
repeating the cell. No repeated cell is admitted into a Table 3 match. -/
theorem prepend {x : BNodeId} {y z : Term}
    (first : ⟨.bnode x, rdfFirst, y⟩ ∈ g) (rest : ⟨.bnode x, rdfRest, z⟩ ∈ g)
    (tail : ∃ a, ListPattern g z a) : ∃ a, ListPattern g (.bnode x) a := by
  obtain ⟨a, p⟩ := tail
  by_cases hx : x ∈ a.cells
  · exact suffix p hx
  · exact ⟨_, .cons first rest p hx⟩

theorem iri_iff (i : WfIri) : NoSequence g (.iri i) ↔ i ≠ rdfNil := by
  rw [noSequence_iff]
  constructor
  · rintro fail rfl
    exact fail ⟨_, .nil⟩
  · rintro ne ⟨a, p⟩
    cases p
    exact ne rfl

/-- All possible continuations must fail. One malformed outgoing
rdf:rest edge does not suffice when there are alternatives. -/
theorem cell_iff (x : BNodeId) : NoSequence g (.bnode x) ↔
    ∀ y z, (⟨.bnode x, rdfFirst, y⟩ : Triple) ∈ g →
      (⟨.bnode x, rdfRest, z⟩ : Triple) ∈ g → NoSequence g z := by
  simp only [noSequence_iff]
  constructor
  · exact fun fail _ _ f r tail => fail (prepend f r tail)
  · rintro fail ⟨a, p⟩
    cases p with
    | cons f r more _ => exact fail _ _ f r ⟨_, more⟩

/-- A closed set contains rdf:nil and every cell which could precede
one of its members. This is a sufficient invariant for all possible
Table 3 heads, without the assumption of functional first/rest slots. -/
structure Closed (g : GraphDen) (S : Term → Prop) : Prop where
  nil : S (.iri rdfNil)
  step : ∀ x y z, (⟨.bnode x, rdfFirst, y⟩ : Triple) ∈ g →
    (⟨.bnode x, rdfRest, z⟩ : Triple) ∈ g → S z → S (.bnode x)

theorem Closed.contains {S : Term → Prop} (closed : Closed g S) (p : ListPattern g head c) :
    S head := by
  induction p with
  | nil => exact closed.nil
  | cons f r _ _ ih => exact closed.step _ _ _ f r ih

/-- Absence of any match is equivalent to exclusion by some such
closed set. For example a cycle with no exit cannot reach rdf:nil. -/
theorem noSequence_iff_closed : NoSequence g head ↔ ∃ S, Closed g S ∧ ¬ S head := by
  rw [noSequence_iff]
  exact ⟨fun fail => ⟨fun h => ∃ a, ListPattern g h a,
      ⟨⟨_, .nil⟩, fun _ _ _ f r => prepend f r⟩, fail⟩,
    fun ⟨_, closed, absent⟩ ⟨_, p⟩ => absent (closed.contains p)⟩

#print axioms noSequence_iff
#print axioms iri_iff
#print axioms cell_iff
#print axioms noSequence_iff_closed

end L4Factoidal.OWL.Mapping.ListFailure
