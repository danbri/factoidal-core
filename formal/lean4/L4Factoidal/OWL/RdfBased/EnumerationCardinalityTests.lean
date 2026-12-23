/-
Regressions for counting semantic resources, including empty and
non-injective list readings in arbitrarily large domains.
-/
import L4Factoidal.OWL.RdfBased.EnumerationCardinality

namespace L4Factoidal.OWL.RdfBased.EnumerationCardinalityTests
open L4Factoidal.RDF RL RestrictionTables EnumerationCardinality

variable {i : RDF.Interp} (b : BooleanTables i) {s c a d : i.idom}
  (edge : i.iext (i.iIri owlOneOf) c s)
include b edge

theorem empty (read : SeqIs i s []) :
    Bound.exactly.holds 0 (fun x => icext i x c) :=
  (size b read edge).mpr List.nodup_nil

theorem pair (read : SeqIs i s [a,d]) :
    Bound.exactly.holds 2 (fun x => icext i x c) ↔ a ≠ d := by
  simpa using size b read edge

theorem collapsed (read : SeqIs i s [a,d]) (same : a = d) :
    Bound.exactly.holds 1 (fun x => icext i x c) ∧
    ¬ Bound.exactly.holds 2 (fun x => icext i x c) := by
  refine ⟨?_,fun twice => (pair b edge read).mp twice same⟩
  have eq : ∀ x, icext i x c ↔ x ∈ [a] := by
    intro x
    rw [((b.oneOf _ _ _ read).mp edge).2 x,← same]
    simp
  exact (Direct.enumeration_size_iff eq).mpr (by simp)

theorem different_orders (r : RelationTables i) (read : SeqIs i s [a,d])
    (other : SeqIs i s [d,a]) (apart : a ≠ d) :
    ∃ z, icext i z (i.iIri owlAllDifferent) ∧ i.iext (i.iIri owlDistinctMembers) z s :=
  (allDifferent b r other edge (.inr rfl)).mp ((pair b edge read).mpr apart)

#print axioms empty
#print axioms pair
#print axioms collapsed
#print axioms different_orders
end L4Factoidal.OWL.RdfBased.EnumerationCardinalityTests
