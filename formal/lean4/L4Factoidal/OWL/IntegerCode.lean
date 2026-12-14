/-
Implementation helper. Recover an integer value even when the literal
has a different numeric datatype. No rounding or truncation is allowed.
-/
import L4Factoidal.OWL.NumericCode

namespace L4Factoidal.OWL.IntegerCode
open L4Factoidal.RDF DS.Numeric

def read (l : WfLiteral) : Option Int :=
  (readCode l).bind fun q => if q = (q.num : Rat) then some q.num else none

theorem sound {l : WfLiteral} {z : Int} (h : read l = some z) : code l = some ↑z := by
  obtain ⟨q, hq, hit⟩ := Option.bind_eq_some_iff.mp h
  rw [readCode_eq] at hq
  split at hit
  · cases hit
    exact hq.trans (congrArg some (by assumption))
  · contradiction

theorem complete {l : WfLiteral} {z : Int} (h : code l = some ↑z) : read l = some z := by
  simp [read, readCode_eq, h]

#print axioms sound
#print axioms complete

end L4Factoidal.OWL.IntegerCode
