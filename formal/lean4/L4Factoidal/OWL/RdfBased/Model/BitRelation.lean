/-
The finite relation used to check the class and property summaries.
The square is stored in row-major order. Its size is local to the
model certificate, independent of the OWL resource domain.
-/
import Init

namespace L4Factoidal.OWL.RdfBased.Model

/-- 46 fixed resources, nine value representatives, eleven further
property names and three representatives for assertion witnesses. -/
abbrev width : Nat := 69
abbrev area : Nat := width * width
-- Expose the numeral to omega when reasoning about point bounds.
abbrev Point := Fin 69

def Rel (m : Nat) (x y : Point) : Prop :=
  m.testBit (x.val * width + y.val) = true

end L4Factoidal.OWL.RdfBased.Model
