/-
The finite relation used to check the class and property summaries.
The two coordinates have six bits each. Bits above index 4095 are
outside the relation.
-/
import Init

namespace L4Factoidal.OWL.RdfBased.Model

abbrev Point := Fin 64

def Rel (m : Nat) (x y : Point) : Prop :=
  m.testBit (x.val * 64 + y.val) = true

end L4Factoidal.OWL.RdfBased.Model
