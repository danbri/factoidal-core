/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4, 5.8 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Two distinct restrictions may select the same property. This witness
removes the inverse functionality of property 15. The unchanged type
profile at point 63 still witnesses every old failure of a class
comparison. The only lost membership cannot introduce a new failure.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.Bounds

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed

variable {M : Family} {x y : U M}

def classify (x y : U M) := typ x y ∧ ¬ (tag x = 15 ∧ tag y = 35)

def contains (k : Kind) (x : U M) := member k x ∧ ¬ (tag x = 15 ∧ cc k = 35)

/-- Model equation.
Says: membership in each old class uses exactly its corrected extension.
Does not say: these classes exhaust the expanded domain. -/
theorem classOf (k : Kind) (x : U M) : classify x (cls k) ↔ contains k x :=
  and_congr (type_cls k x) Iff.rfl

/-- Invariance.
Says: only the inverse functional property class can lose members.
Does not say: all properties retain their characteristics. -/
theorem unchanged {x y : U M} (h : tag y ≠ 35) : classify x y ↔ typ x y :=
  and_iff_left (fun e => h e.2)

/-- Invariance.
Says: only the property at point 15 can lose a type.
Does not say: the property extension stays fixed. -/
theorem preserved {x y : U M} (h : tag x ≠ 15) : classify x y ↔ typ x y :=
  and_iff_left (fun e => h e.1)

#print axioms classOf
#print axioms unchanged
#print axioms preserved

end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
