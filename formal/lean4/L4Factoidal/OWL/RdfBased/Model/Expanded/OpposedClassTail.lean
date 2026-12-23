/-
OWL 2 RDF-Based Semantics (2012), Tables 5.4 and 5.9.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

The class list interpretation admits the empty class as the first
entry of a singleton and of a longer sequence. In the longer sequence
the next entry is the class of properties. A second empty class is
therefore impossible even when the two cells can be chosen freely.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpposedNames
import L4Factoidal.OWL.RdfBased.Model.Expanded.ClassListEdges

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
open L4Factoidal.RDF RL

variable {M : Family} (n : Numbers M) (lit : WfLiteral → U M)
local notation "J" => interp n lit

/-- Witness invariant.
Says: in this interpretation the entry immediately after the empty
class, when present, denotes the property class.
Does not say: all readings have a second entry. -/
theorem afterEmpty (x y z : U M)
    (head : (J).iext ((J).iIri rdfFirst) x (cls 5))
    (rest : (J).iext ((J).iIri rdfRest) x y)
    (tail : (J).iext ((J).iIri rdfFirst) y z) : z = cls 1 := by
  have cert : ∀ i : Point, (ClassList.contents i).head? = some (cc 5) →
      (ClassList.contents (ClassList.next i)).head? = none ∨
      (ClassList.contents (ClassList.next i)).head? = some (cc 1) := by decide +kernel
  have next := ((ClassList.rest lit x y).mp rest).2
  have entry := (ClassList.first lit y z).mp tail
  rw [next] at entry
  have hit := cert _ ((ClassList.first lit x _).mp head)
  rcases hit with absent | present
  · cases entry.symm.trans absent
  have eq : tag z = cc 1 := Option.some.inj (entry.symm.trans present)
  exact pin eq (by rw [eq]; decide)

/-- Countermodel condition.
Says: no two consecutive list entries can both denote the empty class
in this interpretation.
Does not say: lists in RDF have to contain distinct entries. -/
theorem noTail (x y : U M)
    (head : (J).iext ((J).iIri rdfFirst) x (cls 5))
    (rest : (J).iext ((J).iIri rdfRest) x y)
    (tail : (J).iext ((J).iIri rdfFirst) y (cls 5)) : False := by
  have eq := afterEmpty n lit x y _ head rest tail
  cases eq

#print axioms afterEmpty
#print axioms noTail
end L4Factoidal.OWL.RdfBased.Model.Expanded.Opposed
