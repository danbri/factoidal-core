/-
OWL 2 RDF-Based Semantics (2012), Tables 5.11–5.15.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Only the empty sequence is a property list here. Each nonempty
reading contains rdf:nil, which is outside the property extension
in this interpretation. This rules out both chains and keys at
those heads without any assumption about the path or shared values.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonTables

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonRole
open L4Factoidal.RDF RL

variable {M : Family} (lit : WfLiteral → U M)
local notation "I" => ClassList.interp lit
local notation "J" => interp lit

private theorem transferProperties (h : PropertyTables I) : PropertyTables J where
  chain p s ps read := by
    obtain ⟨ys,old,_,_,same⟩ := sequences lit read
    rcases same with ⟨rfl,rfl⟩ | ⟨left,right⟩
    · exact h.chain p s [] old
    exact iff_of_false
      (fun e => ClassList.notPropertyNil lit (((h.chain p s ys old).mp e).2.1 _ left))
      (fun a => ClassList.notPropertyNil lit (a.2.1 _ right))
  inverse := h.inverse
  functional := h.functional
  inverseFunctional := h.inverseFunctional
  reflexive := h.reflexive
  irreflexive := h.irreflexive
  symmetric := h.symmetric
  asymmetric := h.asymmetric
  transitive := h.transitive
  hasKey c s ps read := by
    obtain ⟨ys,old,_,_,same⟩ := sequences lit read
    rcases same with ⟨rfl,rfl⟩ | ⟨left,right⟩
    · exact h.hasKey c s [] old
    exact iff_of_false
      (fun e => ClassList.notPropertyNil lit (((h.hasKey c s ys old).mp e).2.1 _ left))
      (fun a => ClassList.notPropertyNil lit (a.2.1 _ right))
  negativeIndividual := h.negativeIndividual
  negativeIndividualWitness := h.negativeIndividualWitness
  negativeValue := h.negativeValue
  negativeValueWitness := h.negativeValueWitness

theorem properties : PropertyTables J := transferProperties lit (ClassList.properties lit)

#print axioms properties
end L4Factoidal.OWL.RdfBased.Model.Expanded.SingletonRole
