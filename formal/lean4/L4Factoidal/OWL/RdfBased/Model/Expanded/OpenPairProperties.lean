/-
OWL 2 RDF-Based Semantics (2012), Tables 5.11–5.15.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

In this interpretation only the empty reading contributes property
chain and key conditions. The two negative assertion targets coincide
and every property is a data property. The assertion-property edge
still supplies the required typing evidence.
-/
import L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPairTables
import L4Factoidal.OWL.RdfBased.Model.Expanded.MinimumProperties

namespace L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
open L4Factoidal.RDF RL

variable {M : Family} (n : MaximumRole.Numbers M) (lit : WfLiteral → U M)

/-- Soundness.
Says: Every instance of Tables 5.11–5.15 holds for this interpretation,
including the witness clauses of both forms of negative assertion.
Does not say: Arbitrary RDF-based interpretations identify the targets
or admit only the empty sequence. -/
theorem properties : PropertyTables (interp n lit) := by
  have h := MinimumRole.properties n lit
  have assertion := (MinimumRole.vocabulary n lit false).properties.assertionProperty
  exact {
    chain q s ps read := by
      obtain ⟨rfl,rfl⟩ := only_nil n lit read
      exact h.chain q nil [] rfl
    inverse := h.inverse
    functional := h.functional
    inverseFunctional := h.inverseFunctional
    reflexive := h.reflexive
    irreflexive := h.irreflexive
    symmetric := h.symmetric
    asymmetric := h.asymmetric
    transitive := h.transitive
    hasKey c s ps read := h.hasKey c s ps (sequence n lit read)
    negativeIndividual := h.negativeIndividual
    negativeIndividualWitness := h.negativeIndividualWitness
    negativeValue z a p v hit :=
      ⟨(assertion.2 z p hit.2.1).2,h.negativeIndividual z a p v hit⟩
    negativeValueWitness a p v hp _ missing :=
      h.negativeIndividualWitness a p v hp missing
  }

#print axioms properties
end L4Factoidal.OWL.RdfBased.Model.Expanded.OpenPair
