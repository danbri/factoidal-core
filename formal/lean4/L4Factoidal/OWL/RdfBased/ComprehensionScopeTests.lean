/-
Separate the normative conditions, a selected extra hypothesis and
the inconsistent pair of informative assumptions. The example map
here is a logical control only and supplies no catalogue credit.
-/
import L4Factoidal.OWL.RdfBased.ComprehensionScope
import L4Factoidal.OWL.RdfBased.ComprehensionTests
import L4Factoidal.OWL.RdfBased.ImpossibleBodies

namespace L4Factoidal.OWL.RdfBased.Comprehension.ScopeTests
open L4Factoidal.RDF RL Spec2004 Model SharedRestrictionCheck

def twoTables : Assumptions := fun c => c = .booleans ∨ c = .restrictions

theorem empty_control (r : Reading) (multiple : Bool) :
    ConsistentWith (fun _ => False) (Toy.spec Toy.absolute r) multiple (fun _ => False) ∧
    ¬ ConsistentWith twoTables (Toy.spec Toy.absolute r) multiple (fun _ => False) :=
  ⟨consistent_without.mpr (Toy.empty_consistent r multiple),no_model (.inl rfl) (.inr rfl)⟩

/-- Table 8.1 is enough to derive the singleton result. The second
conjunct exhibits a counterexample with no additional assumptions.
This does not assert consistency of the stronger assumptions. -/
theorem singleton_control (r : Reading) (multiple : Bool) :
    EntailsWith (· = .sequences) (Toy.spec Toy.absolute r) multiple
      (· = Tests.premise owlThing) (· = Tests.conclusion owlThing) ∧
    ¬ EntailsWith (fun _ => False) (Toy.spec Toy.absolute r) multiple
      (· = Tests.premise owlThing) (· = Tests.conclusion owlThing) := by
  refine ⟨?_,fun h => Tests.without_sequences r multiple (entails_without.mp h)⟩
  rintro v i l p e sem extra sat _ rfl
  exact Tests.singleton_graph sem (extra .sequences rfl) (sat _ rfl)

/-- Asserting the three edges explicitly has a normative consequence.
The object of owl:hasSelf is unrestricted in Table 5.6. -/
private def self : Triple := ⟨.bnode "r",owlHasSelf,.iri owlThing⟩
private def onP : Triple := ⟨.bnode "r",owlOnProperty,.iri rdfType⟩
private def comp : Triple := ⟨.bnode "c",owlComplementOf,.bnode "r"⟩
private def diagonal := [self,onP,comp]
private def clash := ResourceLaw.refuted ResourceLaw.conflicts

#guard clash diagonal
#guard clash (diagonal.reverse ++ diagonal)
#guard !clash [self,onP]
#guard !clash [self,comp]
#guard !clash [onP,comp]
#guard !clash [self,onP,⟨.bnode "r",owlComplementOf,.bnode "c"⟩]
#guard !clash [self,comp,⟨.bnode "r",owlOnProperty,.iri rdfFirst⟩]
#guard !clash [self,comp,⟨.bnode "other",owlOnProperty,.iri rdfType⟩]

theorem explicit_edges {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    ¬ Rdf2004.Consistent D multiple (· = graph2004 diagonal (by decide)) :=
  ResourceLaw.inconsistent D multiple (patterns := ResourceLaw.emptyRestrictions)
    (xs := diagonal) (by decide +kernel) (by decide)

#print axioms empty_control
#print axioms singleton_control
#print axioms explicit_edges
end L4Factoidal.OWL.RdfBased.Comprehension.ScopeTests
