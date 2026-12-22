/-
Scope, interpretation and presentation controls for the old rule
client. The general soundness theorem is independent of Toy.spec.
-/
import L4Factoidal.OWL.RdfBased.LegacyLimits
import L4Factoidal.OWL.RdfBased.LegacyTransfer

namespace L4Factoidal.OWL.RdfBased.Legacy.Tests
open L4Factoidal.RDF RL
open SharedRestrictionCheck (graph2004)

private def source : List Triple := [⟨.bnode "x",owlSameAs,.iri fresh⟩]
private def target : List Triple := [⟨.iri fresh,rdfType,.iri owlThing⟩]

-- Remove the last occurrence of the subject from the premise.
-- A totalised IRI denotation alone is insufficient.
example : check 1 [] target = false := by decide +kernel
example : check 0 source target = false := by decide +kernel
example : check 1 source target = true := by decide +kernel

theorem with_name {A : Type} (D : Rdf2004.Specification A) (multiple : Bool) :
    Rdf2004.Entails D multiple (· = graph2004 source (by decide))
      (· = graph2004 target (by decide)) :=
  entails D multiple (fuel := 1) (xs := source) (ys := target) (by decide +kernel) (by decide) (by decide)

-- The name is mandatory, its Table 5.3 typing is optional. The
-- portable checker must discard both direct and intermediate uses.
private def optionalType : Triple := ⟨.iri owlOnProperties, rdfType, .iri RDFS.rdfProperty⟩
private def optionalRange : Triple := ⟨.iri owlOnProperties, rdfsRange, .iri RDFS.rdfList⟩
#guard inScope [] optionalType
#guard rbAxioms.contains optionalType && rbAxioms.contains optionalRange
#guard !check 1 [] [optionalType]
#guard !check 2 [] [optionalRange]
#guard check 0 [optionalType] [optionalType]
#guard check 1 [] [⟨.iri owlOnProperty, rdfType, .iri RDFS.rdfProperty⟩]

-- Two disjoint datatype ranges cannot be inferred from IRI spelling
-- alone under an arbitrary reference. The earlier rule has that guard.
private def ranges : List Triple :=
  [⟨.bnode "p",rdfsRange,.iri xsdBoolean⟩,⟨.bnode "p",rdfsRange,.iri xsdInteger⟩,
   ⟨.bnode "q",rdfType,.iri RDFS.rdfProperty⟩]
private def sub : List Triple := [⟨.bnode "p",rdfsSubPropertyOf,.bnode "q"⟩]

#guard sub.all (fun t => decide (t ∈ rbConclusions ranges sub))
#guard !check 1 ranges sub
#guard check 0 (sub ++ ranges) sub
#guard !check 1 [⟨.iri fresh,rdfType,.literal litNni0⟩] target

example (xs ys : List Triple) (fuel : Nat) :
    check fuel (xs.reverse ++ xs) (ys ++ ys.reverse) = check fuel xs ys :=
  check_congr _ (fun _ => by simp) (fun _ => by simp)

#print axioms with_name
end L4Factoidal.OWL.RdfBased.Legacy.Tests
