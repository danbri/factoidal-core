/-
Positive and negative controls for interpretation transport.
No model constructed here fixes the external meanings of XSD.
-/
import L4Factoidal.OWL.RdfBased.AliasExample
import L4Factoidal.OWL.RdfBased.AliasReduction

namespace L4Factoidal.OWL.RdfBased.AliasExample.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck

private def x : WfIri := ⟨"http://www.w3.org/example#x",rfl⟩
private def y : WfIri := ⟨"urn:y",rfl⟩
private def rel : WfIri := ⟨"urn:p",rfl⟩
private def premise : List Triple := [⟨.iri x,rdfType,.iri owlClass⟩]
private def goal : List Triple := [⟨.bnode "cell",rdfFirst,.iri x⟩]

-- Sharing an authority with RDF or OWL gives no special meaning to x.
#guard !Rename.keep x
#guard Rename.keep rdfType && Rename.keep RDFS.rdfsResource
#guard Rename.keep owlClass && Rename.keep xsdString
#guard check premise
#guard check []
#guard !check [⟨.iri owlThing,rdfType,.iri owlNothing⟩]
#guard !check [⟨.iri ⟨"urn:with space",rfl⟩,rdfType,.iri owlClass⟩]
#guard counter premise goal
#guard !counter premise []
#guard !counter premise premise
#guard !counter premise [⟨.bnode "cell",rdfFirst,.literal (Literal.string "s")⟩]

-- A relation and both of its endpoints have to be interpreted jointly.
-- A fresh property can denote identity, and different IRIs may coincide.
private def edge : Triple := ⟨.iri x,rel,.iri y⟩
private def symmetric : Triple := ⟨.iri rel,rdfType,.iri owlSymmetricProperty⟩
#guard check [edge,symmetric]
#guard check [symmetric,edge,edge]
#guard !check [edge,⟨.iri rel,rdfType,.iri owlDatatypeProperty⟩]

-- Uniform examples across both RDF readings and either tuple option.
theorem witness (r : Reading) (multiple : Bool) :
    Rdf2004.Consistent (spec r) multiple (· = graph2004 premise (by decide)) :=
  consistent r multiple (xs := premise) (by decide) (by decide +kernel)

theorem counterexample (r : Reading) (multiple : Bool) :
    ¬ Rdf2004.Entails (spec r) multiple (· = graph2004 premise (by decide))
      (· = graph2004 goal (by decide)) :=
  nonentailment r multiple (xs := premise) (ys := goal)
    (by decide) (by decide) (by decide +kernel)

/-- Allow arbitrary meanings of the standard names. This time the
document must be valid for the given syntax and a model must exist. -/
theorem relative {A : Type} {D : Rdf2004.Specification A}
    (only : ∀ u d, D.map u = some d → u ∈ VocabularyTables.datatypeNames)
    (multiple : Bool) (ok : (graph2004 premise (by decide)).Valid D.syntaxRules) :
    (¬ Rdf2004.Entails D multiple (· = graph2004 premise (by decide))
      (· = graph2004 goal (by decide))) ↔ Rdf2004.Consistent D multiple (fun _ => False) := by
  have hit : (AliasSearch.find premise).isSome = true := by decide +kernel
  obtain ⟨plan,found⟩ := Option.isSome_iff_exists.mp hit
  exact AliasReduction.nonentailment_iff only multiple (xs := premise) (ys := goal)
    (by decide) (by decide) ok (by decide +kernel) found

#print axioms relative
#print axioms witness
#print axioms counterexample
end L4Factoidal.OWL.RdfBased.AliasExample.Tests
