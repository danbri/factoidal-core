/-
Seven structural premises, including the two for which this
joint-map result disagrees with the expected consistency answer.
The proof concerns every mapped graph and makes no use of the label.
-/
import L4Factoidal.OWL.RdfBased.ForwardListDocument
import L4Factoidal.OWL.MappingForwardFacetInputs

namespace L4Factoidal.OWL.RdfBased.ForwardFacetCheck.Tests
open L4Factoidal.RDF Spec2004 Struct Mapping.ForwardLists JointDatatypes
open Mapping.ForwardData.Examples Mapping.ForwardFacetInputs
open DS.Numeric (minInclusive maxInclusive)

def inputs := [contradictingLists,contradictingDate,minMax,inconsistentDisjoint,
  patternDisjoint,consistentDate,consistentDisjoint]

private theorem checked : inputs.all (fun u => check u && Check.iris u) = true := by
  decide +kernel

/-- Refutation under the printed IP guard and the joint map.
Says: Each structural premise admits a translation. Every translation
meets the stated syntax condition and has no model at these settings.
Does not say: The outcome agrees with all seven catalogue expectations. -/
theorem refuted {u : Ontology} (h : u ∈ inputs) :
    (∃ g, Maps u.written g) ∧ ∀ (o : Options) (iri : WfIri → Prop) tag r multiple,
      (∀ i, Check.Required u.written i → isAbsoluteIri i.val = true → iri i) →
      ∀ g, Maps u.written g → g.Valid (rdf o iri tag r).syntaxRules ∧
        ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) := by
  obtain ⟨ok,guarded⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked u h)
  refine ⟨Check.exists_map (Bool.and_eq_true_iff.mp ok).1,?_⟩
  intro o iri tag r multiple accept g m
  exact ⟨Check.valid accept guarded m,(sound o iri tag r multiple ok).2 g m⟩

-- Relaxing the bounds and changing the property leave this particular
-- necessary condition unchanged. Changing the base to an unmapped name
-- removes the obstruction. This supplies no positive consistency result.
#guard check (bounds dp xsdInteger (integer "1") (integer "20"))
#guard check (bounds p xsdInteger (integer "1") (integer "20"))
#guard !check (bounds dp (ex "custom") (integer "18") (integer "10"))
#guard !check (disjoint dp2 xsdInteger [] [])
#guard !check { minMax with imports := [a] }
#guard !check { minMax with iri := some c }
#guard !check { minMax with axioms := .declaration [] .objectProperty p :: minMax.axioms }
#guard !check wrongRange

private def lo := (minInclusive,integer "1")
private def hi := (maxInclusive,integer "4")
private def withFacets := disjoint dp2 xsdInteger []
#guard Check.sameRows minMax { minMax with axioms := minMax.axioms.reverse ++ minMax.axioms }
#guard !Check.sameRows (withFacets [lo,hi]) (withFacets [hi,lo])
#guard !Check.sameRows (withFacets [lo,lo]) (withFacets [lo])
#guard !Check.iris (withFacets [lo,(ex "bad facet",integer "4")])
#guard !Check.iris (withFacets [lo,(maxInclusive,⟨⟨"4",ex "bad type",none,none⟩,rfl⟩)])

#print axioms checked
#print axioms refuted
end L4Factoidal.OWL.RdfBased.ForwardFacetCheck.Tests
