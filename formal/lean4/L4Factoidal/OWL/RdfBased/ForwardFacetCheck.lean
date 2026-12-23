/-
A finite test for the consequence of the printed Table 5.7 guard
under the joint map. This test deliberately does no bounds arithmetic.
-/
import L4Factoidal.OWL.MappingForwardListsCheck
import L4Factoidal.OWL.RdfBased.ForwardFacetConsequences

namespace L4Factoidal.OWL.RdfBased.ForwardFacetCheck
open L4Factoidal.RDF Spec2004 Struct Mapping.ForwardLists Mapping.ForwardLists.Check
open VocabularyTables JointDatatypes

private def candidate : Row → Bool
  | .facets _ _ _ d fs => decide (fs ≠ [] ∧ d ∈ datatypeNames)
  | _ => false

def check (u : Ontology) : Bool := supported u && (rows u).any candidate

/-- Characterisation.
Says: The whole input must be supported and must contain a nonempty
restriction on a datatype in the joint map.
Does not say: Failure to find this pattern supplies a model. -/
theorem check_iff (u : Ontology) : check u = true ↔
    Scope u.written ∧ ∃ q c p d fs, Has u.written (.facets q c p d fs) ∧
      fs ≠ [] ∧ d ∈ datatypeNames := by
  simp only [check,Bool.and_eq_true,scope,List.any_eq_true,mem]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k,hk,hit⟩
    cases k <;> simp only [candidate,decide_eq_true_eq,Bool.false_eq_true] at hit
      <;> first | contradiction | exact ⟨_,_,_,_,_,hk,hit⟩
  · rintro ⟨_,_,_,_,_,hk,hit⟩
    exact ⟨_,hk,decide_eq_true hit⟩

theorem check_congr {u v : Ontology} (same : u.written = v.written) :
    check u = check v := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff,check_iff,same]

/-- Soundness.
Says: A successful check supplies a translation and refutes every
translation for the printed guard and this family of datatype maps.
Does not say: other readings or maps agree. -/
theorem sound (o : Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) {u : Ontology} (ok : check u = true) :
    (∃ g, Maps u.written g) ∧ ∀ g, Maps u.written g →
      ¬ Rdf2004.Consistent (rdf o iri tag r) multiple (· = g) := by
  obtain ⟨s,_,_,_,_,_,hit,ne,named⟩ := (check_iff u).mp ok
  exact ⟨exists_map (scope.mpr s),
    fun _ m => ForwardFacets.inconsistent o iri tag r multiple m hit ne named⟩

#print axioms check_iff
#print axioms check_congr
#print axioms sound
end L4Factoidal.OWL.RdfBased.ForwardFacetCheck
