/-
OWL 2 Mapping to RDF Graphs, second edition, §3.2.5, Tables 16–18.
https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/

A sufficient test for the finite reader to finish the Tables 16–17
phase. Consuming the residual graph under Table 18 is a separate goal.
-/
import L4Factoidal.OWL.MappingAxioms

namespace L4Factoidal.OWL.Mapping.Match
open L4Factoidal.RDF

private def legacyPredicate (p : WfIri) : Bool :=
  [rdfFirst, rdfRest, owlOneOf, owlIntersectionOf, owlUnionOf, owlComplementOf].contains p

/-- Even a list edge could introduce a property assertion if its
predicate has a property assignment. Check both maps explicitly. -/
def legacyOnly (a : Assignments) (xs : List Triple) : Bool :=
  xs.all fun t => legacyPredicate t.p &&
    (a.OPE (.iri t.p)).isNone && (a.DPE (.iri t.p)).isNone

private theorem exclude16 {a : Assignments} {r : Axioms.Occurrence} {side : GraphDen}
    (row : Axioms.Table16 a r side) (legacy : legacyPredicate r.main.p = true)
    (op : a.OPE (.iri r.main.p) = none) (dp : a.DPE (.iri r.main.p) = none) : False := by
  rcases row with ⟨binary, _⟩ | compound
  · cases binary
    case annotationProperty h => cases h <;> exact Bool.false_ne_true legacy
    case objectPropertyAssertion h => nomatch h.symm.trans op
    case dataPropertyAssertion h _ => nomatch h.symm.trans dp
    all_goals exact Bool.false_ne_true legacy
  · cases compound <;> exact Bool.false_ne_true legacy

theorem legacyOnly_sound {a : Assignments} {xs : List Triple} (h : legacyOnly a xs = true) :
    ∀ m, ¬ Axioms.Matches a (.ofList xs) m := by
  intro m match16
  have kept := List.all_eq_true.mp h _ match16.removes.1
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at kept
  exact exclude16 match16.1 kept.1.1 kept.1.2 kept.2

theorem legacyOnly_congr {xs ys : List Triple} (same : GraphDen.ofList xs = .ofList ys)
    (a : Assignments) : legacyOnly a xs = legacyOnly a ys := by
  apply Bool.eq_iff_iff.mpr
  simp only [legacyOnly, List.all_eq_true, GraphDen.ofList_eq_iff.mp same]

#print axioms legacyOnly_sound
#print axioms legacyOnly_congr

end L4Factoidal.OWL.Mapping.Match
