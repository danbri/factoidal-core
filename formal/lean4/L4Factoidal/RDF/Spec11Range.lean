/-
Refinement of the sufficient RDFS datatype range test to RDF 1.1
Semantics (25 February 2014), §§7–9. The target is the original graph
under the dated interpretation, without a closure or a search budget.
-/
import L4Factoidal.RDF.Spec11Finite
import L4Factoidal.RDF.EntailmentRdfsDatatypeClash

namespace L4Factoidal.RDF.Spec11
open L4Factoidal.RDFS

/-- The family classifier is sound for D when any value shared by
two classified spaces has the same family in both. The converse
would conflate the value spaces of integer and decimal. -/
def FamiliesRespectOverlap (D : DatatypeMap) : Prop :=
  ∀ s t v, valueFamily s ≠ none → valueFamily t ≠ none →
    InSpace D s v → InSpace D t v → valueFamily s = valueFamily t

/-- The datatype list passed to the detector can be any subset of the
datatypes recognised by D. Mandatory recognition of strings comes
from the RDF interpretation. No lexical test is assumed correct. -/
theorem rangeClash_unsat {D : DatatypeMap} {K : List WfIri} {xs : Graph} {ok : xs.isRdf11 = true}
    (families : FamiliesRespectOverlap D) (known : ∀ c ∈ K, D.recognises c)
    (detected : hasRangeDatatypeClash xs K = true)
    (i : DModel D) (hi : Rdfs i) : ¬ TrueIn i (Graph11.ofList xs ok) := by
  obtain ⟨decl, data, p, c, l, hd, hp, hs, ho, hc, ht, hdp, hdo, hl, hsrc, htgt, hne⟩ :=
    hasRangeDatatypeClash_witness detected
  have src : D.recognises l.val.datatype := by
    rcases hl with h | h
    · exact known _ h
    · rcases h with h | h
      · rw [h]; exact hi.lang
      · rw [h]; exact hi.string
  rintro ⟨σ, sat⟩
  have declSat := (sat decl hd).2
  obtain ⟨defined, dataSat⟩ := sat data ht
  simp only [TripleHolds, hp, hs, ho, hdp, hdo, denotSubject, denotTerm] at declSat dataSat
  rw [hdo] at defined
  obtain ⟨v, hv⟩ := defined src
  have dir := List.all_eq_true.mp ok data ht
  simp only [hdo, Term.isRdf11, Option.isNone_iff_eq_none] at dir
  have typ := hi.range _ _ _ _ declSat dataSat
  obtain ⟨u, hu, he⟩ := (hi.typing c (known c hc) (i.iLit l)).mp typ
  have eq := i.injective (he.trans (i.denotes l v src hv))
  subst u
  exact hne (families _ _ v hsrc htgt (D.mapsTo l v dir hv) hu)

#print axioms rangeClash_unsat

end L4Factoidal.RDF.Spec11
