/-
OWL 2 RDF-Based Semantics (2012), Definitions 4.4–4.5.
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

Apply the graph criterion at the joint datatype map. The two numeral
checks discharge the value hypotheses in every interpretation, including
those in which several class names have the same denotation.
-/
import L4Factoidal.OWL.RdfBased.OpposedUnion
import L4Factoidal.OWL.RdfBased.MaximumNumerals

namespace L4Factoidal.OWL.RdfBased.OpposedUnionInput
open L4Factoidal.RDF Spec2004 OpposedUnion

variable (o : JointDatatypes.Options) (iri : WfIri → Prop) (tag : String → Prop)
    (r : Reading) (multiple : Bool) (n : Labels) {g : Graph2004}
    {union left right : WfIri} (desc : Description g union left right)
    {m k : Nat} (low : MaximumNumerals.check desc.lower m = true)
    (high : MaximumNumerals.check desc.upper k = true) (excess : k < m)
local notation "D" => JointDatatypes.rdf o iri tag r

include low high excess

/-- Entailment criterion.
Says: on a graph with these statements and checked numerals, entailment
of the union graph is equivalent to existence of a sequence in each
premise model. The sequence may depend on the model.
Does not say: the graph is consistent or every model must be closed
under the sequence condition of informative Table 8.1. -/
theorem entails_iff :
    Rdf2004.Entails D multiple (· = g) (· = goal n union left right) ↔
    ∀ v (i : RDF.Interp) (l : Assignment i) p embed,
      Rdf2004.Interpretation D multiple v l p embed →
      Spec2004.Satisfies v l g → ∃ s, SeqIs i s [i.iIri left,i.iIri right] := by
  have criterion {v} {i : RDF.Interp} {l : Assignment i} {p embed}
      (sem : Rdf2004.Interpretation D multiple v l p embed) (sat : Spec2004.Satisfies v l g) :=
    source_iff sem n sat desc
      (MaximumNumerals.sound sem (sat.1 _ desc.min).2.2 low)
      (MaximumNumerals.sound sem (sat.1 _ desc.max).2.2 high) excess
  constructor
  · intro entails v i l p e sem sat
    exact (criterion sem sat).mp
      (entails v i l p e sem (by rintro _ rfl; exact sat) _ rfl)
  · rintro sequences v i l p e sem models _ rfl
    exact (criterion sem (models _ rfl)).mpr (sequences v i l p e sem (models _ rfl))

#print axioms entails_iff
end L4Factoidal.OWL.RdfBased.OpposedUnionInput
