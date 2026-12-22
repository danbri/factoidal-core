/-
OWL 2 Conformance (2012), §3.1.2 and OWL 2 RDF-Based Semantics,
Definitions 4.4–4.5.
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Semantic_Tests
https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/

A correct Boolean answer alone does not establish the conditions
on an entailment test. Fix one datatype map and one interpretation
mode throughout. Different graphs can use their own blank nodes.
-/
import L4Factoidal.OWL.ConformanceSpec
import L4Factoidal.OWL.RdfBased.Rdf2004

namespace L4Factoidal.OWL.RdfBased.Rdf2004
open L4Factoidal.RDF Spec2004 Conformance

variable {A : Type} {D : Specification A} {multiple : Bool} {gs hs : Collection}

/-- Inputs have already been selected and interpreted as collections
of RDF graphs. Consistency testing observes only the premise. -/
def ValidReading (D : Specification A) (multiple : Bool)
    (t : Task) (gs hs : Collection) : Prop :=
  t.valid (Consistent D multiple gs) (Consistent D multiple hs) (Entails D multiple gs hs)

/-- The same model that establishes consistency of the premise
also establishes consistency of its consequences. -/
theorem valid_positive_iff :
    ValidReading D multiple .positive gs hs ↔
    Entails D multiple gs hs ∧ Consistent D multiple gs :=
  ⟨fun h => ⟨h.2.2,h.1⟩,fun ⟨ent,sat⟩ => ⟨sat,ent.preserves sat,ent⟩⟩

/-- A countermodel establishes premise consistency. It says nothing
about the existence of a model of the conclusion. -/
theorem valid_negative_iff :
    ValidReading D multiple .negative gs hs ↔
    (¬ Entails D multiple gs hs) ∧ Consistent D multiple hs := by
  constructor
  · exact fun h => ⟨h.2.2,h.2.1⟩
  · rintro ⟨counter,consistent⟩
    refine ⟨?_,consistent,counter⟩
    apply Classical.byContradiction
    intro absent
    exact counter (fun v i l p e sem sat => (absent ⟨v,i,l,p,e,sem,sat⟩).elim)

/-- If both ontologies have models, exactly one polarity is valid. -/
theorem valid_polarity (left : Consistent D multiple gs) (right : Consistent D multiple hs) :
    ValidReading D multiple .negative gs hs ↔ ¬ ValidReading D multiple .positive gs hs := by
  rw [valid_negative_iff,valid_positive_iff]
  simp [left,right]

#print axioms valid_positive_iff
#print axioms valid_negative_iff
#print axioms valid_polarity

end L4Factoidal.OWL.RdfBased.Rdf2004
