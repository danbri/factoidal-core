/-
Finite-presentation compatibility for the OWL semantic conditions.

OWL.RdfBased.Conditions contains the shared predicates, models and
set-based entailment. This module preserves the historical interface
for callers using finite RDF graphs.
-/
import L4Factoidal.OWL.RdfBased.Conditions
import L4Factoidal.RDF.Semantics

namespace L4Factoidal.OWL

open L4Factoidal.RDF

/-- The original finite pilot judgement factors through set membership. -/
def PilotEntails (g1 g2 : Graph) : Prop :=
  RdfBased.PilotEntails (.ofList g1) (.ofList g2)

theorem pilotEntails_iff (g h : Graph) :
    PilotEntails g h ↔ EntailsUnder OwlRlPilotConditions g h := Iff.rfl

/-- Enumeration order and duplicate edges cannot affect either side. -/
theorem pilotEntails_congr {g g' h h' : Graph}
    (left : ∀ t : Triple, t ∈ g ↔ t ∈ g') (right : ∀ t : Triple, t ∈ h ↔ t ∈ h') :
    PilotEntails g h ↔ PilotEntails g' h' := by
  unfold PilotEntails
  rw [GraphDen.ofList_eq_iff.mpr left, GraphDen.ofList_eq_iff.mpr right]

private theorem ofList_single (t : Triple) : GraphDen.ofList [t] = {t} :=
  GraphDen.ext fun u => by simp

theorem separating_rejects : ¬ Satisfies separatingInterp [unsatTriple] := by
  unfold Satisfies
  rw [ofList_single]
  exact RdfBased.separating_rejects

theorem pilot_not_everything : ¬ PilotEntails [] [unsatTriple] := by
  unfold PilotEntails
  rw [ofList_single, show GraphDen.ofList [] = ∅ from
    GraphDen.ext fun _ => by simp]
  exact RdfBased.pilot_not_everything

#print axioms pilotEntails_congr

end L4Factoidal.OWL
