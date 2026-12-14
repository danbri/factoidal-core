/-
Structural Specification §2.1 and Direct Semantics §§2.3.7–2.5.
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

Axiom identity includes annotations and the recursive identity of
operands. Satisfaction and modelhood factor through sets of these
identities. Equality of structural identities is sufficient for equal
meaning. The converse fails even for a single class expression.
-/
import L4Factoidal.OWL.DirectModels
import L4Factoidal.OWL.DirectAxiomLaws

namespace L4Factoidal.OWL.DS
open Struct Structural

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
variable {P Q : Ontology}

namespace Interpretation
variable (I : Interpretation v Obj Data)

theorem satisfies_congr (h : SameElements axiomId P Q) :
    I.Satisfies P ↔ I.Satisfies Q := by
  constructor
  · intro hp b hb
    obtain ⟨a, ha, eq⟩ := h.2 b hb
    exact (I.holds_congr eq).mp (hp a ha)
  · intro hq a ha
    obtain ⟨b, hb, eq⟩ := h.1 a ha
    exact (I.holds_congr eq).mpr (hq b hb)

theorem model_congr (h : SameElements axiomId P Q) : I.Model P ↔ I.Model Q :=
  exists_congr fun σ => (I.reassign σ).satisfies_congr h

/-- The truth condition on a structural identity is independent of
the representative used to present it. -/
def holdsId (a : AxiomId) : Prop :=
  ∃ t, axiomId t = a ∧ I.holds t

theorem holdsId_iff (a : Axiom) : I.holdsId (axiomId a) ↔ I.holds a := by
  constructor
  · rintro ⟨b, eq, hb⟩
    exact (I.holds_congr eq).mp hb
  · exact fun ha => ⟨a, rfl, ha⟩

def modelIds (S : AxiomId → Prop) : Prop :=
  ∃ σ, ∀ a, S a → (I.reassign σ).holdsId a

theorem modelIds_image (O : Ontology) :
    I.modelIds (image axiomId O) ↔ I.Model O := by
  apply exists_congr
  intro σ
  constructor
  · intro h a ha
    exact ((I.reassign σ).holdsId_iff a).mp (h _ ⟨a, ha, rfl⟩)
  · rintro h _ ⟨a, ha, rfl⟩
    exact ((I.reassign σ).holdsId_iff a).mpr (h _ ha)

end Interpretation

theorem equivalent_of_structural (v : Vocabulary D) (h : SameElements axiomId P Q) :
    Equivalent v P Q :=
  ⟨fun _ _ I => (I.model_congr h).mp, fun _ _ I => (I.model_congr h).mpr⟩

/-- A replacement by a structurally equivalent set of axioms
preserves all consequences, also in the presence of anonymous names. -/
theorem entails_congr (v : Vocabulary D) {P' Q' : Ontology}
    (hp : SameElements axiomId P P') (hq : SameElements axiomId Q Q') :
    Entails v P Q ↔ Entails v P' Q' :=
  ⟨fun h o d I m => (I.model_congr hq).mp (h o d I ((I.model_congr hp).mpr m)),
   fun h o d I m => (I.model_congr hq).mpr (h o d I ((I.model_congr hp).mp m))⟩

#print axioms Interpretation.model_congr
#print axioms Interpretation.modelIds_image
#print axioms equivalent_of_structural
#print axioms entails_congr

end L4Factoidal.OWL.DS
