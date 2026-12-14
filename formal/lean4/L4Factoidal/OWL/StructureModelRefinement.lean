/-
The finite document boundary for Structural Specification §2.1 and
Direct Semantics §§2.3.7–2.4. These results concern local axiom sets.
Import resolution and anonymous scoping are separate.
-/
import L4Factoidal.OWL.StructureEquivalenceRefinement
import L4Factoidal.OWL.DirectOntologyLaws

namespace L4Factoidal.OWL.Struct.Ontology
open DS

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}

theorem model_local (o : Struct.Ontology) (I : Interpretation v Obj Data) :
    I.modelIds o.structural.axioms ↔ I.Model o.written.axioms :=
  I.modelIds_image _

theorem equivalent_local {x y : Struct.Ontology} (v : Vocabulary D)
    (h : x.structural.axioms = y.structural.axioms) :
    DS.Equivalent v x.written.axioms y.written.axioms := by
  have same (o d : Type) (I : Interpretation v o d) :
      I.Model x.written.axioms ↔ I.Model y.written.axioms := by
    rw [← x.model_local I, ← y.model_local I, h]
  exact ⟨fun o d I => (same o d I).mp, fun o d I => (same o d I).mpr⟩

#print axioms model_local
#print axioms equivalent_local
end L4Factoidal.OWL.Struct.Ontology
