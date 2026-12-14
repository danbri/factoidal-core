/-
Controls for OWL 2 Structural Specification §4.4 and Direct Semantics
Tables 3 and 4. These statements concern values in interpretations.
-/
import L4Factoidal.OWL.BooleanSemantics

namespace L4Factoidal.OWL.BooleanSemantics.Tests
open L4Factoidal.RDF DS

private def lit (s : String) : WfLiteral := ⟨⟨s, xsdBoolean, none, none⟩, rfl⟩

theorem four_forms :
    booleanMap.value (lit "true") = some true ∧ booleanMap.value (lit "1") = some true ∧
    booleanMap.value (lit "false") = some false ∧ booleanMap.value (lit "0") = some false :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem other_forms :
    booleanMap.value (lit "TRUE") = none ∧ booleanMap.value (lit "01") = none ∧
      booleanMap.value (lit " true ") = none :=
  ⟨rfl, rfl, rfl⟩

/-- Agreement on shared names is vacuous for the empty map, whereas
the Boolean theorems require actual support. -/
theorem absent : ¬ Agrees (DatatypeMap.empty Bool) id := fun h => h.name

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D} {e : Bool → V}
    (h : Agrees D e) (I : Interpretation v Obj Data)
include h

private theorem denotation (s : String) (b : Bool) (ok : lexical s = some b) :
    I.literal (lit s) = I.embed (e b) := by
  apply I.literal_of_value
  change D.lexical xsdBoolean s = some (e b)
  rw [h.lexical_eq, ok]
  rfl

theorem aliases :
    I.literal (lit "true") = I.literal (lit "1") ∧
    I.literal (lit "false") = I.literal (lit "0") ∧
    I.literal (lit "true") ≠ I.literal (lit "false") := by
  rw [denotation h I "true" true rfl, denotation h I "1" true rfl,
    denotation h I "false" false rfl, denotation h I "0" false rfl]
  exact ⟨rfl, rfl, fun eq => Bool.noConfusion (embed_injective h I eq)⟩

theorem top_and_bottom (x : Obj) :
    I.expr (.dataExactCard 2 topData (some (.datatype xsdBoolean))) x ∧
    ¬ I.expr (.dataExactCard 2 bottomData (some (.datatype xsdBoolean))) x :=
  ⟨(exact_two_iff h I).mpr (fun _ => I.topData _ _),
    fun hx => I.bottomData _ _ (exact_two h I hx false)⟩

/-- A premise with an ordinary data property really can be satisfied. -/
theorem possible (v : Vocabulary D) (i : Struct.Individual) :
    Satisfiable v (fun a => a = .classAssertion []
      (.dataExactCard 2 ⟨"urn:flag", rfl⟩ (some (.datatype xsdBoolean))) i) :=
  satisfiable h v (by decide) i []

#print axioms aliases
#print axioms top_and_bottom
#print axioms possible

end L4Factoidal.OWL.BooleanSemantics.Tests
