/-
The structural axioms of New-Feature-ObjectPropertyChain-BJP-004.
These controls distinguish the two Direct consequences from the
hierarchy and EL range judgments. Parsing is checked separately.
-/
import L4Factoidal.OWL.DirectChainLaw
import L4Factoidal.OWL.GlobalChainTarget
import L4Factoidal.OWL.ProfileChains

namespace L4Factoidal.OWL.ChainTransitivityTests
open L4Factoidal.RDF Struct Struct.Structural

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def a : Individual := .named ⟨"urn:a",rfl⟩
private def b : Individual := .named ⟨"urn:b",rfl⟩
private def c : Individual := .named ⟨"urn:c",rfl⟩
private def rule := Axiom.subObjectPropertyOf [] (.chain [.prop p,.prop q]) (.prop p)
private def goal := Axiom.objectPropertyCharacteristic [] .transitive (.prop p)
private def fact := Axiom.objectPropertyAssertion [] (.prop q)
private def premise : DS.Ontology := fun t => t = rule ∨ t = fact a b ∨ t = fact b c
private def conclusion : DS.Ontology := (· = goal)

theorem both_editions {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D) :
    ¬ DS.Entails v premise conclusion ∧ ¬ DS.FirstEdition.Entails v premise conclusion := by
  have src : ∀ t, premise t → DS.DirectChainLaw.Source p q t := by
    rintro _ (rfl | rfl | rfl)
    · exact .chain
    · exact .fact
    · exact .fact
  have dst : ∀ t, conclusion t → DS.DirectChainLaw.Target p t := by
    rintro _ rfl
    exact .transitive
  have ruleIn : premise rule := .inl rfl
  have goalIn : conclusion goal := rfl
  have ne : p ≠ q := by decide
  exact ⟨fun h => ne ((DS.DirectChainLaw.second v src dst ruleIn goalIn
    (by decide) (by decide)).mp h), fun h => ne ((DS.DirectChainLaw.first v src dst
    ruleIn goalIn (by decide) (by decide)).mp h)⟩

private def ids := image axiomId premise
private def ann := images annotationId ([] : List Annotation)
private theorem member : ids (.subObjectPropertyOf ann [.prop p,.prop q] (.prop p)) :=
  ⟨rule,.inl rfl,rfl⟩

private theorem ids_iff (t : AxiomId) :
    ids t ↔ axiomId rule = t ∨ axiomId (fact a b) = t ∨ axiomId (fact b c) = t := by
  simp [ids,image,premise,or_and_right,exists_or]

private theorem no_step {x y} (s : DL.Step ids x y) : False := by
  induction s with
  | invert _ ih => exact ih
  | _ => simp [ids_iff,rule,fact,axiomId,subOperands] at *

/-- A q assertion is not a subproperty inclusion. The target is
non-simple even though this hierarchy passes regularity. -/
theorem hierarchy : DL.Regular ids ∧ ¬ DL.Simple ids (.prop p) := by
  refine ⟨?_,(DL.chain_super_not_simple member (.refl (.chain_target member))).1⟩
  have only : ∀ a ps r, ids (.subObjectPropertyOf a ps r) → 2 ≤ ps.length →
      ps = [.prop p,.prop q] ∧ r = .prop p := by
    rintro _ _ _ ⟨_,(rfl | rfl | rfl),eq⟩ _
    all_goals simp [rule,fact,axiomId,subOperands] at eq
    exact ⟨eq.2.1.symm,eq.2.2.symm⟩
  have same {x y} (h : DL.Reach ids x y) : x = y := by
    cases h with
    | refl => rfl
    | step _ edge => exact (no_step edge).elim
  apply (DL.recursive_regular_iff member only).mpr
  exact .inr (.inr ⟨fun h => (by decide : p ≠ q) (ObjPropExpr.prop.inj (same h)),
    fun h => by cases same h⟩)

theorem extra_inclusion {ax : AxiomId → Prop}
    (chain : ax (axiomId rule))
    (sub : ax (axiomId (.subObjectPropertyOf [] (.single (.prop p)) (.prop q)))) :
    ¬ DL.Regular ax := by
  change ax (.subObjectPropertyOf ann [.prop p,.prop q] (.prop p)) at chain
  exact fun ok => (DL.recursive_no_return chain (by decide) (by decide) ok).1
    (DL.Step.reach (.sub (anns := ann) sub))

theorem range_without_ranges : Profiles.EL.RangeRestriction premise := by
  rintro _ _ _ _ _ _ ⟨_,_,_,_,(bad | bad | bad),_⟩ <;> cases bad

#print axioms both_editions
#print axioms hierarchy
#print axioms extra_inclusion
#print axioms range_without_ranges
end L4Factoidal.OWL.ChainTransitivityTests
