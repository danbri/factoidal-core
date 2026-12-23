/-
OWL 2 Direct Semantics (2012), §§2.2, 2.3.2 and 2.3.7–2.5.
https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/

The universal binary relation is symmetric, transitive and reflexive
on the same object domain. The vocabulary, datatype interpretation and
assignments of individuals can all be kept fixed.
-/
import L4Factoidal.OWL.DirectModels

namespace L4Factoidal.OWL.DS
open L4Factoidal.RDF Struct

variable {V Obj Data : Type} {D : DatatypeMap V} {v : Vocabulary D}
    (I : Interpretation v Obj Data)

/-- Add every pair to the extension of just one object property.
The built-in top property is allowed and already contains every pair. -/
def Interpretation.withUniversalProperty (p : WfIri) (nonbottom : p ≠ DS.bottomObject) :
    Interpretation v Obj Data :=
  { I with
    obj := fun q x y => I.obj q x y ∨ p = q
    topObject := fun x y => .inl (I.topObject x y)
    bottomObject := fun x y h => h.elim (I.bottomObject x y) nonbottom }

variable {p : WfIri} {O : Ontology} (nonbottom : p ≠ DS.bottomObject)
include I nonbottom

private theorem Interpretation.universal_characteristic {ch : ObjPropChar}
    (choice : ch = .symmetric ∨ ch = .transitive ∨ ch = .reflexive) :
    (I.withUniversalProperty p nonbottom).holds
      (.objectPropertyCharacteristic [] ch (.prop p)) := by
  have all (x y : Obj) : (I.withUniversalProperty p nonbottom).op (.prop p) x y := .inr rfl
  rcases choice with rfl | rfl | rfl
  · exact fun x y _ => all y x
  · exact fun x _ z _ _ => all x z
  · exact fun x => all x x

section
variable (members : ∀ a, O a → a = .declaration [] .objectProperty p ∨
      ∃ ch : ObjPropChar, (ch = .symmetric ∨ ch = .transitive ∨ ch = .reflexive) ∧
        a = .objectPropertyCharacteristic [] ch (.prop p))
include members

/-- Joint satisfaction.
Says: one modification of the given interpretation satisfies all the
specified characteristics together, including the case of all three.
Does not say: the modification preserves arbitrary axioms about p. -/
theorem Interpretation.universal_property_satisfies :
    (I.withUniversalProperty p nonbottom).Satisfies O := by
  intro a mem
  rcases members a mem with rfl | ⟨ch,choice,rfl⟩
  · exact True.intro
  · exact I.universal_characteristic nonbottom choice

/-- Consistency.
Says: these axioms have a joint Direct model whenever the vocabulary
already has an interpretation and p is distinct from the bottom property.
Does not say: the axioms meet the syntactic conditions of a DL profile. -/
theorem universal_property_satisfiable : Satisfiable v O :=
  ⟨Obj,Data,I.withUniversalProperty p nonbottom,
    Interpretation.satisfies_model _ (I.universal_property_satisfies nonbottom members)⟩
end

/-- Joint satisfaction with a chain.
Says: the same interpretation works when the transitivity condition
is expressed as inclusion of the two-step chain in the property.
Does not say: both forms belong to the same profile grammars. -/
theorem Interpretation.universal_property_satisfies_chain
    (members : ∀ a, O a → a = .declaration [] .objectProperty p ∨
      a = .objectPropertyCharacteristic [] .symmetric (.prop p) ∨
      a = .subObjectPropertyOf [] (.chain [.prop p, .prop p]) (.prop p) ∨
      a = .objectPropertyCharacteristic [] .reflexive (.prop p)) :
    (I.withUniversalProperty p nonbottom).Satisfies O := by
  intro a mem
  rcases members a mem with rfl | rfl | rfl | rfl
  · exact True.intro
  · exact I.universal_characteristic nonbottom (.inl rfl)
  · rw [← holds_transitive_iff]
    exact I.universal_characteristic nonbottom (.inr (.inl rfl))
  · exact I.universal_characteristic nonbottom (.inr (.inr rfl))

#print axioms Interpretation.universal_property_satisfies
#print axioms universal_property_satisfiable
#print axioms Interpretation.universal_property_satisfies_chain
end L4Factoidal.OWL.DS
