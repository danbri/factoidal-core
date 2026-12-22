import L4Factoidal.OWL.FiniteWitnessSets

/-! Regression cases for the difference between satisfaction under a
fixed assignment and being a model of an OWL 2 ontology. -/
namespace L4Factoidal.OWL.Finite.Tests
open L4Factoidal.RDF Struct

private def a : WfIri := ⟨"urn:class:A",rfl⟩
private def p : WfIri := ⟨"urn:property:p",rfl⟩
private def i : WfIri := ⟨"urn:individual:i",rfl⟩
private def j : WfIri := ⟨"urn:individual:j",rfl⟩
private def m : Model 1 where
  classesAt c x := c == a && x == 0
  edges r x y := r == p && x == 0 && y == 1
  named name := if name == i then 0 else 1

private def member (s : Individual) : Axiom := .classAssertion [] (.cls a) s
private def outside (s : Individual) : Axiom := .classAssertion [] (.complement (.cls a)) s
private def premise := [member (.named i),outside (.named j)]
private def both := [member (.anon "b"),outside (.anon "b")]
private def independent := [member (.anon "b"),outside (.anon "c")]
private def edge := Axiom.objectPropertyAssertion [] (.prop p) (.named i) (.named j)

#guard m.accepts (edge :: premise)
#guard m.accepts (premise.reverse ++ premise)
#guard !m.accepts both
-- No assignment can meet both requirements, although each taken
-- separately has a witness. Checking only the default would get this wrong.
#guard m.counterexample 2 premise both
#guard m.counterexample 2 (premise ++ premise) (both.reverse ++ both)
#guard !m.counterexample 1 premise (both ++ both)
#guard !m.counterexample 4 premise (independent.reverse ++ independent)

/-- Rechecking the same proposal uses precisely the same budget. -/
theorem duplicate_control (bound : Nat) :
    m.counterexample bound (premise.reverse ++ premise) (both ++ both.reverse) =
      m.counterexample bound premise both :=
  m.counterexample_congr bound (by simp) (by simp)
#guard !m.counterexample 1 premise both
#guard !m.counterexample 2 premise [member (.anon "b")]
#guard !m.counterexample 2 premise [outside (.anon "b")]
#guard !m.counterexample 4 premise independent
#guard !m.counterexample 4 [member (.anon "b")] [outside (.anon "b")]
#guard !m.counterexample 4 both [member (.named j)]
#guard m.counterexample 1 premise [member (.named j)]
#guard m.counterexample 1 premise [.objectPropertyAssertion [] (.prop p) (.named j) (.named i)]
#guard !m.counterexample 4 [] []
#guard !m.counterexample 0 [] [member (.named j)]
#guard (assignments 1 ["b","c"]).length == 4

private def unsupported := Axiom.classAssertion []
  (.complement (.dataMinCard 2 p none)) (.named i)
#guard (m.eval unsupported).isNone
#guard !m.accepts [unsupported]
#guard !m.excludes 1 [unsupported]
#guard m.excludes 1 [unsupported,member (.named j)]

-- Built-in extensions ignore conflicting proposals. A data property
-- can have an empty extension even when one data value exists.
private def full : Model 1 where
  classesAt _ _ := true
  edges _ _ _ := true
  dataAt _ _ := true
#guard !full.accepts [.classAssertion [] (.cls DS.nothing) (.named i)]
#guard m.accepts [.classAssertion [] (.cls DS.thing) (.named j)]
#guard !full.accepts [.objectPropertyAssertion [] (.prop DS.bottomObject) (.named i) (.named j)]
#guard m.accepts [.objectPropertyAssertion [] (.prop DS.topObject) (.named j) (.named i)]
#guard m.accepts [.hasKey [] (.cls DS.thing) [.prop p] []]
#guard !full.accepts [.hasKey [] (.cls DS.thing) [.prop p] []]
#guard m.accepts [.hasKey [] (.cls DS.thing) [] [p]]
#guard !full.accepts [.hasKey [] (.cls DS.thing) [] [p]]
#guard full.accepts [.hasKey [] (.cls DS.thing) [] [DS.bottomData]]
#guard !m.accepts [.hasKey [] (.cls DS.thing) [] [DS.topData]]

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)

theorem consistency : DS.Satisfiable v (fun x => x ∈ premise) :=
  m.satisfiable v (by decide +kernel)

/-- Independent semantic control for the two-assignment test above. -/
theorem not_consequence :
    ¬ DS.Entails v (fun x => x ∈ premise) (fun x => x ∈ both) := by
  obtain ⟨O,W,I,model⟩ := consistency v
  intro entails
  obtain ⟨σ,h⟩ := entails O W I model
  have inside := h (member (.anon "b")) (by simp [both])
  have out := h (outside (.anon "b")) (by simp [both])
  rw [outside,DS.Interpretation.holds,DS.Interpretation.expr] at out
  exact out inside

#print axioms consistency
#print axioms not_consequence

end L4Factoidal.OWL.Finite.Tests
