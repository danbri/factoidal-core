/-
Controls for conditional OWL 2 Direct Semantics XML literal clashes.
-/
import L4Factoidal.OWL.XmlLiteralCheck

namespace L4Factoidal.OWL.XmlLiteralCheckTests
open L4Factoidal.RDF Struct XmlLiteralCheck

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def a : Individual := .anon "urn:a"
private def b : Individual := .named ⟨"urn:a",rfl⟩
private def xml (t : String) : WfLiteral := ⟨⟨t,rdfXMLLiteral,none,none⟩,rfl⟩
private def edge := Axiom.dataPropertyAssertion [] p a
private def fn := Axiom.functionalDataProperty [] p
private def red := xml "<b>red</b>"
private def blue := xml "<b>blue</b>"
private def pair := [fn,edge red,edge blue]

#guard check pair
#guard check pair.reverse
#guard check (pair ++ pair)
#guard check [fn,edge red,edge (xml " <b>red</b>")]
#guard check [fn,edge red,edge (xml "<b>red<!--note--></b>")]
#guard check [fn,.dataPropertyAssertion [] p b red,.dataPropertyAssertion [] p b blue]
#guard !check [fn,edge red,edge red]
#guard !check [edge red,edge blue]
#guard !check [.functionalDataProperty [] q,edge red,edge blue]
#guard !check [fn,edge red,.dataPropertyAssertion [] q a blue]
#guard !check [fn,edge red,.dataPropertyAssertion [] p b blue]
#guard !check [fn,edge red,.dataPropertyAssertion [] p (.anon "other") blue]
#guard !check [fn,edge red,.negativeDataPropertyAssertion [] p a blue]
#guard !check [fn,edge red,edge (Literal.string "<b>blue</b>")]
#guard !check [fn,edge (Literal.string "<b>red</b>"),edge (Literal.string "<b>blue</b>")]

variable {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D)
    {syntaxRules : DS.XmlLiteral.Syntax} {other : V → Prop}

/-- Scoping either edge requires the full XML lexical-space predicate,
including the separate canonicalisation and namespace conditions. -/
example (law : DS.XmlLiteral.Laws syntaxRules other D) (t : String) :
    DS.Scope.axiom v (edge (xml t)) ↔ v.data p ∧ v.individuals a ∧ syntaxRules.lexical t := by
  change v.data p ∧ v.individuals a ∧ D.lexicalSpace rdfXMLLiteral t ↔ _
  rw [law.domain]

-- Even when the search finds two spellings, a rejected spelling
-- prevents discharging the scope premise of the soundness theorem.
#guard check [fn,edge red,edge (xml "<b>")]
example (t : String) (rejected : D.lexical rdfXMLLiteral t = none) :
    ¬ (∀ ax ∈ [fn,edge red,edge (xml t)], DS.Scope.axiom v ax) := by
  intro scope
  have accepted : v.data p ∧ v.individuals a ∧ D.lexicalSpace rdfXMLLiteral t :=
    scope (edge (xml t)) (by simp)
  obtain ⟨_,hit⟩ := accepted.2.2
  rw [rejected] at hit
  contradiction

example (scope : ∀ ax ∈ pair, DS.Scope.axiom v ax) (law : DS.XmlLiteral.Injective D) :
    ¬ DS.Satisfiable v (fun ax => ax ∈ pair) :=
  sound v scope law (by decide +kernel)

end L4Factoidal.OWL.XmlLiteralCheckTests
