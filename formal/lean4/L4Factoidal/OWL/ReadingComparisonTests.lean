import L4Factoidal.OWL.ReadingComparison
import L4Factoidal.OWL.DirectTestInputs

/-! Check which hypotheses each result needs. These are inputs after
parsing, independent of the W3C catalogue and the byte readers. -/
namespace L4Factoidal.OWL.ReadingComparison.Tests
open L4Factoidal.RDF Struct DS.Strings

#guard Conformance.Task.negative.goal == some .nonConclusion
#guard Conformance.Task.positive.goal == some .conclusion
#guard Conformance.Task.consistency.goal.isNone
#guard Conformance.Task.inconsistency.goal.isNone

private def p : WfIri := ⟨"urn:p",rfl⟩
private def q : WfIri := ⟨"urn:q",rfl⟩
private def c := ClassExpr.cls p
private def d := ClassExpr.cls q
private def a := Individual.named p
private def b := Individual.named q
private def data (l : WfLiteral) : Ontology := {axioms := [.dataPropertyAssertion [] q a l]}
private def pair : Ontology := {axioms := [.equivalentClasses [] [c,d]]}

#guard check pair pair == .sameAxioms
#guard check pair {axioms := [.equivalentClasses [] [d,c],.declaration [] .cls p]} == .sameLogical
#guard check {axioms := [.sameIndividual [] [a,b,.anon "z"]]}
    {axioms := [.sameIndividual [] [a,b],.sameIndividual [] [b,.anon "z"]]} == .sameChain
#guard check (data (Literal.string "value")) (data (plain "value")) == .sameStrings
#guard check (data (plain "value")) (data (plain "other")) == .unproved
#guard check {imports := [p]} {} == .unresolvedImports
#guard Result.countermodel.answer == some false
#guard Result.unproved.answer.isNone

-- A key, an asserted value and an unnamed filler with the same value
-- do not force the filler's class to be a subclass of the key class.
private def source : Ontology := { axioms := [
  .hasKey [] c [] [q], .classAssertion [] c a,
  .dataPropertyAssertion [] q a (Literal.string "v"),
  .classAssertion [] (.someValuesFrom (.prop p)
    (.intersection [d, .dataHasValue q (Literal.string "v")])) b] }
private def extra := Axiom.subClassOf [] d c
private def target := {source with axioms := extra :: source.axioms}

#guard check source target == .countermodel
#guard check target source == .countermodel
#guard check {source with imports := [p]} target == .unresolvedImports
#guard check target target == .sameAxioms

theorem distinct {V : Type} {D : DS.DatatypeMap V} (v : DS.Vocabulary D) :
    ¬ DS.Equivalent v source.written.axioms target.written.axioms :=
  fun h => SeparationWitness.sound v (xs := source.axioms) (ys := target.axioms)
    (by decide +kernel) h.1

#print axioms distinct
end L4Factoidal.OWL.ReadingComparison.Tests
