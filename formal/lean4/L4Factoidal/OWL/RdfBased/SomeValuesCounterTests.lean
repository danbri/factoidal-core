/-
WebOnt-someValuesFrom-002 from the OWL 2 test suite, RDF/XML reading.
The IRI of the individual in the non-conclusion ends in premises001#o.
The IRI in the premise ends in premises002#o. The two are distinct
spellings even though they could co-denote in other interpretations.
-/
import L4Factoidal.OWL.RdfBased.SomeValuesCounter

namespace L4Factoidal.OWL.RdfBased.SomeValuesCounter.Tests
open L4Factoidal.RDF Spec2004 RL SharedRestrictionCheck
open Model.Expanded (XmlPair)

private def r : WfIri := ⟨"http://www.w3.org/2002/03owlt/someValuesFrom/premises002#r",rfl⟩
private def p : WfIri := ⟨"http://www.w3.org/2002/03owlt/someValuesFrom/premises002#p",rfl⟩
private def c : WfIri := ⟨"http://www.w3.org/2002/03owlt/someValuesFrom/premises002#c",rfl⟩
private def i : WfIri := ⟨"http://www.w3.org/2002/03owlt/someValuesFrom/premises002#i",rfl⟩
private def source : WfIri := ⟨"http://www.w3.org/2002/03owlt/someValuesFrom/premises002#o",rfl⟩
private def other : WfIri := ⟨"http://www.w3.org/2002/03owlt/someValuesFrom/premises001#o",rfl⟩
private def typed (x u : WfIri) : Triple := ⟨.iri x,rdfType,.iri u⟩

private def facts (b : BNodeId) : List Triple :=
  [typed r owlClass,
   ⟨.iri r,rdfsSubClassOf,.bnode b⟩,
   ⟨.bnode b,rdfType,.iri owlRestriction⟩,
   ⟨.bnode b,owlOnProperty,.iri p⟩,
   ⟨.bnode b,owlSomeValuesFrom,.iri c⟩,
   typed p owlObjectProperty,
   typed c owlClass,
   typed i r,
   ⟨.iri i,p,.iri source⟩]

private def premise := facts "restriction"
private def goal := [typed other c]

#guard check premise goal
#guard check (facts "fresh") goal
#guard check (premise.reverse ++ premise) (goal.reverse ++ goal)
#guard check premise [typed ⟨"urn:other",rfl⟩ c]
#guard check premise [typed other c,typed c owlClass]
#guard check premise [typed other c,typed source c]

-- The particular model puts the source successor in the filler class.
-- It cannot witness non-entailment for this different goal.
#guard !check premise [typed source c]
#guard !check premise [typed i c]
#guard !check premise [typed other owlThing]
#guard !check premise [⟨.bnode "restriction",rdfType,.iri c⟩]
#guard !check (typed other c :: premise) goal
#guard !check (⟨.iri i,p,.iri other⟩ :: premise) goal
#guard !check (⟨.iri i,owlDifferentFrom,.iri source⟩ :: premise) goal
#guard !check (⟨.iri i,p,.literal (Literal.string "v")⟩ :: premise) goal
#guard !check (typed ⟨"urn:bad space",rfl⟩ c :: premise) goal
#guard !check premise [typed ⟨"urn:bad space",rfl⟩ c]
#guard !check premise (typed other owlNothing :: goal)
#guard !check [] goal
#guard !check premise []

/-- Invariance.
Says: ordering and duplication in either presentation leave the result unchanged.
Does not say: merging blank nodes preserves the result. -/
theorem presentation (xs ys : List Triple) :
    check (xs.reverse ++ xs) (ys.reverse ++ ys) = check xs ys :=
  check_congr (by simp) (by simp)

/-- Negative test under the joint datatype assumptions.
Says: the premise fails to entail this goal and the goal has its own model.
Does not say: the RDF/XML parser always recovers the intended statements. -/
theorem case002 {o : JointDatatypes.Options} (xml : XmlPair o)
    (tag : String → Prop) (reading : Reading) (multiple : Bool) :
    (¬ Rdf2004.Entails (JointDatatypes.rdf o AliasJoint.admitted tag reading) multiple
      (· = graph2004 premise (by decide +kernel)) (· = graph2004 goal (by decide +kernel))) ∧
    Rdf2004.Consistent (JointDatatypes.rdf o AliasJoint.admitted tag reading) multiple
      (· = graph2004 goal (by decide +kernel)) := by
  have ok : check premise goal = true := by decide +kernel
  exact ⟨nonentailment xml tag reading multiple (by decide +kernel) (by decide +kernel) ok,
    goal_consistent xml tag reading multiple (by decide +kernel) ok⟩

#print axioms presentation
#print axioms case002
end L4Factoidal.OWL.RdfBased.SomeValuesCounter.Tests
