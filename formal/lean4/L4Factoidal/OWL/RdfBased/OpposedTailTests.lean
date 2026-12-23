/-
A missing two-cell pattern depends on both entries and the join
between the two cells. Reuse a premise blank-node label in the
conclusion to exercise the independence of the two assignments.
-/
import L4Factoidal.OWL.RdfBased.OpposedTail

namespace L4Factoidal.OWL.RdfBased.OpposedTailCheck.Tests
open L4Factoidal.RDF RL

private def c : WfIri := ⟨"urn:example:empty",rfl⟩
private def p : WfIri := ⟨"urn:example:p",rfl⟩
private def num (s : String) : Term := .literal ⟨⟨s,xsdNonNegativeInteger,none,none⟩,rfl⟩

private def premise : List Triple :=
  [⟨.iri c,rdfsSubClassOf,.bnode "x"⟩,
   ⟨.iri c,rdfsSubClassOf,.bnode "y"⟩,
   ⟨.bnode "x",owlOnProperty,.iri p⟩,
   ⟨.bnode "x",owlMinCardinality,num "1"⟩,
   ⟨.bnode "y",owlOnProperty,.iri p⟩,
   ⟨.bnode "y",owlMaxCardinality,num "0"⟩]

private def first (name : String) (u : Term) : Triple := ⟨.bnode name,rdfFirst,u⟩
private def edge : Triple := ⟨.bnode "x",rdfRest,.bnode "y"⟩
private def two := [first "x" (.iri c),edge,first "y" (.iri c)]
private def rejectsGoal (ys : List Triple) : Bool := checkGraphs (.ofList premise) (.ofList ys)

#guard rejectsGoal two
#guard rejectsGoal (two.reverse ++ two)
#guard rejectsGoal [first "x" (.iri c),edge,first "y" (.iri owlNothing)]
#guard !rejectsGoal [first "x" (.iri c),first "y" (.iri c)]
#guard !rejectsGoal [first "x" (.iri c),edge,first "z" (.iri c)]
#guard !rejectsGoal [first "x" (.iri c),edge,first "y" (.iri owlThing)]
#guard !rejectsGoal [first "x" (.iri owlThing),edge,first "y" (.iri c)]
#guard !rejectsGoal [first "x" (.bnode "x"),edge,first "y" (.iri c)]
#guard !checkGraphs (.ofList []) (.ofList two)
#guard !OpposedConclusion.checkGraphs (.ofList premise) (.ofList two)

end L4Factoidal.OWL.RdfBased.OpposedTailCheck.Tests
