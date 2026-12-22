/-
Checks for shared-value inference on projected RDF graphs. These are
sufficient tests. A failed check gives no decision about entailment.
-/
import L4Factoidal.OWL.RdfBased.SharedValueCheck

namespace L4Factoidal.OWL.RdfBased.SharedValueCheck.Tests
open L4Factoidal.RDF RL

private def x : Subject := .iri ⟨"urn:test:x",rfl⟩
private def y : Subject := .bnode "y"
private def p : WfIri := ⟨"urn:test:p",rfl⟩
private def q : WfIri := ⟨"urn:test:q",rfl⟩
private def c : WfIri := ⟨"urn:test:c",rfl⟩

private def goal : Triple := ⟨x,owlSameAs,y.toTerm⟩
private def different : Triple := ⟨x,owlDifferentFrom,y.toTerm⟩
private def header : Triple := ⟨.bnode "ontology",rdfType,.iri VocabularyTables.owlOntology⟩
private def values (s t : String) : List Triple :=
  [⟨x,p,.literal (Literal.string s)⟩,⟨y,p,.literal (Literal.string t)⟩]

private def inverse : Triple := ⟨.iri p,rdfType,.iri owlInverseFunctionalProperty⟩
private def sharedText := values "data" "data"

#guard consequence (inverse :: sharedText) [goal]
#guard !consequence (inverse :: values "data" "Data") [goal]
#guard !consequence (inverse :: sharedText) [goal,header]
#guard !consequence (inverse :: sharedText) []
#guard !consequence [inverse,goal] [goal]
#guard clash (different :: inverse :: sharedText)
#guard !clash (different :: sharedText)
-- A projected string outside the XML character repertoire cannot
-- justify identifying a typed and a plain occurrence.
#guard !consequence (inverse :: values "\x00" "\x00") [goal]

private def key (d : WfIri) : List Triple :=
  [⟨.iri d,owlHasKey,.bnode "head"⟩,⟨.bnode "head",rdfFirst,.iri p⟩]
private def tailLink : Triple := ⟨.bnode "head",rdfRest,.iri rdfNil⟩
private def cycle : Triple := ⟨.bnode "head",rdfRest,.bnode "head"⟩
private def top := key owlThing ++ sharedText

#guard consequence (header :: tailLink :: top) [goal,header]
#guard clash (different :: tailLink :: top)
#guard !consequence (cycle :: top) [goal]
#guard consequence (cycle :: tailLink :: top) [goal]

private def second := [Triple.mk (.bnode "head") rdfRest (.bnode "tail"),
  ⟨.bnode "tail",rdfFirst,.iri q⟩,⟨.bnode "tail",rdfRest,.iri rdfNil⟩]
private def pair := key c ++ second ++ sharedText ++
  [⟨x,rdfType,.iri c⟩,⟨x,q,.bnode "value"⟩,⟨y,q,.bnode "value"⟩]
private def member : Triple := ⟨y,rdfType,.iri c⟩

#guard !consequence pair [goal]
#guard consequence (member :: pair) [goal]
#guard !consequence (member :: pair.dropLast) [goal]
#guard consequence ((member :: pair).reverse ++ pair) [goal,goal]

#print axioms consequence_sound
#print axioms clash_sound
end L4Factoidal.OWL.RdfBased.SharedValueCheck.Tests
