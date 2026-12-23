/-
The premise shape of WebOnt-I5.1-001. The two occurrences of the
key have distinct blank subjects. The conclusion asks for a single
witness of the remaining statements. The declaration is necessary.
-/
import L4Factoidal.OWL.RdfBased.PlainXmlCheck

namespace L4Factoidal.OWL.RdfBased.BlankKeyModel.Tests
open L4Factoidal.RDF Spec2004 RL
open L4Factoidal.Syntax.RdfXml (parseRdfXmlWith)

private def q : WfIri := ⟨"urn:example:key",rfl⟩
private def other : WfIri := ⟨"urn:example:other",rfl⟩
private def decl : Triple := ⟨.iri q,rdfType,.iri owlInverseFunctionalProperty⟩
private def edge (b text : String) : Triple := ⟨.bnode b,q,.literal (Literal.string text)⟩
private def xs : List Triple :=
  [decl,edge "a" "code",edge "b" "code",
   ⟨.bnode "a",other,.literal (Literal.string "count")⟩,⟨.bnode "b",other,.iri q⟩]

#guard check xs
#guard check (xs.reverse ++ xs)
#guard !check xs.tail
#guard !check (edge "c" "other code" :: xs)
#guard !check (⟨.iri other,q,.literal (Literal.string "code")⟩ :: xs)
#guard !check (⟨.bnode "a",owlDifferentFrom,.bnode "b"⟩ :: xs)
#guard !check [decl,⟨.bnode "a",q,.iri q⟩]
#guard !check [⟨.iri rdfType,rdfType,.iri owlInverseFunctionalProperty⟩,
  ⟨.bnode "a",rdfType,.literal (Literal.string "code")⟩]
#guard check [decl,⟨.bnode "a",q,.literal ⟨⟨"42",xsdInteger,none,none⟩,rfl⟩⟩]
#guard !check [decl,⟨.bnode "a",q,.literal ⟨⟨"NaN",xsdInteger,none,none⟩,rfl⟩⟩]

private def base := "http://example.org/document"
private def doc (body : String) :=
  r##"<r:RDF xmlns:r="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
    xmlns:o="http://www.w3.org/2002/07/owl#" xmlns:e="http://example.org/document#">"## ++
    body ++ "</r:RDF>"

private def premise := doc r##"<o:InverseFunctionalProperty r:ID="key"/>
  <r:Description r:nodeID="a"><e:key>code</e:key><e:name>name</e:name></r:Description>
  <r:Description r:nodeID="b"><e:key>code</e:key><e:item r:resource="#object"/></r:Description>"##

private def goal := doc r##"<r:Description r:nodeID="a">
  <e:name>name</e:name><e:item r:resource="#object"/></r:Description>"##

private def run (p c : String) (test : List Triple → List Triple → Bool) : Bool :=
  match parseRdfXmlWith .rdf2004 p (some base), parseRdfXmlWith .rdf2004 c (some base) with
  | .ok left, .ok right => test left right
  | _, _ => false

private def exactDoc (p c : String) := run p c (PlainXmlCheck.check base p c)

#guard exactDoc premise goal
#guard run premise goal fun left right =>
  !AliasJointData.check left && check left &&
  PlainXmlCheck.check base premise goal (left.reverse ++ left) (right ++ right)
#guard !exactDoc (premise.replace "InverseFunctionalProperty" "ObjectProperty") goal
#guard !exactDoc (premise.replace "code</e:key><e:item" "other</e:key><e:item") goal
#guard !exactDoc premise (goal.replace "#object" "#another")
#guard !exactDoc premise (goal.replace "<e:name>"
  "<e:name r:datatype='http://www.w3.org/2001/XMLSchema#string'>")

theorem presentation (u : List Triple) : check (u.reverse ++ u) = check u :=
  check_congr (by simp)

#print axioms presentation
end L4Factoidal.OWL.RdfBased.BlankKeyModel.Tests
