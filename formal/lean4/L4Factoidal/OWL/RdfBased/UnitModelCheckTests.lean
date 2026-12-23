/-
Parsed RDF/XML controls for WebOnt-equivalentClass-005 and
WebOnt-cardinality-002 and -006. The fixtures retain the relative
references and collection syntax of the catalogue documents.
These checks exercise candidate generation independently of the
proof that each successful candidate has a model.
-/
import L4Factoidal.OWL.RdfBased.UnitModelCheck
import L4Factoidal.Syntax.RdfXml

namespace L4Factoidal.OWL.RdfBased.UnitModelCheck.Tests
open L4Factoidal.RDF RL

private def document (base body : String) : Option (List Triple) :=
  let text :=
    "<rdf:RDF xmlns:rdf='http://www.w3.org/1999/02/22-rdf-syntax-ns#'
      xmlns:rdfs='http://www.w3.org/2000/01/rdf-schema#'
      xmlns:owl='http://www.w3.org/2002/07/owl#'
      xml:base='http://www.w3.org/2002/03owlt/" ++ base ++ "'>" ++ body ++ "</rdf:RDF>"
  (Syntax.RdfXml.parseRdfXmlWith .rdf2004 text).toOption

private def restriction (role predicate : String) : String :=
  "<owl:Restriction><owl:onProperty rdf:resource='" ++ role ++ "'/>
    <owl:" ++ predicate ++ " rdf:datatype='http://www.w3.org/2001/XMLSchema#nonNegativeInteger'>1</owl:" ++
    predicate ++ "></owl:Restriction>"

private def subclass (role predicate : String) : String :=
  "<rdfs:subClassOf>" ++ restriction role predicate ++ "</rdfs:subClassOf>"

private def subclasses := document "equivalentClass/premises005"
  ("<owl:Ontology/><owl:Class rdf:ID='c1'>" ++ subclass "#p" "cardinality" ++
   "</owl:Class><owl:Class rdf:ID='c2'>" ++ subclass "#p" "cardinality" ++
   "</owl:Class><owl:ObjectProperty rdf:ID='p'/>")

private def equivalent := document "equivalentClass/nonconclusions005"
  "<owl:Ontology/><owl:Class rdf:about='premises005#c1'>
     <owl:equivalentClass><owl:Class rdf:about='premises005#c2'/></owl:equivalentClass>
   </owl:Class>"

private def bounds := document "cardinality/premises002"
  ("<owl:Ontology/><owl:Class rdf:about='conclusions002#c'>" ++
   subclass "conclusions002#p" "maxCardinality" ++ subclass "conclusions002#p" "minCardinality" ++
   "</owl:Class><owl:ObjectProperty rdf:about='conclusions002#p'/>")

private def exactCount := document "cardinality/conclusions002"
  ("<owl:Ontology/><owl:Class rdf:ID='c'>" ++ subclass "#p" "cardinality" ++
   "</owl:Class><owl:ObjectProperty rdf:ID='p'/>")

private def binary := document "cardinality/premises006"
  ("<rdf:Description rdf:about='conclusions006#c'><owl:intersectionOf rdf:parseType='Collection'>" ++
   restriction "conclusions006#p" "maxCardinality" ++ restriction "conclusions006#p" "minCardinality" ++
   "</owl:intersectionOf></rdf:Description>")

private def singleton := document "cardinality/conclusions006"
  ("<rdf:Description rdf:ID='c'><owl:intersectionOf rdf:parseType='Collection'>" ++
   restriction "#p" "cardinality" ++ "</owl:intersectionOf></rdf:Description>")

private def replay (source goal : Option (List Triple)) (m n : Nat)
    (test : List Triple → List Triple → Bool) : Bool :=
  source.any fun xs => goal.any fun ys =>
    xs.length == m && ys.length == n && check xs && test xs ys &&
      test (xs.reverse ++ xs) (ys.reverse ++ ys)

#guard replay subclasses equivalent 12 4 nonconclusion
#guard replay bounds exactCount 11 7 counter
#guard replay binary singleton 11 6 counter

private def a : WfIri := ⟨"urn:example:a",rfl⟩
private def b : WfIri := ⟨"urn:example:b",rfl⟩
private def equivalentTo (l r : WfIri) : Triple := ⟨.iri l,owlEquivalentClass,.iri r⟩
private def count (p : WfIri) (n : String) : Triple :=
  ⟨.bnode "r",p,.literal ⟨⟨n,xsdNonNegativeInteger,none,none⟩,rfl⟩⟩
private def premise := [count owlCardinality "+001"]

-- With a protected endpoint only one orientation can give a separation.
#guard nonconclusion premise [equivalentTo a owlThing]
#guard nonconclusion premise [equivalentTo owlThing a]
#guard !nonconclusion premise [equivalentTo a a]
#guard !nonconclusion premise [⟨.iri a,owlEquivalentClass,.bnode "b"⟩]
#guard !nonconclusion premise [⟨.bnode "a",owlEquivalentClass,.iri b⟩]
#guard !nonconclusion premise [equivalentTo a b,⟨.iri owlThing,owlDisjointWith,.iri owlThing⟩]
#guard !nonconclusion premise [equivalentTo a b,count owlCardinality "1"]

-- The support table is fixed across the whole graph.
#guard !check []
#guard !check [count owlCardinality "0"]
#guard !check [count owlMinCardinality "2"]
#guard !check [count owlMaxCardinality "1.0"]
#guard !check [count owlQualifiedCardinality "1"]
#guard !check [count owlCardinality "1",count owlMinCardinality "1"]
#guard !check [count owlCardinality "1",⟨.bnode "r",owlOnProperty,.bnode "r"⟩]
#guard !counter premise premise
#guard bounds.any fun xs => !counter xs [] && !counter xs [count owlMaxCardinality "1"]
#guard binary.any fun xs => !check (⟨.bnode "loop",rdfRest,.bnode "loop"⟩ :: xs)

end L4Factoidal.OWL.RdfBased.UnitModelCheck.Tests
