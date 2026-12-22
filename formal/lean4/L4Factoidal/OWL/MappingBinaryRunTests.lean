import L4Factoidal.OWL.MappingBinaryRun
import L4Factoidal.OWL.MappingDeclarationCheck

/-! The fast attempt must consume every triple and preserve annotation
priority. The original extractor remains available for other inputs. -/
namespace L4Factoidal.OWL.Mapping.Match.BatchTests
open L4Factoidal.RDF Struct

private def c : WfIri := ⟨"urn:example:C",rfl⟩
private def i : WfIri := ⟨"urn:example:i",rfl⟩
private def p : WfIri := ⟨"urn:example:p",rfl⟩
private def maps := initialMaps [] [(.cls,c),(.objectProperty,p)]
private def data : ANN.Rows := ⟨[],[]⟩
private def fact : Triple := ⟨.iri i,rdfType,.iri c⟩
private def one : Triple := ⟨.iri c,owlOneOf,.bnode "xs"⟩
private def first : Triple := ⟨.bnode "xs",rdfFirst,.iri i⟩
private def rest : Triple := ⟨.bnode "xs",rdfRest,.iri rdfNil⟩
private def mixed := [one,first,fact,rest]

private def counts {xs : List Triple} (hit : Option (Extraction maps data xs)) :=
  hit.map fun result => (result.ordinary.length,result.legacy.length)

#guard counts (batch maps data []) == some (0,0)
#guard counts (batch maps data [fact,fact]) == some (1,0)
#guard counts (batch maps data mixed) == some (1,1)
#guard counts (batch maps data (mixed.reverse ++ mixed)) == some (1,1)
#guard counts (batch maps data mixed) == counts (extract maps data mixed)
#guard (batch maps data [fact,first,rest]).isNone
#guard (batch maps data [fact,one,first]).isNone
#guard (extractAll maps data [fact,one,first]).isNone
#guard (batch maps data [fact,typeTriple (.bnode "n") owlAllDifferent]).isNone

-- A property assignment can turn a list predicate into an assertion.
private def extended := initialMaps [] [(.objectProperty,rdfFirst)]
#guard (batch extended data [first]).any (fun r => r.ordinary.length == 1 && r.legacy.isEmpty)

private def framed := fact :: frameList owlAxiom "a" fact
#guard (batch maps data framed).isNone
#guard counts (extractAll maps data framed) == some (1,0)

-- A Table 16 compound consumes its own side triples.
private def chain : List Triple := [⟨.iri p,owlPropertyChainAxiom,.bnode "xs"⟩,
  ⟨.bnode "xs",rdfFirst,.iri p⟩,⟨.bnode "xs",rdfRest,.bnode "ys"⟩,
  ⟨.bnode "ys",rdfFirst,.iri p⟩,⟨.bnode "ys",rdfRest,.iri rdfNil⟩]
#guard (batch maps data chain).isNone
#guard counts (extractAll maps data chain) == some (1,0)

end L4Factoidal.OWL.Mapping.Match.BatchTests
