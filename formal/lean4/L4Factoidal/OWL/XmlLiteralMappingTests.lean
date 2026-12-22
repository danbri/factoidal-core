/-
Exercise the boundary from RDF/XML (2004) §7.2.17 through a graph
set to structural axioms. The Boolean recogniser still needs XML
datatype and scope hypotheses to give a Direct Semantics conclusion.
-/
import L4Factoidal.Syntax.RdfXml
import L4Factoidal.OWL.MappingChecked
import L4Factoidal.OWL.XmlLiteralCheck

namespace L4Factoidal.OWL.XmlLiteralMappingTests
open L4Factoidal.RDF L4Factoidal.Syntax Struct

private def property (s : String) :=
  "<x:body rdf:parseType='Literal'>" ++ s ++ "</x:body>"

private def source (s t : String) :=
  "<rdf:RDF xmlns:rdf='http://www.w3.org/1999/02/22-rdf-syntax-ns#'" ++
  " xmlns:owl='http://www.w3.org/2002/07/owl#' xmlns:x='urn:example:' xmlns='urn:h'>" ++
  "<owl:Ontology/><owl:DatatypeProperty rdf:about='urn:example:body'/>" ++
  "<owl:FunctionalProperty rdf:about='urn:example:body'/>" ++
  "<owl:Thing>" ++ property s ++ property t ++ "</owl:Thing></rdf:RDF>"

private def inspect (g : List Triple) : Option (Nat × Bool) := do
  let o ← Mapping.Checked.read g
  let n := o.axioms.countP fun
    | .dataPropertyAssertion .. => true
    | _ => false
  return (n, XmlLiteralCheck.check o.axioms)

/-- No sensitivity to repeated triples or alternative enumerations. -/
theorem respects_graph {g h : List Triple} (same : GraphDen.ofList g = .ofList h) :
    inspect g = inspect h := by
  unfold inspect
  rw [Mapping.Checked.read_congr same]

private def compareContent (s t : String) :=
  (RdfXml.parseRdfXmlWith .rdf2004 (source s t) (some "urn:doc")).toOption.bind inspect

private def form := "<img title='x' alt='y'/>"
private def equivalent := "<img alt='y' title='x'></img>"
#guard compareContent form equivalent == some (1,false)
#guard compareContent equivalent form == some (1,false)
#guard compareContent form (" " ++ equivalent) == some (2,true)
#guard compareContent form (equivalent ++ "<!--comment-->") == some (2,true)
#guard compareContent "<b>Good!</b>" "<b>Bad!</b>" == some (2,true)
#guard compareContent "<b>good</b>" "<b><![CDATA[good]]></b>" == some (1,false)
#guard compareContent "<b>" "<b/>" == none

#print axioms respects_graph
end L4Factoidal.OWL.XmlLiteralMappingTests
