/-
Check the catalogue's original RDF/XML against a graph theorem.
The theorem concerns the graphs returned by the reader. This is a
regression test of the reader, not a proof of XML parsing.
-/
import Harness.OwlCatalogue
import L4Factoidal.OWL.RdfBased.SharedRestrictionTransfer

namespace OwlRdfRestrictionReview
open L4Factoidal.OWL.RdfBased

def replay : IO Unit := do
  let some catalogue ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf" |
    throw (IO.userError "Missing OWL catalogue")
  let [c] := catalogue.cases.filter (·.id == "WebOnt-equivalentProperty-005") |
    throw (IO.userError "Missing or duplicate shared restriction example")
  unless c.types.contains "PositiveEntailmentTest" && c.semantics.contains "RDF-BASED" &&
      c.species.contains "FULL" && !c.species.contains "DL" &&
      c.normSyntax.contains "RDFXML" && c.imports.isEmpty do
    throw (IO.userError "Revisit the RDF-Based scope and original label")
  let some source := c.premise | throw (IO.userError "Missing premise")
  let some goal := c.conclusion | throw (IO.userError "Missing conclusion")
  let .ok xs := OwlProbe.parseDoc "shared restriction premise" c.iri source |
    throw (IO.userError "Premise RDF/XML parse failed")
  let .ok ys := OwlProbe.parseDoc "property equivalence conclusion" c.iri goal |
    throw (IO.userError "Conclusion RDF/XML parse failed")
  unless xs.eraseDups.length == 8 && ys.eraseDups.length == 1 &&
      SharedRestrictionCheck.resourceOnly xs && SharedRestrictionCheck.resourceOnly ys &&
      SharedRestrictionCheck.check xs ys &&
      SharedRestrictionCheck.check xs.reverse ys.reverse &&
      SharedRestrictionCheck.check (xs ++ xs) (ys ++ ys) do
    throw (IO.userError "Missing shared restriction evidence")
  IO.println s!"{c.id} RDF-Based entailment verified for the parsed RDF 2004 resource graphs"

#eval replay
end OwlRdfRestrictionReview
