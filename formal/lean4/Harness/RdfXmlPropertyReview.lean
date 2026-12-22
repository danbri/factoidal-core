/-
Compare the property projection with the pinned RDF/XML inputs.
The projection covers a necessary fragment of the 2004 and 2014
grammars. Agreement on newer syntax is a regression observation only.
Exercise the reader on every entry, including inputs outside the
projection. No filename convention determines an expected rejection.
-/
import Harness.Manifest
import L4Factoidal.Syntax.RdfXml
import L4Factoidal.Syntax.NTriples
import L4Factoidal.RDF.Isomorphism

namespace RdfXmlPropertyReview
open Harness L4Factoidal.RDF L4Factoidal.Syntax

private def review (dir : String) (mode : Mode)
    (total negatives projections exclusions : Nat) : IO Unit := do
  let path ← IO.FS.realPath ("../../third_party/testing/w3c/rdf/" ++ dir ++ "/manifest.ttl")
  let .ok (items,assumed) := parseManifestText path.toString (← IO.FS.readFile path)
    | throw (IO.userError s!"Cannot load {path}")
  unless items.length == total && (items.map (·.entryId)).eraseDups.length == total do
    throw (IO.userError s!"Unexpected or duplicate manifest entries in {path}")
  let mut neg := 0
  let mut excluded := 0
  let mut projected := 0
  for row in items do
    let some action := row.action | throw (IO.userError row.entryId)
    let src ← IO.FS.readFile action
    let base := fixtureBase assumed (dirname path.toString) action
    let graph := RdfXml.parseRdfXml src (some base)
    if let some rows := XmlPropertyCheck.project src then
      projected := projected + 1
      if XmlPropertyCheck.blocked .rec2004 rows && XmlPropertyCheck.blocked .rec2014 rows then
        unless row.testType == "TestXMLNegativeSyntax" do
          throw (IO.userError s!"Excluded positive input {row.entryId}")
        excluded := excluded + 1
    match row.testType with
    | "TestXMLNegativeSyntax" =>
      neg := neg + 1
      if graph.isOk then throw (IO.userError s!"Reader accepted {row.entryId}")
    | "TestXMLEval" =>
      let .ok g := graph | throw (IO.userError s!"Reader rejected {row.entryId}")
      let some result := row.resultFile | throw (IO.userError row.entryId)
      let .ok expected := parseNTriples (← IO.FS.readFile result) mode
        | throw (IO.userError s!"Invalid N-Triples for {row.entryId}")
      match Graph.isomorphicOutcome g expected with
      | .equal => pure ()
      | .notEqual => throw (IO.userError s!"Graph mismatch for {row.entryId}")
      | .budgetExceeded => throw (IO.userError s!"Unresolved comparison for {row.entryId}")
    | other => throw (IO.userError s!"Unexpected test type {other}")
  IO.println s!"{dir} reader {items.length}/{total}, projected {projected}/{total}, excluded {excluded}/{neg} negatives"
  unless neg == negatives && projected == projections && excluded == exclusions do
    throw (IO.userError "Review RDF/XML property coverage")

#eval review "rdf11/rdf-xml" .rdf11 166 40 165 3
#eval review "rdf12/rdf-xml/eval" .rdf12 31 2 31 0

end RdfXmlPropertyReview
