/-
Language-tag diagnostics for the RDF client. Parse the pinned N-Triples
manifest with strict syntax. Exercise the warning path on its successful
directional inputs and on the same overlong subtag under both editions.
The warning policy belongs to the reader.
-/
import Harness.Manifest
import L4Factoidal.Syntax.NTriples
import L4Factoidal.Syntax.LangTagWarnings

namespace LangTagReview
open L4Factoidal.Syntax

def outcome (s : String) (m : Mode) := (parseNTriplesDocument s m).toOption.map fun g =>
  (!g.isEmpty,(langTagWarnings true s ⟨g,[]⟩).map (·.cls.tag))

#guard outcome "<urn:s> <urn:p> \"v\"@en-a ." .rdf12 == some (true,["ill-formed-language-tag"])
#guard outcome "<urn:s> <urn:p> \"v\"@i-Klingon ." .rdf12 == some (true,[])
#guard outcome "<urn:s> <urn:p> \"v\"@en-a-xx-A-zz ." .rdf11 == some (true,[])
#guard outcome "<urn:s> <urn:p> \"v\"@x-private ." .rdf11 == some (true,[])

#eval show IO Unit from do
  let p ← IO.FS.realPath "../../third_party/testing/w3c/rdf/rdf12/rdf-n-triples/syntax/manifest.ttl"
  let .ok (tests,_) := Harness.parseManifestText p.toString (← IO.FS.readFile p)
    | throw (IO.userError "manifest parse failure")
  unless (tests.map (·.entryId)).eraseDups.length == tests.length do
    throw (IO.userError "duplicate manifest entry")
  let mut passed := 0
  let mut direction := 0
  let mut seen := false
  for test in tests do
    let some path := test.action | throw (IO.userError test.entryId)
    let s ← IO.FS.readFile path
    let answer := outcome s .rdf12
    unless ["TestNTriplesPositiveSyntax","TestNTriplesNegativeSyntax"].contains test.testType do
      throw (IO.userError test.testType)
    unless answer.isSome == (test.testType == "TestNTriplesPositiveSyntax") do
      throw (IO.userError test.entryId)
    if path.contains "ntriples-langdir-" then
      direction := direction + 1
      if answer.isSome && answer != some (true,[]) then throw (IO.userError path)
      if path.endsWith "ntriples-langdir-bad-4.nt" then
        unless outcome s .rdf11 == some (true,["ill-formed-language-tag"]) do
          throw (IO.userError "missing RDF 1.1 warning")
        seen := true
    passed := passed + 1
  unless passed == 29 && direction == 7 && seen do throw (IO.userError "coverage")
  IO.println s!"{passed}/{tests.length} syntax matches, {direction} direction inputs, RDF 1.1 warning confirmed"

end LangTagReview
