/-
Positive OWL 2 RDF-Based tasks on the original RDF/XML documents.
A graph projection can erase whether a string was explicitly typed.
Record the syntax-dependent evidence separately from the methods
that handle every pair of preimages of the projected graphs.
-/
import Harness.OwlRdfReplay
import L4Factoidal.OWL.RdfBased.PlainXmlCheck

namespace OwlRdfPlainReview
open L4Factoidal.OWL.RdfBased OwlProbe OwlRdfReplay

def review : IO Unit := do
  let some catalogue ← readCatalog "../../third_party/testing/owl/all.rdf" |
    throw (IO.userError "Missing OWL catalogue")
  let kind := "PositiveEntailmentTest"
  let mut seen : List String := []
  let mut parsed := 0
  let mut proofs := 0
  let mut approved := 0
  IO.println "ROW\tid\ttype\tstatus\toutcome\tevidence\tiri"
  for c in catalogue.cases do
    unless c.semantics.contains "RDF-BASED" && c.types.contains kind do continue
    if c.iri ∈ seen then throw (IO.userError s!"Duplicate task {c.iri} {kind}")
    seen := c.iri :: seen
    match read c c.conclusion true with
    | .error diagnosis => row c kind "unknown" diagnosis
    | .ok (xs,some ys) =>
      parsed := parsed + 1
      let some premise := c.premise | throw (IO.userError "Parsed a missing premise")
      let some goal := c.conclusion | throw (IO.userError "Parsed a missing conclusion")
      -- The retrieval IRI is the base used for both original documents.
      let check := PlainXmlCheck.check c.iri premise goal
      unless check xs ys do
        row c kind "unknown" "no proof"
        continue
      unless check xs.reverse ys.reverse && check (xs ++ xs) (ys ++ ys) do
        throw (IO.userError s!"Presentation changed evidence for {c.id}")
      row c kind "exact" "plain equality"
      proofs := proofs + 1
      if statusOf c == "Approved" then approved := approved + 1
    | .ok (_,none) => throw (IO.userError "No parsed conclusion for a positive task")
  IO.println s!"{kind} tasks={seen.length} parsed={parsed} exact={proofs} approved={approved}"
  unless seen.length == 201 && parsed == 194 && proofs == 4 && approved == 1 do
    throw (IO.userError "Review the RDF-Based exact document results")

#eval review
end OwlRdfPlainReview
