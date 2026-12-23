/-
Observe the pinned OWL 2 manifest, independently of every test answer.
The file reader targets the flat XML export. The Python comparison
checks all case, predicate and target identities against that source.
-/
import Harness.OwlProbe
import L4Factoidal.OWL.TestApplicabilityCheck
import L4Factoidal.JSON.Serialize

namespace OwlApplicability
open L4Factoidal.OWL.Conformance TestMetadata L4Factoidal.JSON

private def status? : String → Option Status
  | "Approved" => some .approved
  | "Extracredit" => some .extracredit
  | "Rejected" => some .rejected
  | "Proposed" => some .proposed
  | _ => none

private def records (cs : List OwlProbe.Case) : Records String :=
  let signed (c : OwlProbe.Case) (positive : Bool) := [Semantics.direct, .rdfBased].filterMap fun s =>
    let present := if positive then c.semantics.contains s.tag
      else c.exclusions.contains ("semantics", s.tag)
    if present then some (c.iri,s) else none
  { tests := cs.map (·.iri)
    yes := cs.flatMap (signed · true)
    no := cs.flatMap (signed · false)
    links := cs.flatMap fun c => c.alternatives.map (c.iri,·)
    statuses := cs.flatMap fun c => (c.status.filterMap status?).map (c.iri,·) }

private def sign (c : OwlProbe.Case) (s : Semantics) : Json :=
  .string <| match c.facet "semantics" s.tag with
    | .positive => "positive"
    | .negative => "negative"
    | .missing => "missing"
    | .conflict => "conflict"

private def review : IO Unit := do
  let some catalogue ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf"
    | throw (IO.userError "Cannot read OWL catalogue")
  let r := records catalogue.cases
  for c in catalogue.cases do
    unless c.status.all (fun tag => (status? tag).isSome) do
      throw (IO.userError s!"Unrecognised status in {c.iri}")
    -- The sample predicate depends only on case facts. It is used
    -- for each task of this case by the probe.
    let f := OwlProbe.UnitFacts.ofCase c ""
    let row : Json := .object [
      ("iri",.string c.iri), ("status",.string (OwlProbe.statusOf c)),
      ("direct",sign c .direct), ("rdfBased",sign c .rdfBased),
      ("alternatives",.array (c.alternatives.map Json.string)),
      ("directDlSample",.bool (OwlProbe.Scope.directDl.inScope f)),
      ("rlSample",.bool (OwlProbe.Scope.rlProfile.inScope f)),
      ("rdfSample",.bool (OwlProbe.Scope.rdfBased.inScope f)),
      ("suppliedDirect",.bool (r.supplied c.iri .direct)),
      ("suppliedRdfBased",.bool (r.supplied c.iri .rdfBased))]
    IO.println s!"APPLICABILITY {row.toString}"
  unless r.compatible do throw (IO.userError "Incompatible test metadata")
  unless r.marked do throw (IO.userError "Missing or conflicting applicability assertion")
  IO.println s!"OWL metadata admits an extension. Explicit alternatives complete = {r.provided}"

#eval review
end OwlApplicability
