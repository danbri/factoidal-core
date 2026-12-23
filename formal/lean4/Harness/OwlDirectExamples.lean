/-
Regression run for the structural interpretation. Use
  lake env lean Harness/OwlDirectExamples.lean
with the vendored OWL catalogue available. The checks are separate
from the RDF/XML API and do not count towards its coverage.

All Direct DL reasoning units labelled with normative Functional-Style
Syntax in all.rdf are included. Test IDs and expected polarities never
reach the implementation. Missing documents, imports and inconclusive
answers cannot earn credit. A second pass over unknowns uses separate
proofs whose datatype requirements are named by the evidence. The
arbitrary-map results retain independent regression floors.
-/
import Harness.OwlScopeReport
import L4Factoidal.OWL.JointProfileHeaders
import L4Factoidal.OWL.DirectTestInputs
import L4Factoidal.OWL.FunctionalSyntax
import L4Factoidal.OWL.MappingDirectCheck

namespace OwlDirectExamples
open L4Factoidal.OWL
open Mapping.DirectCheck

-- This client has no Functional Syntax import resolver. A parsed
-- root with unlinked imports cannot stand for its imports closure.
private def read (s : Option String) : Option Struct.Ontology := do
  let doc ← s.bind FS.parseOntology
  guard doc.imports.isEmpty
  return doc

private def report (c : OwlProbe.Case) (task : Conformance.Task) : Evidence := Id.run do
  if !c.imports.isEmpty then return .general .unknown
  let some p := read c.fsPremiseText | return .general .unknown
  if let some role := task.goal then
    let goal := match role with
      | .conclusion => c.fsConclusionText
      | .nonConclusion => c.fsNonConclusionText
      | _ => none
    let some q := read goal | return .general .unknown
    return entailment p q
  return consistency p

private def selected (c : OwlProbe.Case) : Bool :=
  c.normSyntax.contains "FUNCTIONAL" && c.semantics.contains "DIRECT" &&
    c.species.contains "DL"

private def header (c : OwlProbe.Case) (role source : String) : IO Unit := do
  let checks := (FS.Prefix.extract source).map fun ds =>
    L4Factoidal.JSON.Json.object [("names",.bool (JointProfileHeaders.names ds)),
      ("strict",.bool (FS.Prefix.check .strict ds)),("tolerant",.bool (FS.Prefix.check .tolerant ds))]
  let row := L4Factoidal.JSON.Json.object [("iri",.string c.iri),("role",.string role),
    ("checks",checks.getD .null)]
  IO.println s!"PROFILE-PREFIX {row.toString}"

private def verify : IO Unit := do
  let some catalogue ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf"
    | throw (IO.userError "No OWL catalogue")
  let cases := catalogue.cases.filter selected
  for c in cases do
    for (role, text) in [("premise", c.fsPremiseText), ("conclusion", c.fsConclusionText),
        ("nonConclusion", c.fsNonConclusionText)] do
      if let some source := text then
        if c.types.contains "ProfileIdentificationTest" then header c role source
      OwlScopeReport.emit c "FUNCTIONAL" role
        (if c.imports.isEmpty then (read text).bind OwlScopeReport.standalone else none)
  let mut total := 0
  let mut correct := 0
  let mut unknown := 0
  let mut wrong := 0
  for (task, count, generalFloor, floor) in [(Conformance.Task.consistency, 56, 45, 56),
      (.inconsistency, 27, 11, 27), (.positive, 18, 15, 18), (.negative, 2, 2, 2)] do
    let units := cases.filter fun c => c.types.contains task.tag
    if units.length != count || (units.map (·.iri)).eraseDups.length != count then
      throw (IO.userError s!"Check catalogue membership for {task.tag}, expected {count}")
    let mut matched := 0
    let mut general := 0
    for c in units do
      if task == .negative then
        let label := if c.imports.isEmpty then
            ((read c.fsNonConclusionText).map fun q => (consistency q).description).getD "unavailable"
          else "unavailable"
        IO.println s!"NONCONCLUSION FUNCTIONAL {c.iri} {label} -"
      let evidence := report c task
      total := total + 1
      match evidence.answer with
      | none => unknown := unknown + 1
      | some b =>
        if b == task.expected then
          if let .general _ := evidence then general := general + 1
          matched := matched + 1
          correct := correct + 1
        else
          wrong := wrong + 1
      IO.println s!"STRUCTURAL {c.iri} {task.tag} {evidence.description} expected={task.expected}"
    IO.println s!"{task.tag} {matched}/{count}, {general} arbitrary map, {matched-general} conditional"
    if general < generalFloor then
      throw (IO.userError s!"{task.tag} regression, expected {generalFloor} arbitrary-map matches")
    if matched < floor then
      throw (IO.userError s!"{task.tag} regression, expected at least {floor} matches")
  IO.println s!"OWL structural examples {correct}/{total}, {unknown} unknown, {wrong} wrong"
  if wrong != 0 || total != 103 || correct + unknown != total then
    throw (IO.userError "Unexpected OWL structural results")

#eval verify
end OwlDirectExamples
