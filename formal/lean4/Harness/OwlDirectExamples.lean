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
import Harness.OwlProbe
import L4Factoidal.OWL.StructuralCheck
import L4Factoidal.OWL.DatatypeCheck

namespace OwlDirectExamples
open L4Factoidal.OWL
open StructuralCheck

private def read (s : Option String) : Option Struct.Ontology :=
  s.bind FS.parseOntology

private inductive Observation where
  | general (e : Evidence)
  | conditional (e : DatatypeCheck.Evidence)

private def Observation.answer : Observation → Option Bool
  | .general e => e.answer
  | .conditional e => e.answer

private def Observation.description : Observation → String
  | .general e => reprStr e
  | .conditional e => reprStr e

private def observe (e : Evidence) (more : Unit → DatatypeCheck.Evidence) : Observation :=
  if e != .unknown then .general e
  else match more () with
    | .unknown => .general .unknown
    | result => .conditional result

private def report (c : OwlProbe.Case) (task : Conformance.Task) : Observation := Id.run do
  if !c.imports.isEmpty then return .general .unknown
  let some p := read c.fsPremiseText | return .general .unknown
  if task.isEntailment then
    let goal := match c.fsConclusionText, c.fsNonConclusionText with
      | some s, none | none, some s => some s
      | _, _ => none
    let some q := read goal | return .general .unknown
    return observe (entailment p q) fun _ => DatatypeCheck.entailment p q
  return observe (consistency p) fun _ => DatatypeCheck.consistency p

private def selected (c : OwlProbe.Case) : Bool :=
  c.normSyntax.contains "FUNCTIONAL" && c.semantics.contains "DIRECT" &&
    c.species.contains "DL"

private def verify : IO Unit := do
  let some catalogue ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf"
    | throw (IO.userError "No OWL catalogue")
  let cases := catalogue.cases.filter selected
  let mut total := 0
  let mut correct := 0
  let mut unknown := 0
  let mut wrong := 0
  for (task, count, generalFloor, floor) in [(Conformance.Task.consistency, 56, 44, 54),
      (.inconsistency, 27, 11, 25), (.positive, 18, 15, 18), (.negative, 2, 2, 2)] do
    let units := cases.filter fun c => c.types.contains task.tag
    if units.length != count || (units.map (·.iri)).eraseDups.length != count then
      throw (IO.userError s!"Check catalogue membership for {task.tag}, expected {count}")
    let mut matched := 0
    let mut general := 0
    for c in units do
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
