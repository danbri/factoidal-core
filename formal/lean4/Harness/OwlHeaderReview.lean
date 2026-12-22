/-
Check necessary header and body conditions on the pinned Direct DL inputs.
Run from formal/lean4 with the catalogue and mapping modules built.

The executable checks concern parsed graphs. A syntax error, a missing
retrieval and a refusal by an incomplete reader do not themselves certify
a mapping failure. The scoped examples are separate from strict scores.
-/
import Harness.OwlCatalogue
import Harness.OwlScopedReview
import L4Factoidal.OWL.DirectTestInputs
import L4Factoidal.OWL.JointFragmentsTests
import L4Factoidal.JSON.Serialize
import L4Factoidal.OWL.MappingHeaderFailureCheck
import L4Factoidal.OWL.MappingAssignmentFailureCheck
import L4Factoidal.OWL.MappingSimpleBodyCheck
import L4Factoidal.OWL.MappingListFailureCheck
import L4Factoidal.OWL.MappingListTypeFailureCheck
import L4Factoidal.OWL.MappingFirstFamilyCheck
import L4Factoidal.RDF.XmlPropertyCheck

namespace OwlHeaderReview
open L4Factoidal.RDF L4Factoidal.OWL Mapping.HeaderFailureCheck

private def iri (s : String) : Except String WfIri :=
  if h : isIri s then .ok ⟨s,h⟩ else .error ("invalid fixture IRI " ++ s)

/-- Same access keys as OwlMappingReview. Only explicitly linked wrapper
records can supply a target. Never infer aliases from an ontology name. -/
private def retrieval (records : List OwlProbe.ImportDoc) (c : OwlProbe.Case) (g : FiniteGraph) :
    Except String Mapping.FirstCheck.Documents := do
  let mut docs := [(← iri c.iri, g)]
  for w in c.imports do
    let rows : List (String × Option String) :=
      (records.filter (·.wrapper == w)).map (fun d => (d.ontIri,d.text))
    let [(s,some text)] := rows.eraseDups | throw ("ambiguous or absent wrapper " ++ w)
    let key ← iri s
    if (docs.lookup key).isSome then throw ("duplicate retrieval key " ++ s)
    let xs ← OwlProbe.parseDoc "import" s text
    let scope := "source" ++ toString (docs.length - 1) ++ "_"
    docs := (key, .ofList (xs.prefixBnodes scope)) :: docs
  return docs

private inductive Result where
  | syntax (message : String)
  | missing
  | noUnique
  | directImport (target : WfIri)
  | body (reason : String)
  | noFinding

private def bodyFinding (xs : List Triple) : Option String := Id.run do
  if Mapping.AssignmentFailureCheck.check xs then return some "assignment"
  if Mapping.SimpleBodyCheck.check xs then return some "blankNode"
  -- The list-head check alone cannot exclude every mapping.
  if Mapping.ListTypeFailureCheck.check xs then
    return some (if Mapping.ListFailure.checkAny xs then "listNoSequence" else "list")
  return none

private def inspect (records : List OwlProbe.ImportDoc) (c : OwlProbe.Case)
    (role text : String) : Except String (Result × Bool) := do
  match OwlProbe.parseDoc role c.iri text with
  | .error e =>
    if !XmlPropertyCheck.rejects text then throw ("uncertified syntax failure " ++ e)
    return (.syntax e,false)
  | .ok xs =>
    let g := FiniteGraph.ofList (xs.prefixBnodes "root_")
    let docs ← retrieval records c g
    let fetch := Mapping.FirstCheck.fetch docs
    let agree := Mapping.FirstCheck.agreeAt docs (← iri c.iri)
    if blocked fetch g then return ((if headerless g then .missing else .noUnique),agree)
    if !c.imports.isEmpty then
      if let some i := blockedImport fetch g then return (.directImport i,agree)
    if let some reason := bodyFinding xs then
      if bodyFinding (xs.reverse ++ xs) != some reason then throw "Order or duplication affected result"
      return (.body reason,agree)
    return (.noFinding,agree)

/-- Compare the actual readings with independent structural examples.
Identifiers select fixtures only in this regression test. Neither
these checks nor the examples supply reasoning evidence to the replay. -/
private def grammarExamples (catalogue : OwlProbe.Catalog) : IO Unit := do
  let examples : List (String × (Struct.Ontology → Bool)) :=
    [("WebOnt-miscellaneous-202", JointXmlReadingTests.check202),
     ("WebOnt-miscellaneous-203", JointXmlReadingTests.check203),
     ("WebOnt-miscellaneous-204", JointXmlReadingTests.check204)]
  for (id, agrees) in examples do
    let some c := catalogue.cases.find? (·.id == id)
      | throw (IO.userError s!"Missing XML case {id}")
    let some source := c.premise | throw (IO.userError s!"Missing RDF/XML premise of {id}")
    let .ok xs := OwlProbe.parseDoc "premise" c.iri source
      | throw (IO.userError s!"Failed to parse {id}")
    for graph in [xs,xs.reverse,xs ++ xs] do
      let some p := Mapping.Checked.read graph | throw (IO.userError s!"Missing reading of {id}")
      unless c.imports.isEmpty && c.normSyntax.contains "RDFXML" &&
          agrees p && JointFragments.check p do
        throw (IO.userError s!"XML reading differs from proved input for {id}")
  let id := "Inconsistent String Pattern with Disjoint Dataproperties"
  let some c := catalogue.cases.find? (·.id == id)
    | throw (IO.userError s!"Missing pattern case {id}")
  let some p := c.fsPremiseText.bind FS.parseOntology
    | throw (IO.userError "Missing Functional Syntax pattern premise")
  unless c.imports.isEmpty && c.normSyntax.contains "FUNCTIONAL" &&
      DirectPatternClashTests.check p && JointFragments.check p do
    throw (IO.userError "Pattern reading differs from proved input")
  IO.println "Four grammar examples agree with the proved structural inputs"

private def review : IO Unit := do
  let some catalogue ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf"
    | throw (IO.userError "Cannot read OWL catalogue")
  let mut inputs := 0
  let mut parseErrors := 0
  let mut agreement := 0
  let mut exceptions := []
  let mut missing := 0
  let mut nonUnique := 0
  let mut imports := 0
  let mut bodies := 0
  let mut bodyTasks : List (String × String) := []
  let mut affected : List (String × String) := []
  for c in catalogue.cases do
    if !(c.normSyntax.contains "RDFXML" && c.species.contains "DL" &&
        c.semantics.contains "DIRECT") then continue
    let tasks := Conformance.tasks.filter fun t => c.types.contains t.tag
    for (role,source,used) in [("premise", c.premise, tasks),
        ("conclusion", c.conclusion, tasks.filter (·.goal == some .conclusion)),
        ("nonConclusion", c.nonConclusion, tasks.filter (·.goal == some .nonConclusion))] do
      if used.isEmpty then continue
      let some text := source | throw (IO.userError s!"Missing {c.id} {role}")
      inputs := inputs + 1
      let (result,agree) ← match inspect catalogue.imports c role text with
        | .ok r => pure r
        | .error e => throw (IO.userError s!"{c.id} {role} {e}")
      if agree then agreement := agreement + 1
      else if let .syntax _ := result then pure ()
      else
        exceptions := (c.id,role) :: exceptions
        for task in used do
          let row : L4Factoidal.JSON.Json := .object [
            ("iri",.string c.iri), ("id",.string c.id), ("type",.string task.tag), ("role",.string role)]
          IO.println s!"TABLE5-REVIEW {row.toString}"
      let some reason := (match result with
        | .syntax _ => some "syntax"
        | .missing => some "missingHeader"
        | .noUnique => some "ambiguousHeader"
        | .directImport _ => some "importHeader"
        | .body kind => some kind
        | .noFinding => none) | continue
      for task in used do
        let row : L4Factoidal.JSON.Json := .object [
          ("iri",.string c.iri), ("id",.string c.id), ("type",.string task.tag),
          ("role",.string role), ("reason",.string reason)]
        IO.println s!"UNMAPPED-INPUT {row.toString}"
      match result with
      | .body _ =>
        bodies := bodies + 1
        bodyTasks := (used.map fun t => (c.iri,t.tag)) ++ bodyTasks
        continue
      | .noFinding => continue
      | .syntax why =>
        parseErrors := parseErrors + 1
        IO.println s!"SYNTAX {c.id} {role} {why}"
        continue
      | .missing =>
        missing := missing + 1
        IO.println s!"HEADER {c.id} {role} missing ontology type"
      | .noUnique =>
        nonUnique := nonUnique + 1
        IO.println s!"HEADER {c.id} {role} no unique Table 4 match"
      | .directImport target =>
        imports := imports + 1
        IO.println s!"HEADER {c.id} {role} blocked import {target.val}"
      affected := (used.map fun t => (c.iri,t.tag)) ++ affected
  let count := affected.eraseDups.length
  let failures := missing + nonUnique + imports
  IO.println s!"Direct DL RDF/XML header review on {inputs} documents, syntax errors {parseErrors}"
  IO.println s!"Header failures on {failures} documents affecting {count} distinct tasks"
  IO.println s!"Body findings on {bodies} documents affecting {bodyTasks.eraseDups.length} distinct tasks"
  if inputs != 385 || parseErrors != 1 || missing != 3 || nonUnique != 1 || imports != 2 || count != 7 then
    throw (IO.userError "Unexpected Direct DL header findings")
  if bodies != 11 || bodyTasks.eraseDups.length != 12 then
    throw (IO.userError "Unexpected Direct DL body findings")
  IO.println s!"Table 5 readings agree on {agreement} parsed document families"
  if agreement != 383 || exceptions != [("WebOnt-oneOf-004","premise")] then
    throw (IO.userError "Unexpected Table 5 comparison")
  grammarExamples catalogue
  OwlScopedReview.review catalogue

#eval review
end OwlHeaderReview
