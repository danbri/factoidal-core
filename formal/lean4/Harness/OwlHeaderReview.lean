/-
Check necessary header and body conditions on the pinned Direct DL
and profile identification inputs.
Run from formal/lean4 with the catalogue and mapping modules built.

The executable checks concern parsed graphs. A syntax error, a missing
retrieval and a refusal by an incomplete reader do not themselves certify
a mapping failure. The scoped examples are separate from strict scores.
-/
import Harness.OwlFamilyInputs
import Harness.OwlScopedReview
import L4Factoidal.OWL.DirectTestInputs
import L4Factoidal.OWL.JointFragmentsTests
import L4Factoidal.JSON.Serialize
import L4Factoidal.OWL.MappingTaskCheck

namespace OwlHeaderReview
open L4Factoidal.RDF L4Factoidal.OWL Mapping.TaskCheck

private def reason : Obstruction → String
  | .syntax => "syntax"
  | .mapping .missingHeader => "missingHeader"
  | .mapping .ambiguousHeader => "ambiguousHeader"
  | .mapping (.importHeader _) => "importHeader"
  | .mapping .assignment => "assignment"
  | .mapping .blankNode => "blankNode"
  | .mapping .listNoSequence => "listNoSequence"
  | .mapping .list => "list"
  | .mapping .classAssignment => "classAssignment"
  | .mapping .anonymousPropertyType => "anonymousPropertyType"

/-- FailureCheck uses the same retrieval as canonical parsing,
including the root, the imported graphs and their blank scopes.
A syntax rejection is independent of the Table 5 reading. -/
private def inspect (records : List OwlProbe.ImportDoc) (c : OwlProbe.Case)
    (role text : String) : Except String (Option Finding × String × Bool × String) := do
  match OwlProbe.parseDoc role c.iri text with
  | .error e =>
    let some f := Mapping.TaskCheck.inspect (.xml text) | throw ("uncertified syntax failure " ++ e)
    return (some f,"syntax",false,e)
  | .ok xs =>
    let family ← OwlFamilyInputs.prepare records c xs
    let route := if OwlFamilyInputs.importsGraph xs then "imports" else "standalone"
    let finding := Mapping.TaskCheck.inspect (.graphs family.documents family.start)
    if finding.isSome then
      let again ← OwlFamilyInputs.prepare records c (xs.reverse ++ xs)
      unless Mapping.TaskCheck.inspect (.graphs again.documents again.start) == finding do
        throw "Order or duplication affected the finding"
    return (finding,route,family.agrees,"")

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
    unless c.normSyntax.contains "RDFXML" do continue
    let direct := c.species.contains "DL" && c.semantics.contains "DIRECT"
    let profile := c.types.contains "ProfileIdentificationTest"
    unless direct || profile do continue
    let tasks := Conformance.tasks.filter fun t => c.types.contains t.tag
    for (role,source,used) in [("premise", c.premise, tasks),
        ("conclusion", c.conclusion, tasks.filter (·.goal == some .conclusion)),
        ("nonConclusion", c.nonConclusion, tasks.filter (·.goal == some .nonConclusion)),
        ("input", c.inputOntology, [])] do
      if !(direct && !used.isEmpty) && !(profile && source.isSome) then continue
      let some text := source | throw (IO.userError s!"Missing {c.id} {role}")
      let (result,route,agree,detail) ← match inspect catalogue.imports c role text with
        | .ok r => pure r
        | .error e => throw (IO.userError s!"{c.id} {role} {e}")
      if profile then
        let evidence : L4Factoidal.JSON.Json := .object [
          ("iri",.string c.iri), ("role",.string role), ("route",.string route),
          ("reason", (result.map fun f => .string (reason f.why)).getD .null),
          ("both", (result.map fun f => .bool f.both).getD .null),
          ("agreement", .bool agree)]
        IO.println s!"PROFILE-OBSTRUCTION {evidence.toString}"
      if !direct || used.isEmpty then continue
      inputs := inputs + 1
      let family : L4Factoidal.JSON.Json := .object [
        ("iri",.string c.iri), ("id",.string c.id), ("role",.string role),
        ("route",.string route), ("agreement",.bool agree)]
      IO.println s!"TABLE5-FAMILY {family.toString}"
      if agree then agreement := agreement + 1
      else if route == "syntax" then pure ()
      else
        exceptions := (c.id,role) :: exceptions
        for task in used do
          let row : L4Factoidal.JSON.Json := .object [
            ("iri",.string c.iri), ("id",.string c.id), ("type",.string task.tag), ("role",.string role)]
          IO.println s!"TABLE5-REVIEW {row.toString}"
      let some finding := result | continue
      unless finding.both == (route == "syntax" || agree) do
        throw (IO.userError s!"Wrong scope of obstruction for {c.id} {role}")
      let reason := reason finding.why
      for task in used do
        let row : L4Factoidal.JSON.Json := .object [
          ("iri",.string c.iri), ("id",.string c.id), ("type",.string task.tag),
          ("role",.string role), ("reason",.string reason)]
        IO.println s!"UNMAPPED-INPUT {row.toString}"
      match finding.why with
      | .syntax =>
        parseErrors := parseErrors + 1
        IO.println s!"SYNTAX {c.id} {role} {detail}"
        continue
      | .mapping .missingHeader =>
        missing := missing + 1
        IO.println s!"HEADER {c.id} {role} missing ontology type"
      | .mapping .ambiguousHeader =>
        nonUnique := nonUnique + 1
        IO.println s!"HEADER {c.id} {role} no unique Table 4 match"
      | .mapping (.importHeader target) =>
        imports := imports + 1
        IO.println s!"HEADER {c.id} {role} blocked import {target.val}"
      | .mapping _ =>
        bodies := bodies + 1
        bodyTasks := (used.map fun t => (c.iri,t.tag)) ++ bodyTasks
        continue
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
