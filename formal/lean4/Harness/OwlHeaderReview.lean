/-
Check necessary header conditions on the pinned Direct DL inputs.
Run from formal/lean4 with the catalogue and header modules built.

The executable checks concern parsed graphs. A syntax error, a missing
retrieval and a refusal by an incomplete reader do not themselves certify
a header failure. This review supplies no answers to reasoning tasks.
-/
import Harness.OwlCatalogue
import L4Factoidal.OWL.DirectTestInputs
import L4Factoidal.OWL.MappingHeaderFailureCheck

namespace OwlHeaderReview
open L4Factoidal.RDF L4Factoidal.OWL Mapping.HeaderFailureCheck

private def iri (s : String) : Except String WfIri :=
  if h : isIri s then .ok ⟨s,h⟩ else .error ("invalid fixture IRI " ++ s)

/-- Same access keys as OwlMappingReview. Only explicitly linked wrapper
records can supply a target. Never infer aliases from an ontology name. -/
private def retrieval (records : List OwlProbe.ImportDoc) (c : OwlProbe.Case) (g : FiniteGraph) :
    Except String Fetch := do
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
  return fun i => docs.lookup i

private inductive Result where
  | syntax (message : String)
  | missing
  | noUnique
  | directImport (target : WfIri)
  | noFinding

private def inspect (records : List OwlProbe.ImportDoc) (c : OwlProbe.Case)
    (role text : String) : Except String Result := do
  match OwlProbe.parseDoc role c.iri text with
  | .error e => return .syntax e
  | .ok xs =>
    let g := FiniteGraph.ofList (xs.prefixBnodes "root_")
    let fetch ← retrieval records c g
    if blocked fetch g then return if headerless g then .missing else .noUnique
    if !c.imports.isEmpty then
      if let some i := blockedImport fetch g then return .directImport i
    return .noFinding

private def review : IO Unit := do
  let some catalogue ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf"
    | throw (IO.userError "Cannot read OWL catalogue")
  let mut inputs := 0
  let mut parseErrors := 0
  let mut missing := 0
  let mut nonUnique := 0
  let mut imports := 0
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
      let result ← match inspect catalogue.imports c role text with
        | .ok r => pure r
        | .error e => throw (IO.userError s!"{c.id} {role} {e}")
      match result with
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
  if inputs != 385 || parseErrors != 1 || missing != 3 || nonUnique != 1 || imports != 2 || count != 7 then
    throw (IO.userError "Unexpected Direct DL header findings")

#eval review
end OwlHeaderReview
