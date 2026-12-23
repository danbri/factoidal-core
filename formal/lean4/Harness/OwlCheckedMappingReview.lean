/-
OWL 2 (2012) Direct DL. Replay each normative RDF/XML task under
two interpretations of Mapping Table 5. Resolve the supplied family
independently for each required role. The unverified catalogue and
XML readers supply inputs, never logical answers.
-/
import Harness.OwlFamilyInputs
import L4Factoidal.OWL.CheckedMappingArity

namespace OwlCheckedMappingReview
open L4Factoidal.OWL Mapping CheckedStructure Profiles.Identification

private def config (policy : Policy) : Config :=
  { policy, limits := { maxAxioms := 512, maxProposalTerms := 16384 } }

private def load (imports : List OwlProbe.ImportDoc) (c : OwlProbe.Case)
    (purpose : Purpose) : Except String Material := do
  let (role,text) := match purpose with
    | .input => ("input",c.inputOntology)
    | .premise => ("premise",c.premise)
    | .conclusion => ("conclusion",c.conclusion)
    | .nonConclusion => ("nonConclusion",c.nonConclusion)
  let some raw := text | return .missing
  let .ok g := OwlProbe.parseDoc role c.iri raw | return .xml raw
  let f ← OwlFamilyInputs.prepare imports c g
  return .graphs ⟨f.start,f.retrieval,f.documents,f.fetch_eq⟩

private def reason : TaskCheck.Obstruction → String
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

private def stage : Observation → String
  | .unknown => "unknown"
  | .mapped _ => "mapped"
  | .blocked why => reason why

private def status (x : DLObservation) : String :=
  if x.arity then "mappedArity" else stage x.observed

private def label : FirstReading → String
  | .iriOrBlank => "iriOrBlank"
  | .anyObject => "anyObject"

private def fields (r : DLReport) (t : Conformance.Task) : List String :=
  match r.answer none with
  | .error => ["error","n/a"]
  | .unknown => ["unknown","n/a"]
  | .definite b => [toString b,
      if t.isEntailment then (r.review.model.map toString).getD "unknown" else "n/a"]

private def rows (imports : List OwlProbe.ImportDoc) (c : OwlProbe.Case) :
    Except String (List String) := do
  let premise ← load imports c .premise
  let mut result := []
  for r in [FirstReading.iriOrBlank, FirstReading.anyObject] do
    let observe := Material.observeDL r ⟨imports.length + 1,256⟩
    let p := observe premise
    for t in Conformance.tasks do
      unless c.types.contains t.tag do continue
      let q ← t.goal.mapM fun role => return observe (← load imports c role)
      let a := (config .universal).requestDL p q
      let b := (config .fragments).requestDL p q
      let data := [c.id,t.tag,OwlProbe.statusOf c,label r,status p,(q.map status).getD "n/a"] ++
        fields a t ++ fields b t ++ [c.iri]
      result := String.intercalate "\t" data :: result
  return result.reverse

def review : IO Unit := do
  let some catalogue ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf"
    | throw (IO.userError "Missing OWL 2 catalogue")
  let mut jobs : Array (Task (Except String (List String))) := #[]
  for c in catalogue.cases do
    unless c.semantics.contains "DIRECT" && c.species.contains "DL" &&
        c.normSyntax.contains "RDFXML" &&
        Conformance.tasks.any (fun t => c.types.contains t.tag) do continue
    jobs := jobs.push (Task.spawn fun _ => rows catalogue.imports c)
  IO.println "ROW\tid\ttype\tstatus\ttable5\tpremise\tgoal\tuniversal\tmodelUniversal\tfragments\tmodelFragments\tiri"
  let mut total := 0
  for job in jobs do
    for row in (← IO.ofExcept job.get) do
      IO.println s!"ROW\t{row}"
      total := total + 1
  IO.println s!"Checked RDF/XML Direct DL readings = {total}"
  unless total == 770 do throw (IO.userError "Review RDF/XML Direct DL task inventory")

#eval review
end OwlCheckedMappingReview
