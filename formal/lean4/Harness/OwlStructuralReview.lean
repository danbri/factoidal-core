/-
OWL 2 (2012) Direct DL. One row for each normative form of each
reasoning task. This adapter supplies no alternate serialization,
answer or ontology identifier to the semantic operations. The
catalogue and XML readers are outside their correctness theorems.
-/
import Harness.OwlStructuralInputs
import L4Factoidal.OWL.CheckedSelection

namespace OwlStructuralReview
open L4Factoidal.OWL CheckedStructure OwlStructuralInputs

-- Same proposal limits as OwlFamilyReview. They affect search only.
private def config (policy : Policy) : Config :=
  { policy, limits := { maxAxioms := 512, maxProposalTerms := 16384 } }

private def header (p : Document) (q : Option Document) : String :=
  let tags := p.prefix :: (q.toList.map (·.prefix))
  if tags.contains "invalid" then "invalid"
  else if tags.contains "tolerant" then "tolerant"
  else p.prefix

private def showAnswer (a : Option Bool) := (a.map toString).getD "unknown"

private def fields (r : Review) (t : Conformance.Task) : List String :=
  [showAnswer r.answer,
    if t.isEntailment && r.answer.isSome then showAnswer r.model else "n/a"]

private def rows (imports : List OwlProbe.ImportDoc) (c : OwlProbe.Case) (form : String) :
    List String := Id.run do
  let p := load imports c form .premise
  let mut result := []
  for t in Conformance.tasks do
    unless c.types.contains t.tag do continue
    let q := t.goal.map (load imports c form)
    let goal := q.map (·.source)
    let a := (config .universal).ask p.source goal
    let b := (config .fragments).ask p.source goal
    let data := [c.id,t.tag,form,OwlProbe.statusOf c,header p q] ++
      fields a t ++ fields b t ++ [c.iri]
    result := String.intercalate "\t" data :: result
  return result.reverse

def review : IO Unit := do
  let some catalogue ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf"
    | throw (IO.userError "Missing OWL 2 catalogue")
  let mut jobs : Array (Task (List String)) := #[]
  for c in catalogue.cases do
    unless c.semantics.contains "DIRECT" && c.species.contains "DL" &&
        Conformance.tasks.any (fun t => c.types.contains t.tag) do continue
    for form in c.normSyntax do
      unless form == "RDFXML" || form == "FUNCTIONAL" do
        throw (IO.userError s!"Unsupported normative form {form} for {c.id}")
      jobs := jobs.push (Task.spawn fun _ => rows catalogue.imports c form)
  IO.println "ROW\tid\ttype\tsyntax\tstatus\tprefix\tuniversal\tmodelUniversal\tfragments\tmodelFragments\tiri"
  let mut total := 0
  for job in jobs do
    for row in job.get do
      IO.println s!"ROW\t{row}"
      total := total + 1
  IO.println s!"Checked structural Direct DL readings = {total}"
  unless total == 488 do throw (IO.userError "Review Direct DL task inventory")

#eval review
end OwlStructuralReview
