/-
OWL 2 Direct DL (2012). One row for each reasoning task with a
normative Functional-Style Syntax input. Keep the two reader policies,
the required roles and the structural review's raw answers separate.
The catalogue reader supplies the texts. It never supplies a verdict.
-/
import Harness.OwlCatalogue
import L4Factoidal.OWL.Conformance
import L4Factoidal.OWL.FunctionalReview

namespace OwlFunctionalReview
open L4Factoidal.OWL Profiles.Identification

private def document (c : OwlProbe.Case) : Purpose → Option String
  | .premise => c.fsPremiseText
  | .conclusion => c.fsConclusionText
  | .nonConclusion => c.fsNonConclusionText
  | .input => none

private def finding (mode : FS.Prefix.Mode) (text : Option String) : String :=
  match text.bind (FunctionalCheck.review mode) with
  | some (.mandatory .names) => "names"
  | some (.mandatory .typing) => "typing"
  | some .xml => "xml"
  | none => "open"

private def fields (c : OwlProbe.Case) (t : Conformance.Task)
    (mode : FS.Prefix.Mode) : List String :=
  [finding mode (document c .premise),
   (t.goal.map fun role => finding mode (document c role)).getD "n/a"]

def review : IO Unit := do
  let some catalogue ← OwlProbe.readCatalog "../../third_party/testing/owl/all.rdf"
    | throw (IO.userError "Missing OWL 2 catalogue")
  IO.println "ROW\tid\ttype\tstatus\tpremiseStrict\tgoalStrict\tpremiseTolerant\tgoalTolerant\tiri"
  let mut total := 0
  for c in catalogue.cases do
    unless c.semantics.contains "DIRECT" && c.species.contains "DL" &&
      c.normSyntax.contains "FUNCTIONAL" do continue
    for t in Conformance.tasks do
      unless c.types.contains t.tag do continue
      let data := [c.id,t.tag,OwlProbe.statusOf c] ++ fields c t .strict ++
        fields c t .tolerant ++ [c.iri]
      IO.println ("ROW\t" ++ String.intercalate "\t" data)
      total := total + 1
  IO.println s!"Checked Functional Syntax Direct DL tasks = {total}"
  unless total == 103 do throw (IO.userError "Review Functional Syntax Direct DL task inventory")

#eval review
end OwlFunctionalReview
