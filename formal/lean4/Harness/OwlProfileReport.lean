/-
Profile identification concerns whole tests. Report every normative
document, including unavailable readings, before looking up labels.
The independent audit checks the input keys against all.rdf.
-/
import Harness.OwlScopeReport
import L4Factoidal.OWL.FunctionalSyntax
import L4Factoidal.OWL.JointIdentification

namespace OwlProfileReport
open L4Factoidal.OWL L4Factoidal.JSON JointFamily

private structure Row where
  form : String
  role : String
  input : Option Reading

private def Row.json (r : Row) : Json :=
  .object [("syntax", .string r.form), ("role", .string r.role),
    ("reading", (r.input.map OwlScopeReport.observation).getD .null)]

private def report (c : OwlProbe.Case) (rows : List Row) : Json :=
  let result := fun (f : Reading → Status) =>
    OwlScopeReport.status (JointIdentification.aggregate (rows.map fun r => r.input.map f))
  .object [("iri", .string c.iri), ("inputs", .array (rows.map Row.json)),
    ("DL", result Reading.dl), ("EL", result (·.profile .el)),
    ("QL", result (·.profile .ql)), ("RL", result (·.profile .rl))]

def emit (c : OwlProbe.Case) (mapped : List (String × Option Reading)) : IO Unit := do
  unless c.types.contains "ProfileIdentificationTest" do return
  let mut rows : Array Row := #[]
  if c.normSyntax.contains "RDFXML" then
    for (role,input) in mapped do
      rows := rows.push ⟨"RDFXML",role,input⟩
  if c.normSyntax.contains "FUNCTIONAL" then
    for (role,text) in [("premise",c.fsPremiseText),("conclusion",c.fsConclusionText),
        ("nonConclusion",c.fsNonConclusionText)] do
      if let some source := text then
        let d := if c.imports.isEmpty then (FS.parseOntology source).bind Reading.standalone else none
        rows := rows.push ⟨"FUNCTIONAL",role,d⟩
  IO.println s!"PROFILE-FAMILY {(report c rows.toList).toString}"

end OwlProfileReport
