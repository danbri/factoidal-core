/-
Report the lexical and facet prerequisites of every required Direct
DL input. Roles and normative forms come from the catalogue. Neither
a test identifier nor an expected answer enters the scope checks.
-/
import Harness.OwlCatalogue
import L4Factoidal.OWL.DirectTestInputs
import L4Factoidal.OWL.JointFragments
import L4Factoidal.JSON.Serialize

namespace OwlScopeReport
open L4Factoidal.OWL L4Factoidal.JSON

private def need : JointScope.Requirement → Json
  | .xml s => .object [("xml", .string s)]
  | .langtag t => .object [("langtag", .string t)]
  | .patterns => .string "patterns"
  | .unsupported => .string "unsupported"

private def required (c : OwlProbe.Case) (role : String) : Bool :=
  c.semantics.contains "DIRECT" && c.species.contains "DL" &&
    Conformance.tasks.any fun t => c.types.contains t.tag &&
      (role == "premise" ||
       (role == "conclusion" && t.goal == some .conclusion) ||
       (role == "nonConclusion" && t.goal == some .nonConclusion))

private def observation (d : Struct.Ontology) : Json :=
  .object [("axioms", .number (toString d.axioms.length)),
    ("requires", .array ((JointScope.requirements d).map need)),
    ("grammar", .bool (JointFragments.check d)),
    ("rejectedXml", .array ((JointScope.rejectedXml d).map Json.string))]

def emit (c : OwlProbe.Case) (form role : String) (input : Option Struct.Ontology) : IO Unit := do
  unless c.normSyntax.contains form && required c role do return
  let row := Json.object [("iri", .string c.iri), ("syntax", .string form), ("role", .string role),
    ("reading", (input.map observation).getD .null)]
  IO.println s!"DIRECT-SCOPE {row.toString}"

end OwlScopeReport
