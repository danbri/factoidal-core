/-
Report the lexical prerequisites and structural checks on the same
Direct DL inputs. The family's written sources retain their headers.
Only the logical checks may use the root's collected axioms alone.
-/
import Harness.OwlCatalogue
import L4Factoidal.OWL.DirectTestInputs
import L4Factoidal.OWL.JointFamily
import L4Factoidal.JSON.Serialize

namespace OwlScopeReport
open L4Factoidal.OWL L4Factoidal.JSON

abbrev Reading := JointFamily.Reading
abbrev standalone := JointFamily.Reading.standalone

def resolved {r : Mapping.Resolve.Retrieval} {start : L4Factoidal.RDF.WfIri}
    (out : Mapping.Resolve.Result r start) : Reading :=
  JointFamily.Reading.resolved out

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

/-- These tests need only the axiom identities. For a family of mapped
documents, Result.logical_eq identifies the full axiom closure. -/
private def typing (d : Struct.Ontology) : Json :=
  let result := TypingCheck.check d
  .object [("typed", .bool result.typed), ("covered", .bool result.covered),
    ("compatible", .bool result.compatible), ("consistent", .bool result.consistent)]

private def checks (s : FamilySyntaxCheck.Report) : Json :=
  .object [("mandatory", .bool s.mandatory), ("basic", .bool s.basic),
    ("global", .bool s.globals), ("closures", .bool s.closures), ("headers", .bool s.headers),
    ("annotationNames", .bool s.annotationNames), ("arity", .bool s.arity),
    ("entities", .bool s.entities), ("topData", .bool s.topData),
    ("typing", .bool s.typing), ("definitions", .bool s.definitions),
    ("ordering", .bool s.ordering), ("simple", .bool s.simple),
    ("regular", .bool s.regular), ("anonymous", .bool s.anonymous),
    ("uniqueNames", .bool s.uniqueNames),
    ("compatibleVersions", .bool s.compatibleVersions)]

private def status : JointFamily.Status → Json
  | .certified => .string "certified"
  | .excluded => .string "excluded"
  | .pending => .string "pending"

private def membership (input : Reading) : Json :=
  let dl := input.dl
  let one := fun (p : Profiles.Profile) =>
    let ok := input.restrictions p
    Json.object [("restrictions", .bool ok), ("status", status (dl.restrict ok))]
  .object [("annotations", .array (input.annotations.map need)),
    ("annotationGrammar", .bool input.annotationGrammar), ("DL", status dl),
    ("EL", one .el), ("QL", one .ql), ("RL", one .rl)]

private def observation (input : Reading) : Json :=
  let d := input.logical
  .object [("axioms", .number (toString d.axioms.length)),
    ("requires", .array ((JointScope.requirements d).map need)),
    ("grammar", .bool (JointFragments.check d)),
    ("typing", typing d), ("family", checks input.family), ("membership", membership input),
    ("rejectedXml", .array ((JointScope.rejectedXml d).map Json.string))]

def emit (c : OwlProbe.Case) (form role : String) (input : Option Reading) : IO Unit := do
  unless c.normSyntax.contains form && required c role do return
  let row := Json.object [("iri", .string c.iri), ("syntax", .string form), ("role", .string role),
    ("reading", (input.map observation).getD .null)]
  IO.println s!"DIRECT-SCOPE {row.toString}"

end OwlScopeReport
