/-
W3C RDF 1.2 Semantics, dedicated runner.

The pinned rdf12/rdf-semantics/manifest.ttl lists 29 active entries.
It also describes opaque-iri but comments it out of mf:entries. Run
the included RDF 1.1 suite separately under its own edition, as in
tools/check-w3c-semantics.sh.

Harness.Run selects the edition and the effective recognition set from
the syntax mode, mf:entailmentRegime and mf:recognizedDatatypes.
All mf:unrecognizedDatatypes lists in this fixture are empty. A future
manifest with a populated list would need explicit handling.

From formal/lean4 run `lake exe l4rdf-semantics [manifest.ttl]`.
-/
import Harness.Run
import Harness.Fixtures

open L4Factoidal.Syntax (Mode)

namespace Harness

/-- Root-relative default, resolved via `Harness.Fixtures.fixtureArgOr`
so the same binary runs from the repository root or from
`formal/lean4` (this task's two required invocation directories). -/
def rdfSemanticsDefaultManifest : String :=
  "third_party/testing/w3c/rdf/rdf12/rdf-semantics/manifest.ttl"

/-- Run the rdf-semantics manifest end to end: load it, dispatch every
entry through `Harness.runTest` under `Mode.rdf12`, print one outcome
line per test (`Outcome.line`), the score-line grammar (`Score.line`)
and the `HARNESS-DIAG` line (`Diag.line`) so a silently-empty walk
cannot read as green, and return the process exit code. -/
def runRdfSemantics (path : System.FilePath) : IO UInt32 := do
  let label := "rdf-semantics"
  match ← loadManifest path with
  | none =>
      IO.println (Score.line label {})
      IO.println (Diag.line label { noManifest := 1 })
      IO.println s!"  (manifest not found: {path} — run tools/ensure-test-env.sh)"
      return 1
  | some (.error e) =>
      IO.println (Score.line label {})
      IO.println (Diag.line label { noManifest := 1 })
      IO.println s!"  (manifest did NOT parse: {e})"
      return 1
  | some (.ok (tests, assumedBase)) =>
      let abs := (← IO.FS.realPath path).toString
      let manifestDir := dirname abs
      IO.println s!"# {label}: {tests.length} entries, RDF 1.2, mf:assumedTestBase {assumedBase}"
      let mut score : Score := {}
      let mut diag : Diag := { zeroTests := if tests.isEmpty then 1 else 0 }
      let gspStore ← IO.mkRef L4Factoidal.SPARQL.GraphStore.GraphStore.empty
      for tc in tests do
        let r ← runTest Mode.rdf12 assumedBase manifestDir gspStore tc
        score := score.bump r.outcome
        diag := { diag with
                  budgetExceeded := diag.budgetExceeded + (if r.budgetExceeded then 1 else 0),
                  rowsCompared := diag.rowsCompared + r.rowsCompared,
                  triplesCompared := diag.triplesCompared + r.triplesCompared,
                  gspSeeded := diag.gspSeeded + (if r.gspSeeded then 1 else 0) }
        IO.println (Outcome.line tc.name r.outcome)
      IO.println (Score.line label score)
      IO.println (Diag.line label diag)
      return (if score.fail == 0 then 0 else 1)

end Harness

def main (args : List String) : IO UInt32 := do
  let path ← Harness.fixtureArgOr args.head? Harness.rdfSemanticsDefaultManifest
  Harness.runRdfSemantics (System.FilePath.mk path)
