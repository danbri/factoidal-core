import WebLegacyProfile

/-! Synthetic integration fixture. The supplied directory must contain
the four 0.38.1 test pods and the generated `resources.json`. -/

open L4Factoidal.JSON
open WebLegacyProfile

private def resultIO (r : Except String α) : IO α :=
  match r with
  | .ok value => pure value
  | .error message => throw (IO.userError message)

private def bytesIfPresent (path : System.FilePath) : IO (Option ByteArray) := do
  if ← path.pathExists then return some (← IO.FS.readBinFile path)
  return none

private def checkFixture (root : System.FilePath) (name : String) (layout : Layout)
    (protection : Protection) (expected : List (String × ByteArray)) : IO Unit := do
  let pod := root / name / "pod"
  let key := some (ByteArray.mk (Array.replicate 32 33))
  let wrong := some (ByteArray.mk (Array.replicate 32 34))
  let correct := if protection == .sealed then key else none
  let controls : Controls := {
    metadata := ← bytesIfPresent (pod / "lws-files.json")
    journal := ← bytesIfPresent (pod / "lws-journal")
    snapshot := ← bytesIfPresent (pod / "lws-state.json")
  }
  if protection == .sealed then
    unless !(begin none controls).isOk && !(begin wrong controls).isOk do
      throw (IO.userError s!"{name}: a sealed control file accepted the wrong key")
  else
    if (begin key controls).isOk then throw (IO.userError s!"{name}: clear control file accepted a key")
  let result ← match ← resultIO (begin correct controls) with
    | .ready result => pure result
    | .readBodies plan => do
      let reads := plan.reads
      let some changed := reads.head? | throw (IO.userError "body reads missing")
      unless reads.length == expected.length do throw (IO.userError "unrelated body requested")
      let raw ← reads.foldlM (fun files read => do
        let bytes ← IO.FS.readBinFile (pod / read.name)
        pure (files.insert read.name bytes)) ({} : Std.HashMap String ByteArray)
      let original := raw[changed.name]?.getD ByteArray.empty
      let corrupted := original.set! (original.size - 1) (original[original.size - 1]! ^^^ 1)
      unless !(finish correct plan (raw.erase changed.name)).isOk &&
          !(finish correct plan (raw.insert changed.name corrupted)).isOk do
        throw (IO.userError s!"{name}: accepted missing or damaged body")
      if protection == .sealed then
        unless !(finish none plan raw).isOk && !(finish wrong plan raw).isOk do
          throw (IO.userError s!"{name}: accepted an invalid body key")
      let journal := controls.journal.getD ByteArray.empty
      unless journal.size > 0 &&
          !(begin correct {controls with journal := some (journal.push 0)}).isOk do
        throw (IO.userError s!"{name}: missing journal replay or accepted an invalid suffix")
      resultIO (finish correct plan raw)
  unless result.source == ⟨layout, protection⟩ do throw (IO.userError s!"{name}: wrong source classification")
  let actual := result.resources.map fun r => (r.path, r.body)
  unless actual.length == expected.length && expected.all (fun resource => actual.contains resource) do
    throw (IO.userError s!"{name}: profile bytes changed")
  IO.println s!"{name}: {actual.length} exact profile resources"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "pass the synthetic 0.38.1 fixture directory")
  let root := System.FilePath.mk dir
  let some (.array rows) := parseJson? (← IO.FS.readFile (root / "resources.json")) |
    throw (IO.userError "invalid fixture manifest")
  let expected ← rows.mapM fun row => do
    let some (.string path) := row.field? "path" | throw (IO.userError "missing fixture path")
    let some (.string body) := row.field? "body" | throw (IO.userError "missing fixture body")
    pure (path, body.toUTF8)
  checkFixture root "files-clear" .files .clear expected
  checkFixture root "files-sealed" .files .sealed expected
  checkFixture root "snapshot-clear" .snapshot .clear expected
  checkFixture root "snapshot-sealed" .snapshot .sealed expected
