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

private def checkImport (result : Export) (expected : List (String × ByteArray)) : IO Unit := do
  unless browsingDataCounts result == (2, 1) do
    throw (IO.userError "unexpected import preview count")
  if result.source.protection == .sealed then
    match planClearImport result "invalid destination" with
    | .error "legacy import: sealed input requires a sealed destination" => return ()
    | _ => throw (IO.userError "sealed input produced a clear destination effect")
  let selected := expected.filterMap fun (path, bytes) =>
    match WebState.kindOf path with
    | .bookmark | .history => (String.fromUTF8? bytes).map (path, ·)
    | _ => none
  let empty ← resultIO (planClearImport result "")
  let some fresh := empty.snapshot | throw (IO.userError "clear import has no destination effect")
  let freshRows ← resultIO (WebState.readProfile fresh)
  unless empty.changed == 3 && freshRows.length == 3 && selected.all freshRows.contains do
    throw (IO.userError "new clear profile did not preserve the exact selected resource bytes")

  let some (historyPath, historyBody) := selected.find? (fun row => WebState.kindOf row.1 == .history)
    | throw (IO.userError "missing day fixture")
  let some history := parseJson? historyBody | throw (IO.userError "invalid day fixture")
  let some day := history.getString? "foafnaut:day" | throw (IO.userError "missing fixture day")
  let some prior := (WebState.visits history).head? | throw (IO.userError "missing fixture visit")
  let nativeVisit : WebState.Visit := { prior with url := "https://existing.example/visit" }
  let some (tombstonePath, tombstone) := (selected.filterMap fun (path, body) => do
    guard (WebState.kindOf path == .bookmark)
    let mark ← parseJson? body >>= WebState.Bookmark.ofDoc
    guard mark.deleted
    return (path, mark)).head?
    | throw (IO.userError "missing bookmark tombstone fixture")
  let earlier := { tombstone with modified := tombstone.modified - 1, deleted := false }
  let nativeBookmark : WebState.Bookmark := { earlier with url := "https://existing.example/bookmark" }
  let nativeBookmarkPath := WebState.bookmarkPath nativeBookmark.url
  let nativeBookmarkBody := " " ++ nativeBookmark.doc.toString
  let nativeSettings := "{ \"uninterpreted\": true }"
  let nativeSession := "{ \"restore\": false }"
  let current := WebState.profileSnapshot [
    (historyPath, (WebState.historyDoc day [nativeVisit.text]).toString),
    (tombstonePath, earlier.doc.toString), (nativeBookmarkPath, nativeBookmarkBody),
    (WebState.settingsPath, nativeSettings), (WebState.sessionPath, nativeSession)]
  let merged ← resultIO (planClearImport result current)
  let some next := merged.snapshot | throw (IO.userError "non-empty import had no merge effect")
  let rows ← resultIO (WebState.readProfile next)
  unless merged.changed == 3 && rows.length == 6 &&
      rows.lookup nativeBookmarkPath == some nativeBookmarkBody &&
      rows.lookup WebState.settingsPath == some nativeSettings &&
      rows.lookup WebState.sessionPath == some nativeSession do
    throw (IO.userError "merge changed unrelated native resources")
  unless rows.lookup tombstonePath == selected.lookup tombstonePath do
    throw (IO.userError "the older live bookmark displaced a tombstone")
  let some joined := rows.lookup historyPath >>= parseJson?
    | throw (IO.userError "history was not merged")
  let visits := WebState.visits joined
  unless visits.length == 3 && visits.contains nativeVisit &&
      (WebState.visits history).all visits.contains do
    throw (IO.userError "history merge did not preserve both sides")
  let repeated ← resultIO (planClearImport result next)
  unless repeated.changed == 0 && repeated.snapshot.isNone do
    throw (IO.userError "a repeated import requested a write")
  if (planClearImport { result with resources := result.resources ++ result.resources } next).isOk then
    throw (IO.userError "duplicate legacy browsing data was admitted")
  let mismatched := result.resources.map fun r =>
    if r.path == historyPath then
      { r with body := (WebState.historyDoc "1970-01-01" [nativeVisit.text]).toString.toUTF8 }
    else r
  if (planClearImport { result with resources := mismatched } next).isOk then
    throw (IO.userError "legacy history from a different day was admitted")

private def checkGuestImport (result : Export) (expected : List (String × ByteArray)) : IO Unit := do
  let wanted := expected.filterMap fun (path, bytes) => (String.fromUTF8? bytes).map (path, ·)
  let fresh ← resultIO (planGuestImport result [])
  unless fresh.length == 5 && wanted.all fresh.contains do
    throw (IO.userError "new sealed Guest did not preserve every exact profile body")
  unless (← resultIO (planGuestImport result fresh)).isEmpty do
    throw (IO.userError "repeating the Guest import requested a write")
  let existing := [(WebState.settingsPath, "{}"), (WebState.sessionPath, "{}")]
  let writes ← resultIO (planGuestImport result existing)
  unless writes.length == 3 && existing.all (fun row => (writes.lookup row.1).isNone) do
    throw (IO.userError "Guest import requested a change to existing settings or session")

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
  checkImport result expected
  checkGuestImport result expected
  let keyText := if protection == .sealed then some (String.join (List.replicate 32 "21")) else none
  let copied ← readOffline (fun name limit => do
    let bytes ← bytesIfPresent (pod / name)
    unless (bytes.map ByteArray.size).getD 0 ≤ limit do
      throw (IO.userError "synthetic legacy read exceeds its cap")
    return bytes) keyText
  unless copied.source == result.source && (copied.resources.map fun r => (r.path, r.body)) == actual do
    throw (IO.userError "legacy offline read disagrees with the direct Lean export")
  IO.println s!"{name}: {actual.length} exact resources; browsing-data import policy passed"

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
