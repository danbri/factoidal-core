import WebState
import L4Factoidal.LWS.FileLayout

/-!
Read-only export of a closed local Foafnaut LWS pod. The caller supplies
the control files and any requested body files. The plan neither opens a
pod nor contains any operation that can update one.
-/

namespace WebLegacyProfile

open L4Factoidal.JSON
open L4Factoidal.LWS

inductive Layout where
  | snapshot
  | files
  deriving BEq, Repr

inductive Protection where
  | clear
  | sealed
  deriving BEq, Repr

structure Source where
  layout : Layout
  protection : Protection
  deriving BEq, Repr

structure Resource where
  path : String
  profilePath : (WebState.kindOf path != .other) = true
  body : ByteArray

def Resource.mediaType (_ : Resource) : String := WebState.mediaType

structure Export where
  source : Source
  resources : List Resource

structure Controls where
  metadata : Option ByteArray := none
  journal : Option ByteArray := none
  snapshot : Option ByteArray := none

def controlPaths : List String := [Files.metaPath, Files.journalPath, Files.snapshotPath]

/-- Inputs are complete LWS files. The caller must enforce the same ceiling
as it reads, before handing over the bytes. A snapshot can contain unrelated
resources and base64 framing, so its cap is separate from the export cap. -/
def controlLimit : Nat := 64 * 1024 * 1024

structure BodyRead where
  name : String
  maxBytes : Nat
  deriving BEq, Repr

structure Plan where
  private mk ::
  source : Source
  private resources : List Files.FileMeta

inductive Start where
  | ready (result : Export)
  | readBodies (plan : Plan)

private def bodyRead (m : Files.FileMeta) : Option BodyRead := do
  let file ← m.ref.file
  -- LWE1 has a 24-byte header and a 16-byte authentication tag.
  return { name := Files.bodyName file, maxBytes := m.ref.size + 40 }

def Plan.reads (plan : Plan) : List BodyRead :=
  plan.resources.filterMap bodyRead

private def isProfilePath (path : String) : Bool := WebState.kindOf path != .other

private def checkResource (path : String) (kind : ResourceKind) (mediaType : String) : Except String Unit :=
  unless kind == .dataResource && mediaType == WebState.mediaType do
    throw s!"legacy profile: unexpected kind or media type at {path}"

private def makeResource (path : String) (body : ByteArray) : Except String Resource :=
  match String.fromUTF8? body with
  | none => .error s!"legacy profile: {path} is not UTF-8"
  | some s =>
    if !(parseJson? s).isSome then .error s!"legacy profile: {path} is not JSON"
    else if h : (WebState.kindOf path != .other) = true then .ok { path, profilePath := h, body }
    else .error "legacy profile: unexpected resource path"

/-- Every exported resource has a path accepted by the native profile
model. The original bytes are held directly in `Resource.body`. -/
theorem exported_path (result : Export) (r : Resource) (_ : r ∈ result.resources) :
    (WebState.kindOf r.path != .other) = true :=
  r.profilePath

/-- Validating the JSON does not reserialise its bytes. -/
theorem makeResource_keeps_bytes {path : String} {body : ByteArray} {r : Resource}
    (h : makeResource path body = .ok r) : r.body = body := by
  unfold makeResource at h
  cases hs : String.fromUTF8? body with
  | none => simp [hs] at h
  | some s =>
    by_cases hj : (parseJson? s).isSome
    · by_cases hp : (WebState.kindOf path != .other) = true
      · simp [hs, hj, hp] at h
        cases h
        rfl
      · simp [hs, hj, hp] at h
    · simp [hs, hj] at h

private def checkExportSize (bytes : Nat) : Except String Unit :=
  unless bytes ≤ WebState.profileMaxBytes do
    throw "legacy profile: resources exceed the native profile byte limit"

private def startingProtection (key : Option ByteArray) : Protection :=
  if key.isSome then .sealed else .clear

private def beginSnapshot (key : Option ByteArray) (doc : Json) : Except String Start := do
  let some inner ← Seal.openSnapshot Seal.hacl key (some doc) |
    throw "legacy profile: snapshot absent"
  let ms ← memStateOfJson inner
  let es := ms.entries.filter (fun e => isProfilePath e.path)
  checkExportSize (es.foldl (fun n e => n + e.body.size) 0)
  let resources ← es.mapM fun e => do
    checkResource e.path e.kind e.contentType
    makeResource e.path e.body
  return .ready { source := ⟨.snapshot, startingProtection key⟩, resources }

/-- Interpret the same control files as LWS storage startup, while
refusing a damaged or unfinished journal instead of exporting only
its readable prefix. File metadata takes precedence during migration. -/
def begin (key : Option ByteArray) (controls : Controls) : Except String Start := do
  let journal := controls.journal.getD ByteArray.empty
  let metadataSize := (controls.metadata.map ByteArray.size).getD 0
  let snapshotSize := (controls.snapshot.map ByteArray.size).getD 0
  unless metadataSize + journal.size + snapshotSize ≤ controlLimit do
    throw "legacy profile: control files exceed their byte limit"
  if controls.metadata.isNone && !journal.isEmpty then
    throw "legacy profile: journal has no metadata"
  if !journal.isEmpty then
    let (_, n) := Journal.decodeFrames L4Factoidal.Crypto.sha256 journal
    unless n == journal.size do throw "legacy profile: journal has an invalid suffix"
  match ← Files.readControl Seal.hacl key controls.metadata controls.journal controls.snapshot with
  | .fresh => throw "legacy profile: no LWS storage found"
  | .migrate doc => beginSnapshot key doc
  | .files c =>
    unless c.metas.any (fun m => m.path == rootPath && m.kind == .storageRoot) do
      throw "legacy profile: files have no storage root"
    let resources := c.metas.filter (fun m => isProfilePath m.path)
    checkExportSize (resources.foldl (fun n m => n + m.ref.size) 0)
    for m in resources do
      checkResource m.path m.kind m.contentType
      if m.ref.file.isNone then throw s!"legacy profile: {m.path} has no body file"
    -- Files.readControl verified that the metadata and journal agree with the key.
    return .readBodies { source := ⟨.files, startingProtection key⟩, resources }

/-- Verify each selected body using the LWS file-name binding and digests.
The LWS body checks also used by `Files.readBodies` need no indexed HTTP
storage and no reads of unrelated resources. The key is never held by the
plan or returned in an export. -/
def finish (key : Option ByteArray) (plan : Plan) (files : Std.HashMap String ByteArray) :
    Except String Export := do
  unless plan.source.protection == startingProtection key do
    throw "legacy profile: body read key does not match the storage protection"
  let resources ← plan.resources.mapM fun m => do
    let some read := bodyRead m | throw "legacy profile: body file not planned"
    let some raw := files[read.name]? | throw s!"legacy profile: missing {read.name}"
    unless raw.size ≤ read.maxBytes do throw s!"legacy profile: {read.name} exceeds its byte limit"
    let body ← Files.unprotect Seal.hacl key read.name raw
    Files.checkBody (some L4Factoidal.Storage.BlockMerkle.pureHasher) read.name m.path
      m.ref.size m.ref.fnv m.ref.sha body
    makeResource m.path body
  return { source := plan.source, resources }

/-- Counts can be shown by a dry run. A missing snapshot means no write is
necessary. The snapshot itself is a private destination effect. -/
structure ClearImport where
  snapshot : Option String
  bookmarks : Nat
  historyDays : Nat
  changed : Nat

private def importKind (kind : WebState.Kind) : Bool :=
  kind == .bookmark || kind == .history

/-- Validate the semantic binding between a selected document and its path.
For bookmarks the URL also lets us refuse a collision between two bodies. -/
private def importIdentity (path body : String) : Except String String := do
  let some doc := WebState.parse body | throw "legacy import: invalid browsing data JSON"
  match WebState.kindOf path with
  | .bookmark =>
    let some bookmark := WebState.Bookmark.ofDoc doc | throw "legacy import: invalid bookmark"
    unless WebState.bookmarkPath bookmark.url == path do
      throw "legacy import: bookmark URL and path differ"
    return bookmark.url
  | .history =>
    let some day := doc.getString? "foafnaut:day" | throw "legacy import: no history day"
    let some ms := WebState.millisOf (day ++ "T00:00:00.000Z") | throw "legacy import: invalid history day"
    unless doc.getString? "@type" == some "foafnaut:HistoryDay" && WebState.historyPath ms == path do
      throw "legacy import: history day and path differ"
    let some (.array visits) := doc.field? "foafnaut:visit" | throw "legacy import: missing history visits"
    for node in visits do
      let some visit := WebState.Visit.ofNode node | throw "legacy import: invalid history visit"
      unless WebState.historyPath visit.time == path do
        throw "legacy import: visit is on another history day"
    return day
  | _ => throw "legacy import: unexpected browsing data path"

private def mergeImportRow (incoming : Std.HashMap String String) (old : String × String) :
    Except String (String × String) := do
  if !importKind (WebState.kindOf old.1) then return old
  let some body := incoming[old.1]? | return old
  if old.2 == body then return old
  let oldId ← importIdentity old.1 old.2
  let incomingId ← importIdentity old.1 body
  unless oldId == incomingId do throw "legacy import: conflicting browsing data identities"
  return (old.1, WebState.merge old.1 old.2 body)

theorem import_preserves_other_row (incoming : Std.HashMap String String) (path body : String)
    (outside : importKind (WebState.kindOf path) = false) :
    mergeImportRow incoming (path, body) = .ok (path, body) := by
  simp [mergeImportRow, outside]
  rfl

private def importRows (exported : Export) (includeDesktop : Bool) :
    Except String (Std.HashMap String String × List (String × String)) :=
  exported.resources.foldlM (fun (incoming, rows) r => do
    let kind := WebState.kindOf r.path
    if !(importKind kind || includeDesktop) then return (incoming, rows)
    if incoming.contains r.path then throw "legacy import: duplicate profile path"
    let some body := String.fromUTF8? r.body | throw "legacy import: invalid profile text"
    if importKind kind then
      discard (importIdentity r.path body)
    else
      let some doc := WebState.parse body | throw "legacy import: invalid desktop profile JSON"
      let expected := if kind == .settings then "foafnaut:Settings" else "foafnaut:Session"
      unless doc.getString? "@type" == some expected do
        throw "legacy import: invalid desktop profile document type"
    return (incoming.insert r.path body, (r.path, body) :: rows))
    (({} : Std.HashMap String String), ([] : List (String × String)))

private def mergedRows (incoming : Std.HashMap String String) (old rows : List (String × String)) :
    Except String (List (String × String) × List (String × String)) := do
  let updated ← old.mapM (mergeImportRow incoming)
  let oldPaths := old.foldl (fun (paths : Std.HashSet String) r => paths.insert r.1) {}
  let added := rows.reverse.filter (fun r => !oldPaths.contains r.1)
  unless (WebState.profileSnapshot (updated ++ added)).utf8ByteSize ≤ WebState.profileMaxBytes do
    throw "legacy import: merged profile exceeds byte limit"
  return (updated, added)

/-- Plan a clear-to-clear import. Sealed custody is refused before looking at any
export entries or destination. The caller must commit an offered replacement
under the destination profile lease, with the same destination bytes. -/
def planClearImport (exported : Export) (destination : String) : Except String ClearImport := do
  match exported.source.protection with
  | .sealed => throw "legacy import: sealed input requires a sealed destination"
  | .clear => pure ()
  let old ← WebState.readProfile destination
  let (incoming, rows) ← importRows exported false
  let (updated, added) ← mergedRows incoming old rows
  let changed := added.length + (old.zip updated).countP (fun p => p.1.2 != p.2.2)
  let bookmarks := rows.countP (fun r => WebState.kindOf r.1 == .bookmark)
  if changed == 0 then
    return { snapshot := none, bookmarks, historyDays := rows.length - bookmarks, changed }
  return { snapshot := some (WebState.profileSnapshot (updated ++ added)),
           bookmarks, historyDays := rows.length - bookmarks, changed }

/-- Choose the changed rows for a sealed Guest profile. Bookmarks and history
use the WebState merge. Settings and the saved session fill missing resources
only, so a retry after desktop use keeps the current preferences and tabs. -/
def planGuestImport (exported : Export) (old : List (String × String)) :
    Except String (List (String × String)) := do
  let (incoming, rows) ← importRows exported true
  let (updated, added) ← mergedRows incoming old rows
  unless updated.length + added.length ≤ 4096 do
    throw "legacy import: merged profile exceeds resource limit"
  return added ++ (old.zip updated).filterMap (fun (before, after) =>
    if before.2 == after.2 then none else some after)

private def checked : Except String α → IO α
  | .ok value => pure value
  | .error error => throw (IO.userError error)

/-- Read a closed legacy pod through a caller's read-only directory
capability. The callback must enforce each byte cap before allocating. -/
def readOffline (read : String → Nat → IO (Option ByteArray)) (keyText : Option String) : IO Export := do
  let key ← checked (keyText.mapM Seal.parseStorageKey)
  let metadata ← read Files.metaPath controlLimit
  let journal ← read Files.journalPath (controlLimit - (metadata.map ByteArray.size).getD 0)
  let used := (metadata.map ByteArray.size).getD 0 + (journal.map ByteArray.size).getD 0
  let snapshot ← read Files.snapshotPath (controlLimit - used)
  match ← checked (begin key {metadata, journal, snapshot}) with
  | .ready exported => return exported
  | .readBodies plan =>
    let raw ← plan.reads.foldlM (fun files request => do
      let some bytes ← read request.name request.maxBytes |
        throw (IO.userError s!"legacy profile: missing {request.name}")
      return files.insert request.name bytes) ({} : Std.HashMap String ByteArray)
    checked (finish key plan raw)

theorem sealed_import_never_writes (layout : Layout) (resources : List Resource) (destination : String) :
    planClearImport { source := ⟨layout, .sealed⟩, resources } destination =
      .error "legacy import: sealed input requires a sealed destination" := rfl

/-- Counts only, for analysing a synthetic export or a deliberately opened
offline source. Its bodies remain with the caller in memory. -/
def browsingDataCounts (exported : Export) : Nat × Nat :=
  (exported.resources.countP (fun r => WebState.kindOf r.path == .bookmark),
   exported.resources.countP (fun r => WebState.kindOf r.path == .history))

#print axioms import_preserves_other_row
#print axioms sealed_import_never_writes

#print axioms exported_path
#print axioms makeResource_keeps_bytes

end WebLegacyProfile
