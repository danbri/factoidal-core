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

#print axioms exported_path
#print axioms makeResource_keeps_bytes

end WebLegacyProfile
