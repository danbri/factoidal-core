import WebRuntimeSettings
import WebFeeds
import L4Factoidal.JSON.Parser
import L4Factoidal.JSON.Serialize
import L4Factoidal.WHATWG.Encoding.Sniff
import L4Factoidal.WebAudio.Sound

/-! Browser state: bookmarks, history, settings and open tabs, as Linked Web Storage
resources (design record: docs/designissues/2026-11-08-browser-state-lws.md).

Lean decides every resource: its path in the storage, its JSON-LD text, how two copies
merge, what a sync sends each way, which origins a sync may reach, and the pages
`foafnaut://bookmarks` and `foafnaut://history`. The host only carries bytes: to a local LWS
server on 127.0.0.1 (the native browser), to IndexedDB (the Hub), and to a remote pod.

Vocabulary: schema.org where it fits (`BookmarkAction`, `ViewAction`, `WebPage`, `url`,
`name`, `keywords`, `startTime`, `dateModified`), and a small `foafnaut:` namespace for
the rest (`Settings`, `Session`, `HistoryDay`, `visit`, `from`, `theme`, `textZoom`,
`classicUI`, `liberal`, `permitAudio`, `font`, `fontFallback`, `remotePod`, `tab`, `activeTab`, `scroll`, `deleted`).

Merge rules:
* history: one resource per UTC day; its visits are a set. Merge is set union of the
  canonical visit texts (`union`): commutative and idempotent for every input
  (`union_comm`, `union_self`), and nothing is lost (`mem_union`).
* bookmarks and settings: last writer wins per resource, by `dateModified`, then by the
  text (`lww`): commutative and idempotent (`lww_comm`, `lww_self`). A removed bookmark
  is a resource with `foafnaut:deleted true`, so a removal also syncs.
* open tabs (`session.jsonld`) belong to one device and do not sync. -/
namespace WebState
open L4Factoidal
open L4Factoidal.JSON (Json)

/-! ## Sets of texts, and last writer wins -/

/-- The union of two lists in `compare` order: equal heads are kept once. On two strictly
increasing lists it is their set union, strictly increasing. -/
def union : List String → List String → List String
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys =>
    match compare x y with
    | .lt => x :: union xs (y :: ys)
    | .gt => y :: union (x :: xs) ys
    | .eq => x :: union xs ys
termination_by xs ys => xs.length + ys.length

private theorem compare_swap' (a b : String) : compare b a = (compare a b).swap :=
  Std.OrientedCmp.eq_swap

private theorem eq_of_compare' {a b : String} (h : compare a b = .eq) : a = b :=
  Std.LawfulEqCmp.eq_of_compare h

private theorem compare_self' (a : String) : compare a a = .eq :=
  Std.ReflCmp.compare_self

theorem union_nil_right (xs : List String) : union xs [] = xs := by
  cases xs <;> simp [union]

/-- History merge does not depend on which side is local. -/
theorem union_comm : ∀ (xs ys : List String), union xs ys = union ys xs
  | [], ys => by rw [union_nil_right]; simp [union]
  | x :: xs, [] => by simp [union]
  | x :: xs, y :: ys => by
    have hs := compare_swap' x y
    cases h : compare x y with
    | lt =>
      rw [h] at hs
      simp only [union, h, hs, Ordering.swap]
      rw [union_comm xs (y :: ys)]
    | gt =>
      rw [h] at hs
      simp only [union, h, hs, Ordering.swap]
      rw [union_comm (x :: xs) ys]
    | eq =>
      have e := eq_of_compare' h
      subst e
      simp only [union, compare_self']
      rw [union_comm xs ys]
termination_by xs ys => xs.length + ys.length

/-- Merging a history with itself changes nothing. -/
theorem union_self : ∀ (xs : List String), union xs xs = xs
  | [] => by simp [union]
  | x :: xs => by simp only [union, compare_self']; rw [union_self xs]

/-- No visit is lost and none is made up. -/
theorem mem_union : ∀ (a : String) (xs ys : List String), a ∈ union xs ys ↔ a ∈ xs ∨ a ∈ ys
  | a, [], ys => by simp [union]
  | a, x :: xs, [] => by simp [union]
  | a, x :: xs, y :: ys => by
    have ih1 := mem_union a xs (y :: ys)
    have ih2 := mem_union a (x :: xs) ys
    have ih3 := mem_union a xs ys
    cases h : compare x y with
    | lt => simp only [union, h, List.mem_cons] at ih1 ih2 ih3 ⊢; grind
    | gt => simp only [union, h, List.mem_cons] at ih1 ih2 ih3 ⊢; grind
    | eq =>
      have e := eq_of_compare' h
      subst e
      simp only [union, compare_self', List.mem_cons] at ih1 ih2 ih3 ⊢; grind
termination_by _ xs ys => xs.length + ys.length

/-- Last writer wins on (dateModified, text); the text breaks a tie, so both sides pick
the same copy. -/
def lww (a b : String × String) : String × String :=
  match compare a.1 b.1 with
  | .lt => b
  | .gt => a
  | .eq => if compare a.2 b.2 == .lt then b else a

theorem lww_comm (a b : String × String) : lww a b = lww b a := by
  have h1 := compare_swap' a.1 b.1
  cases h : compare a.1 b.1 with
  | lt => rw [h] at h1; simp [lww, h, h1, Ordering.swap]
  | gt => rw [h] at h1; simp [lww, h, h1, Ordering.swap]
  | eq =>
    rw [h] at h1
    have e1 := eq_of_compare' h
    have h2 := compare_swap' a.2 b.2
    cases g : compare a.2 b.2 with
    | lt => rw [g] at h2; simp [lww, h, h1, Ordering.swap, g, h2]
    | gt => rw [g] at h2; simp [lww, h, h1, Ordering.swap, g, h2]
    | eq =>
      have e2 := eq_of_compare' g
      have : a = b := Prod.ext e1 e2
      subst this; rfl

theorem lww_self (a : String × String) : lww a a = a := by
  simp [lww]

/-- A JSON text, read by Factoidal's JSON parser. -/
def parse (s : String) : Option Json := JSON.parseJson? s

/-! ## Time and names -/

private def pad (width n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width - s.length) '0') ++ s

/-- Year, month and day of a count of days since 1970-01-01 (proleptic Gregorian). -/
def civil (days : Nat) : Nat × Nat × Nat :=
  let z := days + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then yoe + era * 400 + 1 else yoe + era * 400, m, d)

/-- The UTC day of a time in milliseconds, `YYYY-MM-DD`. -/
def dayOf (ms : Nat) : String :=
  let (y, m, d) := civil (ms / 86400000)
  s!"{pad 4 y}-{pad 2 m}-{pad 2 d}"

/-- An `xsd:dateTime` in UTC with milliseconds. Same width for years 0 to 9999, so the
texts sort as the times do. -/
def isoOf (ms : Nat) : String :=
  let r := ms % 86400000
  s!"{dayOf ms}T{pad 2 (r / 3600000)}:{pad 2 (r / 60000 % 60)}:{pad 2 (r / 1000 % 60)}.{pad 3 (r % 1000)}Z"

/-- The time of the last pod sync try for Settings (issue 1500), `YYYY-MM-DD HH:MM UTC`, or "" for
no try (0). Settings shows it beside the last fact, so an old failure is not read as a new one. -/
def podTryLabel (ms : Nat) : String :=
  if ms == 0 then "" else
  let r := ms % 86400000
  s!"{dayOf ms} {pad 2 (r / 3600000)}:{pad 2 (r / 60000 % 60)} UTC"

#guard podTryLabel 0 == ""
#guard podTryLabel 1794102985123 == "2026-11-08 01:56 UTC"

#guard isoOf 0 == "1970-01-01T00:00:00.000Z"
#guard isoOf 951782400000 == "2000-02-29T00:00:00.000Z"
#guard isoOf 1794102985123 == "2026-11-08T01:56:25.123Z"
#guard isoOf 253402300799000 == "9999-12-31T23:59:59.000Z"
#guard dayOf 1794102985123 == "2026-11-08"

/-- FNV-1a, 64 bits, over the UTF-8 bytes: the stable name of a bookmark's resource. -/
def fnv1a (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037

private def hex16 (v : UInt64) : String :=
  let digits := "0123456789abcdef".toList
  String.ofList ((List.range 16).reverse.map fun i => digits[(v.toNat >>> (4 * i)) % 16]!)

#guard hex16 (fnv1a "") == "cbf29ce484222325"
#guard hex16 (fnv1a "a") == "af63dc4c8601ec8c"

/-! ## Where each resource goes -/

def root : String := "/foafnaut/"
def bookmarksDir : String := root ++ "bookmarks/"
def historyDir : String := root ++ "history/"
def settingsPath : String := root ++ "settings.jsonld"
def sessionPath : String := root ++ "session.jsonld"
/-- The list of feeds of the new tab page (`WebFeeds`); it syncs, and lives in the pod when one
is set. -/
def feedsPath : String := root ++ "feeds.jsonld"
/-- The last good items of each feed; a cache of this device, never synced. -/
def feedCachePath : String := root ++ "feed-cache.jsonld"
def containers : List String := [root, bookmarksDir, historyDir]
def mediaType : String := "application/ld+json"

def bookmarkPath (url : String) : String := bookmarksDir ++ hex16 (fnv1a url) ++ ".jsonld"
def historyPath (ms : Nat) : String := historyDir ++ dayOf ms ++ ".jsonld"

inductive Kind where
  | bookmark | history | settings | session | feeds | feedCache | other
  deriving BEq, Repr

private def isName (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => c.isAlphanum || c == '-' || c == '.' || c == '_') && !(s.startsWith ".")

def kindOf (path : String) : Kind :=
  if path == settingsPath then .settings
  else if path == sessionPath then .session
  else if path == feedsPath then .feeds
  else if path == feedCachePath then .feedCache
  else if path.startsWith bookmarksDir && path.endsWith ".jsonld" && isName (path.drop bookmarksDir.length).toString then .bookmark
  else if path.startsWith historyDir && path.endsWith ".jsonld" && isName (path.drop historyDir.length).toString then .history
  else .other

/-- Bookmarks, history and settings go to every copy of the storage; open tabs stay. -/
def syncs (path : String) : Bool :=
  match kindOf path with | .bookmark | .history | .settings | .feeds => true | _ => false

#guard kindOf (bookmarkPath "https://example.org/") == .bookmark
#guard kindOf (historyPath 0) == .history && historyPath 0 == "/foafnaut/history/1970-01-01.jsonld"
#guard kindOf "/foafnaut/bookmarks/../settings.jsonld" == .other
#guard kindOf "/foafnaut/bookmarks/sub/x.jsonld" == .other
#guard !syncs sessionPath && syncs settingsPath && syncs feedsPath && !syncs feedCachePath

/-- How the host writes a path: the URL, its container and the name to create it under,
and the containers to make first when it is missing (from the top down). -/
def writePlan (base path : String) : Json :=
  let parts := (path.splitOn "/").filter (· != "")
  let dirs := (List.range parts.length).map fun i => "/" ++ String.join ((parts.take i).map (· ++ "/"))
  let parent := dirs.getLast?.getD "/"
  let slug := parts.getLast?.getD ""
  let url := fun (p : String) => base ++ (p.drop 1).toString
  .object [("path", .string path), ("url", .string (url path)), ("parent", .string (url parent)),
    ("slug", .string slug), ("mediaType", .string mediaType),
    ("containers", .array ((dirs.drop 1).map fun d =>
      let ps := (d.splitOn "/").filter (· != "")
      .object [("url", .string (url d)), ("parent", .string (url ("/" ++ String.join ((ps.dropLast).map (· ++ "/"))))),
        ("slug", .string (ps.getLast?.getD ""))]))]

#guard (writePlan "http://127.0.0.1:9/" "/foafnaut/history/2026-11-08.jsonld").toString ==
  "{\"path\":\"/foafnaut/history/2026-11-08.jsonld\",\"url\":\"http://127.0.0.1:9/foafnaut/history/2026-11-08.jsonld\",\"parent\":\"http://127.0.0.1:9/foafnaut/history/\",\"slug\":\"2026-11-08.jsonld\",\"mediaType\":\"application/ld+json\",\"containers\":[{\"url\":\"http://127.0.0.1:9/foafnaut/\",\"parent\":\"http://127.0.0.1:9/\",\"slug\":\"foafnaut\"},{\"url\":\"http://127.0.0.1:9/foafnaut/history/\",\"parent\":\"http://127.0.0.1:9/foafnaut/\",\"slug\":\"history\"}]}"

/-! ## The JSON-LD text of each resource -/

def schema : String := "https://schema.org/"
def ns : String := "https://danbri.github.io/factoidal/ns/foafnaut#"

def context : Json :=
  .object [("@vocab", .string schema), ("foafnaut", .string ns),
    ("xsd", .string "http://www.w3.org/2001/XMLSchema#"),
    ("url", .object [("@type", .string "@id")]),
    ("startTime", .object [("@type", .string "xsd:dateTime")]),
    ("dateModified", .object [("@type", .string "xsd:dateTime")]),
    ("foafnaut:from", .object [("@type", .string "@id")]),
    ("foafnaut:remotePod", .object [("@type", .string "@id")]),
    ("foafnaut:visit", .object [("@container", .string "@set")]),
    ("foafnaut:tab", .object [("@container", .string "@list")]),
    ("keywords", .object [("@container", .string "@set")])]

private def num (n : Nat) : Json := .number (toString n)
private def str (j : Json) (key : String) (fallback := "") : String :=
  match j.field? key with | some (.string s) => s | _ => fallback
private def natField (j : Json) (key : String) (fallback := 0) : Nat :=
  match j.field? key with | some (.number n) => n.toNat?.getD fallback | _ => fallback
private def strings (j : Json) (key : String) : List String :=
  match j.field? key with
  | some (.array items) => items.filterMap fun | .string s => some s | _ => none
  | some (.string s) => [s]
  | _ => []
private def obj (j : Json) (key : String) : Json := (j.field? key).getD (.object [])

def document (type : String) (members : List (String × Json)) : Json :=
  .object ([("@context", context), ("@id", .string ""), ("@type", .string type)] ++ members)

def page (url title : String) : Json :=
  .object ([("@type", .string "WebPage"), ("url", .string url)] ++ (if title.isEmpty then [] else [("name", .string title)]))

/-! ### History -/

structure Visit where
  url : String
  title : String := ""
  /-- The page the link was followed from, or "". -/
  «from» : String := ""
  /-- Milliseconds since 1970. -/
  time : Nat
  deriving BEq, Repr

/-- The visit node. Its compact text is the element of the day's set; it starts with the
time, so the set's order is the time order. -/
def Visit.node (v : Visit) : Json :=
  .object ([("startTime", .string (isoOf v.time)), ("@type", .string "ViewAction"), ("object", page v.url v.title)] ++
    (if v.«from».isEmpty then [] else [("foafnaut:from", .string v.«from»)]))

def Visit.text (v : Visit) : String := v.node.toString

/-- Milliseconds of an `isoOf` text, or none for another text. -/
def millisOf (iso : String) : Option Nat := do
  let cs := iso.toList
  guard (cs.length == 24 && cs[4]? == some '-' && cs[10]? == some 'T' && cs[23]? == some 'Z')
  let n := fun (a b : Nat) => (String.ofList ((cs.drop a).take (b - a))).toNat?
  let y ← n 0 4; let m ← n 5 7; let d ← n 8 10
  let hh ← n 11 13; let mm ← n 14 16; let ss ← n 17 19; let ms ← n 20 23
  guard (1970 ≤ y && 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ 31 && hh < 24 && mm < 60 && ss < 60)
  -- Days from civil (the inverse of `civil`).
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' - era * 400
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  let days := era * 146097 + doe - 719468
  let t := ((days * 24 + hh) * 60 + mm) * 60 + ss
  let back := t * 1000 + ms
  guard (isoOf back == iso)
  return back

#guard millisOf "2026-11-08T01:56:25.123Z" == some 1794102985123
#guard millisOf "2000-02-30T00:00:00.000Z" == none

def Visit.ofNode (j : Json) : Option Visit := do
  let time ← millisOf (str j "startTime")
  let p := obj j "object"
  let url := str p "url"
  guard (!url.isEmpty)
  return { url, title := str p "name", «from» := str j "foafnaut:from", time }

/-- The canonical set of a day's visits: each node read and written again, in order, once. -/
def visitSet (doc : Json) : List String :=
  let nodes := match doc.field? "foafnaut:visit" with | some (.array items) => items | some n => [n] | none => []
  nodes.foldl (fun acc n => match Visit.ofNode n with | some v => union acc [v.text] | none => acc) []

def historyDoc (day : String) (texts : List String) : Json :=
  document "foafnaut:HistoryDay" [("foafnaut:day", .string day),
    ("foafnaut:visit", .array (texts.filterMap parse))]

def visits (doc : Json) : List Visit :=
  (visitSet doc).filterMap fun t => parse t >>= Visit.ofNode

/-! ### Bookmarks -/

structure Bookmark where
  url : String
  title : String := ""
  tags : List String := []
  added : Nat
  modified : Nat
  deleted : Bool := false
  deriving BEq, Repr

def Bookmark.doc (b : Bookmark) : Json :=
  document "BookmarkAction" ([("object", page b.url b.title),
    ("keywords", .array (b.tags.map .string)), ("startTime", .string (isoOf b.added)),
    ("dateModified", .string (isoOf b.modified))] ++ (if b.deleted then [("foafnaut:deleted", .bool true)] else []))

def Bookmark.ofDoc (j : Json) : Option Bookmark := do
  guard (str j "@type" == "BookmarkAction")
  let p := obj j "object"
  let url := str p "url"
  guard (!url.isEmpty)
  let added ← millisOf (str j "startTime")
  let modified ← millisOf (str j "dateModified")
  return { url, title := str p "name", tags := strings j "keywords", added, modified,
           deleted := match j.field? "foafnaut:deleted" with | some (.bool true) => true | _ => false }

/-! ### Feeds of the new tab page (`WebFeeds`) -/

/-- The list of feeds: a schema.org `ItemList` of `DataFeed`s, with `dateModified` for the merge
of two copies (last writer wins, `merge`). -/
def feedsDoc (feeds : List (String × String)) (modified : Nat) : Json :=
  document "ItemList" [("itemListElement", .array (feeds.map fun (u, n) =>
      .object ([("@type", .string "DataFeed"), ("url", .string u)] ++ (if n.isEmpty then [] else [("name", .string n)])))),
    ("dateModified", .string (isoOf modified))]

/-- The feeds of the resources: the list resource, else the defaults (`WebFeeds.defaults`). An
empty list resource is an empty list: removed defaults do not come back. -/
def feedsOf (resources : List (String × String)) : List (String × String) :=
  match resources.lookup feedsPath >>= parse with
  | some doc => WebFeeds.listOf doc
  | none => WebFeeds.defaults

def feedCacheDoc (cache : List WebFeeds.Cached) : Json :=
  document "foafnaut:FeedCache" [("feeds", .array (cache.map (·.json)))]

def feedCacheOf (resources : List (String × String)) : List WebFeeds.Cached :=
  ((resources.lookup feedCachePath >>= parse).map WebFeeds.cacheOf).getD []

#guard feedsOf [(feedsPath, (feedsDoc [] 0).toString)] == [] && feedsOf [] == WebFeeds.defaults
#guard feedsOf [(feedsPath, (feedsDoc [("https://a.test/rss", "A")] 0).toString)] == [("https://a.test/rss", "A")]

/-! ### Settings and open tabs -/

structure Settings where
  theme : String := "next"
  /-- Text size in percent; the browsers start at 150. -/
  textZoom : Nat := 150
  /-- The backing scale at which an explicit native text zoom was chosen. -/
  textZoomUnit : Option Nat := none
  /-- The classic chrome, always full (owner, 2026-11-08: on by default). Off, the chrome
  folds to the domain as the page scrolls down. -/
  classicUI : Bool := true
  /-- The page script engine (`WebRenderScript.engines`: "bubblepop", "quickjs", "none"); ""
  for the host's default (`WebRenderScript.defaultEngine`). -/
  scripts : String := ""
  /-- Liberal mode (`WebAccept`, the Settings checkbox "Be liberal in what we accept"): on
  (owner, 2026-11-09) unless a settings document says false. -/
  liberal : Bool := true
  /-- The Settings switch "Let pages start sound before I use them", the saved form of
  `--dangerously-permit-audio` (owner, 2026-11-26; `Risk.audioWithoutActivation`): off unless a
  settings document says true. The window warns when it reads it on. -/
  permitAudio : Bool := false
  /-- How a page that declares no encoding is read (`WHATWG.Encoding.Sniff.Fallback`):
  "" (detect, the default), "detect", "locale" or an encoding's name. -/
  encoding : String := ""
  /-- The search engine chosen in Settings (`WebRoute.searchSetting`: an engine's id or an
  address with `%s`); "" until the person chooses one (owner, 2026-11-16: no default). -/
  search : String := ""
  fonts : List String := []
  fallback : List String := []
  remotePod : String := ""
  /-- The source of TLS trust anchors of the iOS host (owner, 2026-12-06: "2A with B also
  implemented and selectable in Settings"): "" or "platform" (Apple SecTrust and the system
  trust store, the default), "webpki" (the Mozilla root list in the app). -/
  tlsRoots : String := ""
  /-- Boring mode (owner, 2026-12-07: "First option in Settings should be: Boring mode: on. This
  will try to replicate common/default browser experience especially webkit on ios, Tor/Firefox in
  deaktop."): on unless a settings document says false. Decisions that have a common convention
  read it (`desktopRuntimeFields`, the touch link menu `WebShell.touchPopupItems`). -/
  boringMode : Bool := true
  /-- The sound setting (issue https://github.com/danbri/factoidal-core/issues/1528; owner,
  2026-12-08: "a simple SETTING for muted"): on unless a settings document says false. The host
  gives it to the engine (op `sound`); with it off the audio sink gets silence
  (`L4Factoidal.WebAudio.Sound.gate`). -/
  sound : Bool := true
  /-- The text size of a site that has none of its own, in percent (a Safari step,
  `WebSelection.safariSteps`; issue https://github.com/danbri/factoidal-core/issues/1568). -/
  textSize : Nat := 100
  /-- The text size of each website (its host name), as Safari keeps it: set by a pinch. -/
  siteTextSizes : List (String × Nat) := []
  /-- The toolbar size in percent, 100 to 200 (`WebShell.toolbarSizeSetting`; issue
  https://github.com/danbri/factoidal-core/issues/1609). -/
  toolbarSize : Nat := 100
  /-- "Haptics: on" (issue 1609): off unless a settings document says true. -/
  haptics : Bool := false
  modified : Nat := 0
  deriving BEq, Repr

/-- Change only the runtime choices of a settings value. Other fields, including
its timestamp, are supplied by the existing stateSettings transaction. -/
def Settings.runtimeEdit (settings : Settings) (scripts : Option String)
    (permitAudio : Option Bool) : Settings :=
  { settings with
    scripts := scripts.getD settings.scripts
    permitAudio := permitAudio.getD settings.permitAudio }

/-- Kind: preservation.
Says: a runtime-choice edit changes no other Settings field; putting the old two
runtime fields back recovers the entire original value.
Does not say: that a native profile write is atomic, or that it preserves unknown
JSON-LD properties outside the Settings schema. -/
theorem Settings.runtimeEdit_preserves (settings : Settings) (scripts : Option String)
    (permitAudio : Option Bool) :
    { (settings.runtimeEdit scripts permitAudio) with
      scripts := settings.scripts, permitAudio := settings.permitAudio } = settings := by
  cases settings
  rfl

#print axioms Settings.runtimeEdit_preserves

/-- A search setting as stored: printable ASCII, at most 512 characters, else "". The engine
reads it again with `WebRoute.searchSetting` before any use. -/
def searchStored (v : String) : String :=
  if v.length ≤ 512 && v.toList.all (fun c => c.toNat > 32 && c.toNat < 127) then v else ""

/-- A TLS trust anchor setting as stored: "platform", "webpki", else "" (the default). -/
def tlsRootsSetting (v : String) : String :=
  if v == "platform" || v == "webpki" then v else ""

/-- The trust anchor source that a host uses for a stored setting: "platform" unless "webpki". -/
def tlsRootsUsed (v : String) : String := if tlsRootsSetting v == "webpki" then "webpki" else "platform"

#guard tlsRootsSetting "webpki" == "webpki" && tlsRootsSetting "other" == "" && tlsRootsUsed "" == "platform"

def Settings.doc (s : Settings) : Json :=
  document "foafnaut:Settings" ([("foafnaut:theme", .string s.theme), ("foafnaut:textZoom", num s.textZoom),
    ("foafnaut:classicUI", .bool s.classicUI), ("foafnaut:liberal", .bool s.liberal)] ++
    (s.textZoomUnit.toList.map fun unit => ("foafnaut:textZoomUnit", num unit)) ++
    (if s.permitAudio then [("foafnaut:permitAudio", .bool true)] else []) ++
    (if s.scripts.isEmpty then [] else [("foafnaut:scripts", .string s.scripts)]) ++
    (if s.encoding.isEmpty then [] else [("foafnaut:defaultEncoding", .string s.encoding)]) ++
    (if s.search.isEmpty then [] else [("foafnaut:searchEngine", .string s.search)]) ++
    [("foafnaut:font", .array (s.fonts.map .string)), ("foafnaut:fontFallback", .array (s.fallback.map .string))] ++
    (if s.remotePod.isEmpty then [] else [("foafnaut:remotePod", .string s.remotePod)]) ++
    (if s.tlsRoots.isEmpty then [] else [("foafnaut:tlsRoots", .string s.tlsRoots)]) ++
    [("foafnaut:boringMode", .bool s.boringMode), ("foafnaut:sound", .bool s.sound)] ++
    (if s.textSize == 100 then [] else [("foafnaut:textSize", num s.textSize)]) ++
    (if s.siteTextSizes.isEmpty then [] else [("foafnaut:siteTextSize", .array (s.siteTextSizes.map fun (site, n) =>
      .object [("foafnaut:site", .string site), ("foafnaut:textSize", num n)]))]) ++
    (if s.toolbarSize == 100 then [] else [("foafnaut:toolbarSize", num s.toolbarSize)]) ++
    (if s.haptics then [("foafnaut:haptics", .bool true)] else []) ++
    [("dateModified", .string (isoOf s.modified))])

/-- The site text sizes of a JSON array of `{"foafnaut:site","foafnaut:textSize"}`: each size a
Safari step, a site at most once (the first), at most 1000 sites. -/
def siteTextSizesOf (j : Option Json) : List (String × Nat) :=
  let items := match j with | some (.array items) => items | _ => []
  let pairs := items.filterMap fun item => match item.field? "foafnaut:site", item.field? "foafnaut:textSize" with
    | some (.string site), some (.number n) =>
      if site.isEmpty || site.length > 253 then none else n.toNat?.map fun v => (site, WebSelection.textSizeSetting v)
    | _, _ => none
  (pairs.foldl (fun acc p => if acc.any (·.1 == p.1) then acc else acc ++ [p]) []).take 1000

def Settings.ofDoc (j : Json) : Settings :=
  { theme := str j "foafnaut:theme" "next", textZoom := max 50 (natField j "foafnaut:textZoom" 150),
    textZoomUnit := (some (natField j "foafnaut:textZoomUnit")).filter (· > 0),
    classicUI := (match j.field? "foafnaut:classicUI" with | some (.bool b) => b | _ => true),
    scripts := str j "foafnaut:scripts",
    liberal := j.field? "foafnaut:liberal" != some (.bool false), encoding := str j "foafnaut:defaultEncoding",
    permitAudio := WebRuntimeSettings.permitAudioIn j "foafnaut:permitAudio",
    search := searchStored (str j "foafnaut:searchEngine"),
    fonts := strings j "foafnaut:font", fallback := strings j "foafnaut:fontFallback",
    remotePod := str j "foafnaut:remotePod", tlsRoots := tlsRootsSetting (str j "foafnaut:tlsRoots"),
    boringMode := j.field? "foafnaut:boringMode" != some (.bool false),
    sound := j.field? "foafnaut:sound" != some (.bool false),
    textSize := WebSelection.textSizeSetting (natField j "foafnaut:textSize" 100),
    siteTextSizes := siteTextSizesOf (j.field? "foafnaut:siteTextSize"),
    toolbarSize := WebShell.toolbarSizeSetting (natField j "foafnaut:toolbarSize" 100),
    haptics := j.field? "foafnaut:haptics" == some (.bool true),
    modified := (millisOf (str j "dateModified")).getD 0 }

-- The classic UI is on unless a settings document says false; it survives a round trip.
#guard (Settings.ofDoc (Json.object [])).classicUI
#guard !(Settings.ofDoc ({classicUI := false} : Settings).doc).classicUI
#guard (Settings.ofDoc ({} : Settings).doc).classicUI
-- The page script engine: the host's default until a choice; a choice survives a round trip.
#guard (Settings.ofDoc (Json.object [])).scripts == ""
#guard (Settings.ofDoc ({scripts := "quickjs"} : Settings).doc).scripts == "quickjs"
#guard (Settings.ofDoc (Json.object [])).liberal && !(Settings.ofDoc ({liberal := false} : Settings).doc).liberal
-- Sound before a page is used: off unless a settings document says true; on survives a round trip.
#guard !(Settings.ofDoc (Json.object [])).permitAudio && (Settings.ofDoc ({permitAudio := true} : Settings).doc).permitAudio
#guard !(Settings.ofDoc (Json.object [("foafnaut:permitAudio", .string "true")])).permitAudio
-- Boring mode: on unless a settings document says false; off survives a round trip.
#guard (Settings.ofDoc (Json.object [])).boringMode && ({} : Settings).boringMode
#guard !(Settings.ofDoc ({boringMode := false} : Settings).doc).boringMode
-- Sound: on unless a settings document says false; off survives a round trip (issue 1528).
#guard (Settings.ofDoc (Json.object [])).sound && ({} : Settings).sound
#guard !(Settings.ofDoc ({sound := false} : Settings).doc).sound
#guard (Settings.ofDoc (Json.object [("foafnaut:sound", .string "false")])).sound
-- Toolbar size (issue 1609): 100 until a choice; a choice survives a round trip; a size out of
-- range is read as the nearest end.
#guard (Settings.ofDoc (Json.object [])).toolbarSize == 100
#guard (Settings.ofDoc ({toolbarSize := 133} : Settings).doc).toolbarSize == 133
#guard (Settings.ofDoc (Json.object [("foafnaut:toolbarSize", num 900)])).toolbarSize == 200
-- Haptics (issue 1609): off unless a settings document says true; on survives a round trip.
#guard !(Settings.ofDoc (Json.object [])).haptics && (Settings.ofDoc ({haptics := true} : Settings).doc).haptics
-- Text size (issue 1568): 100% and no sites until a choice; both survive a round trip; a size off
-- the Safari steps is read as the nearest step.
#guard (Settings.ofDoc (Json.object [])).textSize == 100 && (Settings.ofDoc (Json.object [])).siteTextSizes == []
#guard let s := Settings.ofDoc ({textSize := 125, siteTextSizes := [("www.gutenberg.org", 175)]} : Settings).doc
  s.textSize == 125 && s.siteTextSizes == [("www.gutenberg.org", 175)]
#guard (Settings.ofDoc (Json.object [("foafnaut:textSize", num 120)])).textSize == 125
-- The TLS trust anchors: the platform until a choice; "webpki" survives a round trip.
#guard (Settings.ofDoc (Json.object [])).tlsRoots == "" &&
  (Settings.ofDoc ({tlsRoots := "webpki"} : Settings).doc).tlsRoots == "webpki"
-- The default encoding: detect until a choice; a choice survives a round trip.
#guard (Settings.ofDoc (Json.object [])).encoding == ""
-- No search engine until a choice; a choice survives a round trip.
#guard (Settings.ofDoc (Json.object [])).search == ""
#guard (Settings.ofDoc ({search := "mojeek"} : Settings).doc).search == "mojeek"
#guard (Settings.ofDoc ({encoding := "locale"} : Settings).doc).encoding == "locale"

/-! ## The default encoding of pages that declare none (`WHATWG.Encoding.Sniff`) -/

private def escape (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c == '&' then "&amp;" else if c == '<' then "&lt;" else if c == '>' then "&gt;"
    else if c == '"' then "&quot;" else if c.toNat < 32 then " " else c.toString)

open L4Factoidal.WHATWG.Encoding in
/-- A setting as stored: "" for none, else `Fallback.setting` ("detect", "locale" or an
encoding's name). A value that names nothing is "". -/
def encodingSetting (v : String) : String :=
  if v.isEmpty then "" else (Sniff.Fallback.ofSetting v).setting

open L4Factoidal.WHATWG.Encoding in
/-- The settings page section (`<!--foafnaut:encoding-->`): the choice now, as a heading
in the style of the text size, then a button for each choice. `locale` is the system's
language as the host reads it. -/
def encodingChoicesHTML (setting locale : String) : String :=
  let current := Sniff.Fallback.ofSetting setting
  let localeEnc := (Sniff.localeEncoding locale).name
  -- Plain text: `radioHTML` escapes the labels.
  let lang := if locale.isEmpty then "unknown" else locale
  let label := fun (f : Sniff.Fallback) => match f with
    | .detect => s!"Detect (UTF-8 when valid, else {localeEnc})"
    | .locale => s!"From system language ({lang}: {localeEnc})"
    | .fixed e => e.name
  let fixed := Encoding.all.filter (· != .replacement)
  -- One-of-N: radio rows (`WebRuntimeSettings.radioHTML`; owner, 2026-12-07).
  let row := fun (f : Sniff.Fallback) =>
    ({id := f.setting, label := label f, href := s!"foafnaut://encoding/{f.setting}"} : WebRuntimeSettings.Choice)
  WebRuntimeSettings.radioHTML "Default encoding" current.setting
    (row .detect :: row .locale :: fixed.map (fun e => row (.fixed e)))

#guard encodingSetting "" == "" && encodingSetting "sjis" == "Shift_JIS" && encodingSetting "nonsense" == "detect"
#guard (encodingChoicesHTML "" "ja-JP").startsWith "<h2 class=\"size\">Default encoding: Detect (UTF-8 when valid, else Shift_JIS)</h2>"

structure Tab where
  url : String
  title : String := ""
  scroll : Nat := 0
  deriving BEq, Repr

def Tab.node (t : Tab) : Json :=
  .object ([("@type", .string "WebPage"), ("url", .string t.url)] ++
    (if t.title.isEmpty then [] else [("name", .string t.title)]) ++ [("foafnaut:scroll", num t.scroll)])

def sessionDoc (tabs : List Tab) (active modified : Nat) : Json :=
  document "foafnaut:Session" [("foafnaut:activeTab", num (min active (tabs.length - 1))),
    ("foafnaut:tab", .array (tabs.map Tab.node)), ("dateModified", .string (isoOf modified))]

def tabsOf (j : Json) : List Tab :=
  match j.field? "foafnaut:tab" with
  | some (.array items) => items.filterMap fun t =>
      let url := str t "url"; if url.isEmpty then none else some { url, title := str t "name", scroll := natField t "foafnaut:scroll" }
  | _ => []

/-! ## Merge of two copies of one resource -/

/-- The stamp a copy is judged by. -/
def stamp (j : Json) : String := str j "dateModified"

/-- The merged text of two copies of the resource at `path`. A copy that is not JSON
loses to one that is. -/
def merge (path a b : String) : String :=
  match parse a, parse b with
  | none, none => (lww ("", a) ("", b)).2
  | some _, none => a
  | none, some _ => b
  | some ja, some jb =>
    match kindOf path with
    | .history =>
      let day := ((path.drop historyDir.length).toString.dropEnd 7).toString
      (historyDoc day (union (visitSet ja) (visitSet jb))).toString
    | _ => (lww (stamp ja, a) (stamp jb, b)).2

theorem merge_history_comm (path a b : String) (h : kindOf path = .history)
    (ha : (parse a).isSome) (hb : (parse b).isSome) :
    merge path a b = merge path b a := by
  unfold merge
  cases pa : parse a <;> cases pb : parse b <;> simp_all [union_comm]

/-! ## What a sync sends each way -/

/-- For every path either side has: the merged text, and which side must take it. -/
def syncPlan (localSide remote : List (String × String)) : List (String × String) × List (String × String) :=
  let paths := (localSide.map (·.1) ++ remote.map (·.1)).foldl (fun acc p => union acc [p]) []
  paths.foldl (fun (toRemote, toLocal) path =>
    if !syncs path then (toRemote, toLocal) else
    match localSide.lookup path, remote.lookup path with
    | some l, none => (toRemote ++ [(path, l)], toLocal)
    | none, some r => (toRemote, toLocal ++ [(path, r)])
    | some l, some r =>
      let m := merge path l r
      (if m == r then toRemote else toRemote ++ [(path, m)], if m == l then toLocal else toLocal ++ [(path, m)])
    | none, none => (toRemote, toLocal)) ([], [])

/-! ## Which origins a sync may reach -/

/-- `scheme://host[:port]` of an http or https URL, lower case, or none. -/
def originOf (url : String) : Option (String × String) :=
  match url.splitOn "://" with
  | [scheme, rest] =>
    let scheme := scheme.toLower
    let authority := ((rest.splitOn "/").headD "").toLower
    let authority := ((authority.splitOn "?").headD "")
    let authority := ((authority.splitOn "#").headD "")
    if (scheme == "http" || scheme == "https") && !authority.isEmpty && !authority.contains '@' then
      let host := if authority.startsWith "[" then ((authority.splitOn "]").headD "") ++ "]" else (authority.splitOn ":").headD ""
      some (scheme ++ "://" ++ authority, host)
    else none
  | _ => none

def loopback (host : String) : Bool := host == "127.0.0.1" || host == "localhost" || host == "[::1]"

/-- A host of the local network: loopback, a `.local` name (multicast DNS), an IPv4 address of
RFC 1918 (10/8, 172.16/12, 192.168/16) or of link-local 169.254/16, or an IPv6 unique local
(fc00::/7) or link-local (fe80::/10) address. -/
def privateHost (host : String) : Bool :=
  let v4 := (host.splitOn ".").filterMap (·.toNat?)
  let isV4 := v4.length == 4 && (host.splitOn ".").length == 4 && v4.all (· < 256)
  let v6 := host.toLower
  loopback host || host.toLower.endsWith ".local" ||
  (isV4 && match v4 with
    | [10, _, _, _] => true
    | [172, b, _, _] => 16 ≤ b && b ≤ 31
    | [192, 168, _, _] => true
    | [169, 254, _, _] => true
    | [127, _, _, _] => true
    | _ => false) ||
  (v6.startsWith "[fc" || v6.startsWith "[fd" || v6.startsWith "[fe8" || v6.startsWith "[fe9" ||
    v6.startsWith "[fea" || v6.startsWith "[feb")

#guard privateHost "192.168.1.20" && privateHost "10.0.0.5" && privateHost "172.20.1.1" &&
  privateHost "mac.local" && privateHost "localhost" && privateHost "[fd00::1]"
#guard !privateHost "172.32.0.1" && !privateHost "pod.example" && !privateHost "8.8.8.8" &&
  !privateHost "192.168.1" && !privateHost "10.0.0.256"

/-- The address of a bookmarks pod as the person typed it, checked (owner, 2026-12-07, on the
Settings field: "it does not say what goes there"): an `https` URL, or `http` only for a host of
the local network (`privateHost`: for example `factoidal lws-serve` on the Mac), with no user
name, query or fragment; a `/` is added at the end when it is missing (a container). "" stays ""
(no pod: bookmarks are kept on the device). -/
def podAddress (typed : String) : Except String String :=
  let url := typed.trimAscii.toString
  if url.isEmpty then .ok "" else
  match originOf url with
  | none => .error "the pod address must start with https://"
  | some (origin, host) =>
    let rest := (url.drop origin.length).toString
    if url.contains '?' || url.contains '#' then .error "the pod address has no ? or #"
    else if !(url.toLower.startsWith origin) then .error "the pod address must start with https://"
    else if origin.startsWith "http://" && !privateHost host then
      .error "http is only for a pod on this network (localhost or a private address); use https"
    else .ok (origin ++ (if rest.isEmpty then "/" else if rest.endsWith "/" then rest else rest ++ "/"))

#guard podAddress "https://pod.example/bookmarks" == .ok "https://pod.example/bookmarks/"
#guard podAddress " https://pod.example " == .ok "https://pod.example/"
#guard podAddress "http://192.168.1.20:3000/me/" == .ok "http://192.168.1.20:3000/me/"
#guard podAddress "" == .ok ""
#guard (podAddress "http://pod.example/").isOk == false
#guard (podAddress "ftp://pod.example/").isOk == false
#guard (podAddress "https://user@pod.example/").isOk == false
#guard (podAddress "https://pod.example/?a").isOk == false

/-- A sync request may go to the configured pod's origin, and to loopback. A pod that is
not on loopback must be https. Every other URL is refused. -/
def fetchAllowed (url pod : String) : Bool × String :=
  match originOf url with
  | none => (false, "not an http or https URL")
  | some (origin, host) =>
    if loopback host then (true, "loopback")
    else match originOf pod with
      | some (podOrigin, podHost) =>
        if !podOrigin.startsWith "https://" && !privateHost podHost then (false, "the pod is not https")
        else if origin == podOrigin then (true, "the pod's origin")
        else (false, "not the pod's origin")
      | none => (false, "no pod is set")

#guard (fetchAllowed "http://127.0.0.1:4000/foafnaut/" "").1
#guard (fetchAllowed "https://pod.example/x" "https://pod.example/").1
#guard !(fetchAllowed "https://evil.example/x" "https://pod.example/").1
#guard !(fetchAllowed "https://pod.example.evil/x" "https://pod.example/").1
#guard !(fetchAllowed "https://user@pod.example/x" "https://pod.example/").1
#guard !(fetchAllowed "http://pod.example/x" "http://pod.example/").1
#guard !(fetchAllowed "file:///etc/passwd" "https://pod.example/").1

/-! ## Pages -/

private def shell (title body : String) : String :=
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\"><title>" ++ escape title ++
  "</title><style>body{font-family:sans-serif;margin:16px;font-size:14px;line-height:20px;color:#203040;background:#f4f4ee}" ++
  "h1{margin:0 0 12px;font-size:18px;line-height:24px;color:#a0186a}h2{margin:12px 0 4px;font-size:14px;color:#a0186a}" ++
  "p{margin:0 0 4px}.dim{color:#6a7080}a{color:#1a4fa0}</style></head><body><h1>" ++ escape title ++ "</h1>" ++ body ++ "</body></html>"

private def safeHref (url : String) : Bool := (originOf url).isSome || url.startsWith "foafnaut:" || url.startsWith "file:"

private def linkTo (url title : String) : String :=
  let shown := if title.isEmpty then url else title
  if safeHref url then s!"<a href=\"{escape url}\">{escape shown}</a>" else escape shown

/-- Shown on a page at most. -/
def pageLimit : Nat := 200

def bookmarksPage (marks : List Bookmark) (whereStored : String) (syncAvailable : Bool := true) : String :=
  let live := (marks.filter (!·.deleted)).mergeSort (fun a b => a.added ≥ b.added)
  let rows := (live.take pageLimit).map fun b =>
    "<p>" ++ linkTo b.url b.title ++ (if b.tags.isEmpty then "" else " <span class=\"dim\">" ++ escape (", ".intercalate b.tags) ++ "</span>") ++
    " <span class=\"dim\">" ++ (dayOf b.added) ++ "</span></p>"
  shell "Bookmarks" (
    (if live.isEmpty then "<p>No bookmarks yet. Type :bookmark in the address bar to keep this page.</p>" else String.join rows) ++
    s!"<p class=\"dim\">{live.length} bookmarks. Stored in {escape whereStored}. :bookmark keeps the page shown; :unbookmark removes it." ++
    (if syncAvailable then " :sync exchanges them with the pod of the settings." else "") ++ "</p>")

def historyPage (vs : List Visit) (whereStored : String) : String :=
  let newest := (vs.mergeSort (fun a b => a.time ≥ b.time)).take pageLimit
  let (body, _) := newest.foldl (fun (out, day) v =>
    let d := dayOf v.time
    (out ++ (if d == day then "" else s!"<h2>{d}</h2>") ++
      s!"<p><span class=\"dim\">{(isoOf v.time).drop 11 |>.take 5}</span> " ++ linkTo v.url v.title ++ "</p>", d)) ("", "")
  shell "History" (
    (if newest.isEmpty then "<p>No pages visited yet.</p>" else body) ++
    s!"<p class=\"dim\">The last {newest.length} of {vs.length} visits. Stored in {escape whereStored}.</p>")

/-! ## Looking in the browser's own data

The search page (`WebShell.searchPage`) shows the bookmarks and history entries that match
the words typed in the address bar. It reads only the stored resources the host passes in:
no request is made. -/

private def lowerAscii (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- Every word (split at spaces, ASCII case ignored) is in the address or the title. No
word: nothing matches. -/
def matchesWords (words url title : String) : Bool :=
  let ws := (lowerAscii words).splitOn " " |>.filter (!·.isEmpty)
  let hay := lowerAscii url ++ " " ++ lowerAscii title
  !ws.isEmpty && ws.all fun w => (hay.splitOn w).length > 1

/-- At most this many entries of each kind. -/
def maxFound : Nat := 20

/-- The bookmarks, then the history entries (newest first, one per address), that match
`words`, as (kind, url, title). -/
def searchFound (words : String) (rs : List (String × String)) : List (String × String × String) :=
  let docs := rs.filterMap fun (p, b) => (parse b).map (p, ·)
  let marks := (docs.filterMap fun (p, j) => if kindOf p == .bookmark then Bookmark.ofDoc j else none).filter (!·.deleted)
  let vs := (docs.filter (kindOf ·.1 == .history)).flatMap (visits ·.2)
  -- Match first, then sort the matches; the kept list never passes `maxFound`, so the
  -- check for a repeated address is bounded.
  let newest := (vs.filter fun v => matchesWords words v.url v.title).toArray.qsort (fun a b => a.time > b.time) |>.toList
  let seen := newest.foldl (fun (acc : List Visit) v =>
    if acc.length ≥ maxFound || acc.any (·.url == v.url) then acc else acc ++ [v]) []
  ((marks.filter fun b => matchesWords words b.url b.title).take maxFound |>.map fun b => ("Bookmark", b.url, b.title)) ++
  (seen.map fun v => ("History", v.url, v.title))

#guard matchesWords "Lean browser" "https://example.org/lean" "A Browser" && !matchesWords "lean x" "https://e/lean" "" && !matchesWords "  " "a" "b"

/-! ## The ops -/

private def pairs (j : Json) (key : String) : List (String × String) :=
  match j.field? key with
  | some (.array items) => items.filterMap fun r =>
      let p := str r "path"
      match r.field? "body" with | some (.string b) => if p.isEmpty then none else some (p, b) | _ => none
  | _ => []

/-- `searchFound` for the `resources` of a request (`WebDocument`'s op `searchPage`). -/
def searchFoundOf (words : String) (request : Json) : List (String × String × String) :=
  searchFound words (pairs request "resources")

private def pairsJson (ps : List (String × String)) (base : String) : Json :=
  .array (ps.map fun (p, b) => match writePlan base p with
    | .object fields => .object (fields ++ [("body", .string b)])
    | other => other)

private def write (base path body : String) : String :=
  (match writePlan base path with
   | .object fields => Json.object (fields ++ [("body", Json.string body)])
   | other => other).toString

private def current (request : Json) : Option Json :=
  match request.field? "current" with | some (.string t) => parse t | _ => none

def ops : List String :=
  ["stateInfo", "stateVisit", "stateBookmark", "stateUnbookmark", "stateSettings", "stateSession",
   "stateRead", "statePage", "stateMerge", "stateSync", "stateFetchAllowed"]

def info : String :=
  (Json.object [("ops", .array (ops.map .string)), ("containers", .array (containers.map .string)),
    ("settings", .string settingsPath), ("session", .string sessionPath), ("mediaType", .string mediaType),
    ("vocabulary", .object [("schema", .string schema), ("foafnaut", .string ns)])]).toString

/-- The ops of this module, or `none` for another op. `base` is the storage root URL
(ending in `/`); `now` is milliseconds since 1970 from the host clock. -/
def op (name : String) (request : Json) : Except String (Option String) := do
  let base := str request "base" "/"
  let now := natField request "now"
  if name == "stateInfo" then return some info
  if name == "stateVisit" then
    let url := str request "url"
    if url.isEmpty then throw "stateVisit needs a url"
    -- Only web and file pages go into the history: not foafnaut: pages, not view-source tabs.
    if (originOf url).isNone && !url.startsWith "file:" || url.endsWith "#source" then
      return some (Json.object [("skip", .bool true)]).toString
    let v : Visit := { url, title := str request "title", «from» := str request "from", time := now }
    let path := historyPath now
    let old := (current request).map visitSet |>.getD []
    return some (write base path (historyDoc (dayOf now) (union old [v.text])).toString)
  if name == "stateBookmark" || name == "stateUnbookmark" then
    let url := str request "url"
    if url.isEmpty then throw s!"{name} needs a url"
    let old := (current request).bind Bookmark.ofDoc
    let added := match old with | some b => if b.deleted then now else b.added | none => now
    let title := str request "title" ((old.map Bookmark.title).getD "")
    let tags := match request.field? "tags" with
      | some _ => strings request "tags"
      | none => (old.map Bookmark.tags).getD []
    let b : Bookmark := { url := url, title := title, tags := tags, added := added, modified := now, deleted := name == "stateUnbookmark" }
    return some (write base (bookmarkPath url) b.doc.toString)
  if name == "stateSettings" then
    let old := ((current request).map Settings.ofDoc).getD {}
    let pod := str request "remotePod"
    if !pod.isEmpty && (!(fetchAllowed pod pod).1 || !pod.endsWith "/") then
      throw "the pod must be an https URL (or an http URL on this network) that ends in /"
    let fonts := match request.field? "fonts" with | some _ => strings request "fonts" | none => old.fonts
    let fallback := match request.field? "fallback" with | some _ => strings request "fallback" | none => old.fallback
    let s : Settings := {
      theme := str request "theme" old.theme, textZoom := max 50 (natField request "textZoom" old.textZoom),
      textZoomUnit := if (request.field? "textZoom").isSome then
        (some (natField request "textZoomUnit")).filter (· > 0)
        else old.textZoomUnit,
      classicUI := (match request.field? "classicUI" with | some (.bool b) => b | _ => old.classicUI),
      scripts := old.scripts,
      liberal := (match request.field? "liberal" with | some (.bool b) => b | _ => old.liberal),
      permitAudio := old.permitAudio,
      encoding := (match request.field? "encoding" with
        | some (.string v) => encodingSetting v
        | _ => old.encoding),
      search := (match request.field? "search" with
        | some (.string v) => searchStored v
        | _ => old.search),
      fonts := fonts, fallback := fallback, remotePod := str request "remotePod" old.remotePod,
      boringMode := (match request.field? "boringMode" with | some (.bool b) => b | _ => old.boringMode),
      sound := (match request.field? "sound" with | some (.bool b) => b | _ => old.sound),
      textSize := WebSelection.textSizeSetting (natField request "textSize" old.textSize),
      siteTextSizes := (match request.field? "siteTextSizes" with
        | some j => siteTextSizesOf (some j)
        | none => old.siteTextSizes),
      toolbarSize := WebShell.toolbarSizeSetting (natField request "toolbarSize" old.toolbarSize),
      haptics := (match request.field? "haptics" with | some (.bool b) => b | _ => old.haptics),
      tlsRoots := (match request.field? "tlsRoots" with
        | some (.string v) => tlsRootsSetting v
        | _ => old.tlsRoots), modified := now }
    let scripts := match request.field? "scripts" with
      | some (.string value) => if value.isEmpty then some "" else WebRuntimeSettings.setting? value
      | _ => none
    let audio := match request.field? "permitAudio" with
      | some (.bool value) => some value
      | _ => none
    let s := s.runtimeEdit scripts audio
    return some (write base settingsPath s.doc.toString)
  if name == "stateSession" then
    let tabs := match request.field? "tabs" with
      | some (.array items) => items.filterMap fun t =>
          let url := str t "url"; if url.isEmpty then none else some ({ url, title := str t "title", scroll := natField t "scroll" } : Tab)
      | _ => []
    return some (write base sessionPath (sessionDoc tabs (natField request "active") now).toString)
  if name == "stateRead" || name == "statePage" then
    let rs := pairs request "resources"
    let docs := rs.filterMap fun (p, b) => (parse b).map (p, ·)
    let marks := docs.filterMap fun (p, j) => if kindOf p == .bookmark then Bookmark.ofDoc j else none
    let vs := (docs.filter (kindOf ·.1 == .history)).flatMap (visits ·.2)
    let settings := (docs.lookup settingsPath).map Settings.ofDoc
    let session := docs.lookup sessionPath
    if name == "statePage" then
      let whereStored := str request "where" "this browser"
      let which := str request "page"
      if which == "bookmarks" then
        return some (Json.object [("source", .string (bookmarksPage marks whereStored
          (request.field? "localProfile" != some (.bool true)))), ("title", .string "Bookmarks")]).toString
      if which == "history" then
        return some (Json.object [("source", .string (historyPage vs whereStored)), ("title", .string "History")]).toString
      throw s!"statePage: no page {which}"
    let live := marks.filter (!·.deleted)
    return some (Json.object [
      ("bookmarks", .array (live.map fun b => .object [("url", .string b.url), ("title", .string b.title),
        ("tags", .array (b.tags.map .string)), ("added", num b.added)])),
      ("visits", num vs.length),
      ("settings", match settings with
        | some s => .object [("theme", .string s.theme), ("textZoom", num s.textZoom), ("classicUI", .bool s.classicUI), ("scripts", .string s.scripts), ("liberal", .bool s.liberal), ("permitAudio", .bool s.permitAudio), ("encoding", .string s.encoding), ("search", .string s.search), ("fonts", .array (s.fonts.map .string)),
            ("fallback", .array (s.fallback.map .string)), ("remotePod", .string s.remotePod)]
        | none => .null),
      ("session", match session with
        | some j => .object [("active", num (natField j "foafnaut:activeTab")),
            ("tabs", .array ((tabsOf j).map fun t => .object [("url", .string t.url), ("title", .string t.title), ("scroll", num t.scroll)]))]
        | none => .null)]).toString
  if name == "stateMerge" then
    return some (Json.object [("body", .string (merge (str request "path") (str request "a") (str request "b")))]).toString
  if name == "stateSync" then
    let (toRemote, toLocal) := syncPlan (pairs request "local") (pairs request "remote")
    let remoteBase := str request "remoteBase" base
    return some (Json.object [("toRemote", pairsJson toRemote remoteBase), ("toLocal", pairsJson toLocal base)]).toString
  if name == "stateFetchAllowed" then
    let (allow, reason) := fetchAllowed (str request "url") (str request "pod")
    return some (Json.object [("allow", .bool allow), ("reason", .string reason)]).toString
  return none

/-! Native profile snapshot. The host locks one profile across a transaction
and replaces the bytes of one file. It never chooses a resource path, writes
a JSON-LD document, or interprets an existing one. -/

def profileMaxBytes : Nat := 16 * 1024 * 1024

private def profileFormat : String := "foafnaut-profile-1"

private def profileResources (resources : List (String × String)) : Json :=
  .array (resources.map fun (path, body) =>
    .object [("path", .string path), ("body", .string body)])

private def profileSnapshot (resources : List (String × String)) : String :=
  (Json.object [("format", .string profileFormat), ("resources", profileResources resources)]).toString

private def readProfile (source : String) : Except String (List (String × String)) := do
  if source.isEmpty then return []
  if source.utf8ByteSize > profileMaxBytes then throw "browser profile exceeds its byte limit"
  let some doc := parse source | throw "browser profile is not valid JSON"
  if str doc "format" != profileFormat then throw "unknown browser profile format"
  let some (.array items) := doc.field? "resources" | throw "browser profile has no resources"
  let (_, resources) ← items.foldlM (fun (seen, resources) item => do
    let path := str item "path"
    let some (.string body) := item.field? "body" | throw "browser profile resource has no body"
    if kindOf path == .other || seen.contains path then throw "invalid or duplicate browser profile path"
    if (parse body).isNone then throw "browser profile resource is not valid JSON"
    return (seen.insert path, (path, body) :: resources))
    (({} : Std.HashSet String), ([] : List (String × String)))
  return resources.reverse

private def storedSettings (resources : List (String × String)) : Settings :=
  ((resources.lookup settingsPath >>= parse).map Settings.ofDoc).getD {}

/-- Search the private desktop profile and return its saved provider for the search page. -/
def profileSearch (words snapshot : String) : Except String (List (String × String × String) × String) := do
  let resources ← readProfile snapshot
  return (searchFound words resources, (storedSettings resources).search)

private def replaceProfileResource (resources : List (String × String)) (path body : String) :
    List (String × String) :=
  (path, body) :: resources.filter (fun entry => entry.1 != path)

/-- Kind: preservation. The replacement retains every other resource as the
same path and exact body. -/
theorem untouched_profile_resource (resources : List (String × String))
    (path body : String) (entry : String × String) (other : entry.1 ≠ path) (known : entry ∈ resources) :
    entry ∈ replaceProfileResource resources path body := by
  apply List.mem_cons_of_mem
  exact List.mem_filter.mpr ⟨known, by simp [other]⟩

/-- The page `url` has a live bookmark in the profile's resources (the bookmark star). -/
def bookmarkedIn (resources : List (String × String)) (url : String) : Bool :=
  match (resources.lookup (bookmarkPath url)) >>= parse >>= Bookmark.ofDoc with
  | some b => b.url == url && !b.deleted
  | none => false

/-- Profile edits only come from an address-bar command the person submitted.
Links may open a read-only internal page. -/
def profileEdit (typed : Bool) (name : String) : Option String :=
  if typed then
    if name == "bookmark" || name == "unbookmark" then some name else none
  else none

theorem profileEdit_requires_typing (name action : String) (typed : Bool)
    (accepted : profileEdit typed name = some action) : typed = true := by
  cases typed <;> simp_all [profileEdit]

/-- The chrome choices shipped in Foafnaut 0.38.1. "next" follows the host's scheme hint. -/
def themeChoices : List (String × String) :=
  [("next","Follow the system"),("light","Light"),("dark","Dark"),
    ("classic","Classic grey"),("arcade","Arcade night")]

def themeChoice (name : String) : Option String :=
  (themeChoices.find? (fun choice => choice.1 == name)).map Prod.fst

def chooseTheme (current argument : String) : Option String :=
  if argument.isEmpty then some (if current == "dark" then "light" else "dark")
  else themeChoice argument

/-- The native route uses committed document identity to supply `onSettings`. -/
def themeCommand (typed onSettings : Bool) (name argument : String) : Option Json :=
  if name == "theme" && (typed || onSettings) &&
      (argument.isEmpty || (themeChoice argument).isSome) then
    some (.object [("action", .string "theme"), ("argument", .string argument),
      ("refreshSettings", .bool onSettings)])
  else none

theorem themeCommand_untrusted (name argument : String) :
    themeCommand false false name argument = none := by
  simp [themeCommand]

#guard (themeCommand false true "theme" "classic").isSome
#guard (themeCommand true false "theme" "arcade").isSome
#guard (themeCommand true true "theme" "unknown").isNone

/-- The default encoding can be changed from Settings or the address bar. -/
def encodingCommand (typed onSettings : Bool) (name argument : String) : Option Json :=
  if name == "encoding" && (typed || onSettings) then
    some (.object [("action", .string "encoding"), ("argument", .string (encodingSetting argument)),
      ("refreshSettings", .bool onSettings)])
  else none

/-- The label of the boring mode state, the first item of Settings: a state label with a colon
(owner, 2026-12-03: "when a state write \"sound: on\" (or off)"). -/
def boringModeLabel (on : Bool) : String := if on then "Boring mode: on" else "Boring mode: off"

#guard boringModeLabel true == "Boring mode: on" && boringModeLabel false == "Boring mode: off"

/-- Boring mode is changed from Settings or the address bar (`foafnaut://boring-mode/off`,
`:boring-mode toggle`): "on", "off" or "toggle". -/
def boringModeCommand (typed onSettings : Bool) (name argument : String) : Option Json :=
  if name == "boring-mode" && (typed || onSettings) && ["on", "off", "toggle", ""].contains argument then
    some (.object [("action", .string "boringMode"), ("argument", .string (if argument.isEmpty then "toggle" else argument)),
      ("refreshSettings", .bool onSettings)])
  else none

/-- Authority invariant.
Says: A page outside Settings cannot change boring mode by link.
Does not say: That the host correctly reports committed page identity or typed input. -/
theorem boringModeCommand_untrusted (name argument : String) :
    boringModeCommand false false name argument = none := by
  simp [boringModeCommand]

#print axioms boringModeCommand_untrusted

/-- The new boring mode value for an argument: "on", "off" or "toggle". -/
def chooseBoring (current : Bool) (argument : String) : Option Bool :=
  if argument == "on" then some true else if argument == "off" then some false
  else if argument == "toggle" || argument.isEmpty then some !current else none

#guard chooseBoring true "toggle" == some false && chooseBoring false "on" == some true && chooseBoring true "x" == none

/-- The state label of the sound setting in Settings: "Sound: on" or "Sound: off". -/
def soundLabel (on : Bool) : String := (L4Factoidal.WebAudio.Sound.ofBool on).label

#guard soundLabel true == "Sound: on" && soundLabel false == "Sound: off"

/-- The sound setting is changed from Settings or the address bar (`foafnaut://sound/off`,
`:sound toggle`): "on", "off" or "toggle" (issue 1528). -/
def soundCommand (typed onSettings : Bool) (name argument : String) : Option Json :=
  if name == "sound" && (typed || onSettings) && ["on", "off", "toggle", ""].contains argument then
    some (.object [("action", .string "sound"), ("argument", .string (if argument.isEmpty then "toggle" else argument)),
      ("refreshSettings", .bool onSettings)])
  else none

/-- Authority invariant.
Says: A page outside Settings cannot turn the sound on or off by link.
Does not say: That the host correctly reports committed page identity or typed input. -/
theorem soundCommand_untrusted (name argument : String) :
    soundCommand false false name argument = none := by
  simp [soundCommand]

#print axioms soundCommand_untrusted
#guard (soundCommand false true "sound" "off").isSome && (soundCommand true false "sound" "loud").isNone
#guard (soundCommand false false "sound" "off").isNone

/-- The text size of Settings is changed from Settings or the address bar
(`foafnaut://text-size/up`, `/down`, `/reset`, `/125`; issue 1568). -/
def textSizeCommand (typed onSettings : Bool) (name argument : String) : Option Json :=
  if name == "text-size" && (typed || onSettings) && (WebSelection.textSizeAsk argument 100).isSome then
    some (.object [("action", .string "textSize"), ("argument", .string argument), ("refreshSettings", .bool onSettings)])
  else none

/-- Authority invariant.
Says: A page outside Settings cannot change the text size of Settings by link.
Does not say: That the host correctly reports committed page identity or typed input. -/
theorem textSizeCommand_untrusted (name argument : String) :
    textSizeCommand false false name argument = none := by
  simp [textSizeCommand]

#print axioms textSizeCommand_untrusted
#guard (textSizeCommand false true "text-size" "up").isSome && (textSizeCommand true false "text-size" "125").isSome
#guard (textSizeCommand false true "text-size" "120").isNone && (textSizeCommand false false "text-size" "up").isNone

/-- The toolbar size is changed from Settings or the address bar (`foafnaut://toolbar-size/133`,
`:toolbar-size 150`; issue 1609): a number of percent; the store keeps 100 to 200. -/
def toolbarSizeCommand (typed onSettings : Bool) (name argument : String) : Option Json :=
  if name == "toolbar-size" && (typed || onSettings) && argument.toNat?.isSome then
    some (.object [("action", .string "toolbarSize"), ("argument", .string argument), ("refreshSettings", .bool onSettings)])
  else none

/-- Authority invariant.
Says: A page outside Settings cannot change the toolbar size by link.
Does not say: That the host correctly reports committed page identity or typed input. -/
theorem toolbarSizeCommand_untrusted (name argument : String) :
    toolbarSizeCommand false false name argument = none := by
  simp [toolbarSizeCommand]

#print axioms toolbarSizeCommand_untrusted
#guard (toolbarSizeCommand false true "toolbar-size" "133").isSome && (toolbarSizeCommand true false "toolbar-size" "big").isNone
#guard (toolbarSizeCommand false false "toolbar-size" "133").isNone

/-- Haptics are turned on or off from Settings or the address bar (`foafnaut://haptics/on`,
`:haptics toggle`; issue 1609). -/
def hapticsCommand (typed onSettings : Bool) (name argument : String) : Option Json :=
  if name == "haptics" && (typed || onSettings) && ["on", "off", "toggle", ""].contains argument then
    some (.object [("action", .string "haptics"), ("argument", .string (if argument.isEmpty then "toggle" else argument)),
      ("refreshSettings", .bool onSettings)])
  else none

/-- Authority invariant.
Says: A page outside Settings cannot turn haptics on or off by link.
Does not say: That the host correctly reports committed page identity or typed input. -/
theorem hapticsCommand_untrusted (name argument : String) :
    hapticsCommand false false name argument = none := by
  simp [hapticsCommand]

#print axioms hapticsCommand_untrusted
#guard (hapticsCommand false true "haptics" "on").isSome && (hapticsCommand false false "haptics" "on").isNone

/-- The new sound value for an argument: "on", "off" or "toggle". -/
def chooseSound (current : Bool) (argument : String) : Option Bool :=
  (L4Factoidal.WebAudio.Sound.choose (L4Factoidal.WebAudio.Sound.ofBool current) argument).map (·.toBool)

#guard chooseSound true "toggle" == some false && chooseSound false "on" == some true && chooseSound true "x" == none

/-- The TLS trust anchors of the iOS host can be changed from Settings or the address bar
(`foafnaut://tls-roots/webpki`, `:tls-roots platform`). -/
def tlsRootsCommand (typed onSettings : Bool) (name argument : String) : Option Json :=
  if name == "tls-roots" && (typed || onSettings) && !(tlsRootsSetting argument).isEmpty then
    some (.object [("action", .string "tlsRoots"), ("argument", .string (tlsRootsSetting argument)),
      ("refreshSettings", .bool onSettings)])
  else none

/-- Authority invariant.
Says: A page outside Settings cannot choose the TLS trust anchors by link.
Does not say: That the host correctly reports committed page identity or typed input. -/
theorem tlsRootsCommand_untrusted (name argument : String) :
    tlsRootsCommand false false name argument = none := by
  simp [tlsRootsCommand]

#print axioms tlsRootsCommand_untrusted
#guard (tlsRootsCommand false true "tls-roots" "webpki").isSome && (tlsRootsCommand true false "tls-roots" "x").isNone

/-- Authority invariant.
Says: A page outside Settings cannot choose the default encoding by link.
Does not say: That the host correctly reports committed page identity or typed input. -/
theorem encodingCommand_untrusted (name argument : String) :
    encodingCommand false false name argument = none := by
  simp [encodingCommand]

#print axioms encodingCommand_untrusted

private def storedTheme (resources : List (String × String)) : String :=
  (themeChoice (storedSettings resources).theme).getD "next"

private def themeShell (theme : String) : String × Json :=
  ("shell", .object [("theme", .string theme)])

/-! ## The remote pod's copy (https://github.com/danbri/factoidal-core/issues/1500)

When Settings has a pod address, bookmarks and history are kept in the pod (owner,
2026-12-07: "Bookmarks/history should be in lws pods which could be remote"), at the paths of
the local layout under the pod address (`<pod>foafnaut/bookmarks/…`,
`<pod>foafnaut/history/<day>.jsonld`). The device keeps a copy of what it read from the pod and
of the changes the pod does not have yet (`PodCopy`); settings and open tabs stay on the device.
Bookmarks and history kept on the device before the pod was set are not copied to it
(coordinator's reading under the owner goal of 2026-12-07, `CLAUDE.md`). `WebPod` carries the
copy to the pod and back. -/

/-- One resource of the pod as this device knows it: its text (`""`: not read), the entity tag
of the pod's copy that the text came from or was written as (`""`: none known), and whether the
pod does not have this text yet (`queued`). -/
structure PodEntry where
  path : String
  body : String := ""
  etag : String := ""
  queued : Bool := false
  deriving Inhabited, BEq, Repr

/-- The device's copy of the pod. `pod`: the pod address it belongs to. `reach`: the last fact
about the pod ("" not tried, `reachable`, else the reason). `visits`: visits that the pod does not
have; `since`: when the oldest queued change was made (ms since 1970, 0 for none); `failures`:
syncs that failed in a row; `lastTry`, `loadedAt`: when the last sync and the last full read
ended. -/
structure PodCopy where
  pod : String := ""
  entries : List PodEntry := []
  loaded : Bool := false
  reach : String := ""
  visits : Nat := 0
  since : Nat := 0
  failures : Nat := 0
  lastTry : Nat := 0
  loadedAt : Nat := 0
  deriving Inhabited

def podFormat : String := "foafnaut-pod-1"
/-- Changes that wait for the pod, at most (distinct resources: one per bookmark, one per day of
history). A change past it is refused, not dropped. -/
def podMaxQueued : Nat := 512
/-- Resources of the copy, at most. -/
def podMaxEntries : Nat := 4096

/-- The resources that live in the pod when one is set. -/
def podKind (path : String) : Bool :=
  match kindOf path with | .bookmark | .history | .feeds => true | _ => false

def PodCopy.queuedCount (c : PodCopy) : Nat := (c.entries.filter (·.queued)).length

private def entryJson (e : PodEntry) : Json :=
  .object [("path", .string e.path), ("body", .string e.body), ("etag", .string e.etag),
    ("queued", .bool e.queued)]

private def boolField (j : Json) (key : String) : Bool := j.field? key == some (.bool true)

def PodCopy.json (c : PodCopy) : Json :=
  .object [("format", .string podFormat), ("pod", .string c.pod), ("loaded", .bool c.loaded),
    ("reach", .string c.reach), ("visits", num c.visits), ("since", num c.since),
    ("failures", num c.failures), ("lastTry", num c.lastTry), ("loadedAt", num c.loadedAt),
    ("entries", .array (c.entries.map entryJson))]

def PodCopy.text (c : PodCopy) : String := c.json.toString

/-- A copy from its text; a text of another format, or a resource that is not a bookmark or a
day of history, gives nothing (the host then starts an empty copy). -/
def PodCopy.ofText (text : String) : PodCopy :=
  match parse text with
  | none => {}
  | some j =>
    if str j "format" != podFormat then {} else
    let entries := match j.field? "entries" with
      | some (.array items) => items.filterMap fun item =>
        let path := str item "path"
        if podKind path then
          some ({ path := path, body := str item "body", etag := str item "etag", queued := boolField item "queued" } : PodEntry)
        else none
      | _ => []
    { pod := str j "pod", entries := entries.take podMaxEntries, loaded := boolField j "loaded",
      reach := str j "reach", visits := natField j "visits", since := natField j "since",
      failures := natField j "failures", lastTry := natField j "lastTry",
      loadedAt := natField j "loadedAt" }

/-- The copy for pod address `pod`: `c` when it belongs to that pod, else an empty copy. -/
def PodCopy.forPod (c : PodCopy) (pod : String) : PodCopy :=
  if c.pod == pod then c else { pod := pod }

/-- The resources that the profile's pages and the bookmark star read. -/
def PodCopy.view (c : PodCopy) : List (String × String) :=
  (c.entries.filter (fun e => !e.body.isEmpty)).map fun e => (e.path, e.body)

/-- Keep a change for the pod: the resource's new text, queued. A change that would take the
queue past `podMaxQueued` resources, or the copy past `podMaxEntries`, is refused, not dropped
(the check is the last step, so `record_bound` holds for every copy). -/
def PodCopy.checkBounds (next : PodCopy) : Except String PodCopy :=
  if next.queuedCount > podMaxQueued then
    .error s!"{podMaxQueued} changes wait for the pod; this one is not kept"
  else if next.entries.length > podMaxEntries then
    .error s!"the copy of the pod holds {podMaxEntries} resources; this one is not kept"
  else .ok next

theorem checkBounds_ok (n c' : PodCopy) (h : n.checkBounds = .ok c') : c'.queuedCount ≤ podMaxQueued := by
  unfold PodCopy.checkBounds at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; omega

def PodCopy.record (c : PodCopy) (path body : String) (now : Nat) : Except String PodCopy :=
  if !podKind path then .error "only bookmarks, history and the feed list are kept in the pod" else
  let entries := if c.entries.any (·.path == path) then
      c.entries.map fun e => if e.path == path then { e with body := body, queued := true } else e
    else c.entries ++ [{ path := path, body := body, queued := true }]
  PodCopy.checkBounds { c with
    entries := entries
    visits := if kindOf path == .history then c.visits + 1 else c.visits
    since := if c.since == 0 then now else c.since }

/-- Kind: bound. Says: a copy that `record` gives has at most `podMaxQueued` queued resources.
Does not say: which change is refused (the newest one). -/
theorem record_bound (c c' : PodCopy) (path body : String) (now : Nat)
    (ok : c.record path body now = .ok c') : c'.queuedCount ≤ podMaxQueued := by
  unfold PodCopy.record at ok
  split at ok
  · cases ok
  · exact checkBounds_ok _ _ ok

/-- What the pod has now, after a sync: `got` is each resource read or written, with the pod's
text and entity tag. A resource that this device changed meanwhile keeps its change, merged with
the pod's text (`merge`: union of visits, last writer of a bookmark), and stays queued unless
the merge gives the pod's text. `reach` is the sync's fact about the pod; `loaded` says that it
read the whole layout. -/
def PodCopy.settle (c : PodCopy) (got : List PodEntry) (reach : String) (loaded : Bool) (now : Nat) :
    PodCopy :=
  let entries := got.foldl (fun (es : List PodEntry) g =>
    if !podKind g.path then es else
    match es.find? (·.path == g.path) with
    | some e =>
      es.map fun x => if x.path != g.path then x else
        if e.queued then
          let merged := merge g.path e.body g.body
          { x with body := merged, etag := g.etag, queued := merged != g.body }
        else { x with body := g.body, etag := g.etag }
    | none => if es.length ≥ podMaxEntries then es else es ++ [{ g with queued := false }]) c.entries
  let ok := reach == "reachable"
  let queued := entries.filter (·.queued)
  { c with
    entries := entries, reach := reach
    loaded := c.loaded || (ok && loaded)
    loadedAt := if ok && loaded then now else c.loadedAt
    failures := if ok then 0 else c.failures + 1
    lastTry := now
    visits := if queued.any (fun e => kindOf e.path == .history) then c.visits else 0
    since := if queued.isEmpty then 0 else c.since }

/-- The wait after `n` failed syncs in a row: 0, then 30 s doubled each time, at most 10 min. -/
def podBackoff (n : Nat) : Nat := if n == 0 then 0 else min 600000 (30000 * 2 ^ (min 5 (n - 1)))

/-- Visits that make a history flush due; a history change older than `podHistoryWait` ms is due
too. History goes to the pod in batches: a visit is not one request. -/
def podHistoryBatch : Nat := 10
def podHistoryWait : Nat := 300000
/-- A full read of the pod again after this many ms (changes made on another device). -/
def podReloadAfter : Nat := 900000

/-- What the host does now with the copy: `load` (read the pod), `flush` (send the queued
changes) or "" (nothing), and in how many ms to ask again (0: after the next change). A bookmark
change is due at once; history in batches. After a failure the next try waits `podBackoff`. -/
def PodCopy.due (c : PodCopy) (now : Nat) : String × Nat :=
  if c.pod.isEmpty then ("", 0) else
  let ready := c.lastTry + podBackoff c.failures
  if c.failures > 0 && now < ready then ("", ready - now) else
  if !c.loaded then ("load", 0) else
  let queued := c.entries.filter (·.queued)
  let marks := queued.any (fun e => kindOf e.path == .bookmark || kindOf e.path == .feeds)
  let days := queued.any (fun e => kindOf e.path == .history)
  let flushAt := c.since + podHistoryWait
  if marks || (days && (c.visits ≥ podHistoryBatch || now ≥ flushAt)) then ("flush", 0)
  else if now ≥ c.loadedAt + podReloadAfter then ("load", 0)
  else if days then ("", flushAt - now)
  else ("", c.loadedAt + podReloadAfter - now)

/-- The copy after the person saved the pod address or the access token, or pressed "Sync now"
(issue https://github.com/danbri/factoidal-core/issues/1500): no failure wait, and a full read is
due at once (`syncNow_due`). Queued changes stay queued. The last fact (`reach`) and the time of
the last try (`lastTry`) stay until the sync ends, so Settings shows when that fact was found.
Cost of not having it (moto g06, build cb4f59ee6a, 2026-12-09): a token saved after a 401 waited
for the failure backoff (up to 10 minutes, kept across a restart), and Settings kept the old 401. -/
def PodCopy.syncNow (c : PodCopy) : PodCopy :=
  { c with failures := 0, loadedAt := 0, loaded := false }

/-- Kind: behaviour. Says: after `syncNow`, a copy with a pod address has a sync due now (a load),
whatever its failures, last try and queued changes were. Does not say: that the sync succeeds. -/
theorem syncNow_due (c : PodCopy) (now : Nat) (h : c.pod.isEmpty = false) :
    (c.syncNow.due now).1 = "load" := by
  simp [PodCopy.syncNow, PodCopy.due, h, podBackoff]

#print axioms syncNow_due

#guard
  let c : PodCopy := { pod := "https://pod.example/" }
  match c.record (bookmarkPath "https://a.test/") "{\"x\":1}" 10 with
  | .ok c' => c'.queuedCount == 1 && c'.since == 10 && c'.visits == 0 && c'.view.length == 1 &&
      (PodCopy.ofText c'.text).queuedCount == 1 && (PodCopy.ofText c'.text).pod == "https://pod.example/"
  | .error _ => false
#guard ((({ pod := "p" } : PodCopy).record settingsPath "{}" 0).toOption.isNone)
-- History is due in batches; a bookmark at once; nothing before the first read.
#guard
  let c : PodCopy := { pod := "https://pod.example/", loaded := true, loadedAt := 1000 }
  let visit := fun (c : PodCopy) (t : Nat) => (c.record (historyPath 0) "{}" t).toOption.getD c
  let nine := (List.range 9).foldl (fun c i => visit c (1000 + i)) c
  (nine.due 2000).1 == "" && ((visit nine 2001).due 2002).1 == "flush" &&
    (nine.due (1000 + podHistoryWait)).1 == "flush" &&
    (((c.record (bookmarkPath "u") "{}" 5).toOption.getD c).due 6).1 == "flush" &&
    (({ pod := "p" } : PodCopy).due 0).1 == "load"
-- A failure waits 30 s, then 60 s.
#guard
  let c : PodCopy := { pod := "p", loaded := true }
  let failed := c.settle [] "HTTP 503" false 1000
  failed.failures == 1 && (failed.due 2000).1 == "" && (failed.due 2000).2 == 29000 &&
    podBackoff 2 == 60000 && podBackoff 99 == 600000
-- A failed copy waits; after `syncNow` a load is due at once and the old fact stays until it ends.
#guard
  let c : PodCopy := { pod := "p", loaded := true }
  let failed := ((c.settle [] "HTTP 401" false 1000).settle [] "HTTP 401" false 2000).settle [] "HTTP 401" false 3000
  (failed.due 4000).1 == "" && (failed.syncNow.due 4000) == ("load", 0) &&
    failed.syncNow.reach == "HTTP 401" && failed.syncNow.lastTry == 3000 &&
    (PodCopy.ofText failed.syncNow.text).due 4000 == ("load", 0)
-- Settle: a change made during the sync is kept, merged, still queued; a written one is not.
#guard
  let c : PodCopy := { pod := "p", loaded := true }
  let path := historyPath 0
  let va := ({ url := "https://a.test/", time := 1 } : Visit).text
  let vb := ({ url := "https://b.test/", time := 2 } : Visit).text
  let a := (historyDoc "1970-01-01" [va]).toString
  let ab := (historyDoc "1970-01-01" (union [va] [vb])).toString
  let sent := (c.record path a 1).toOption.getD c
  let done := sent.settle [{ path, body := a, etag := "\"t1\"" }] "reachable" false 2
  let later := (sent.record path ab 3).toOption.getD c
  let merged := later.settle [{ path, body := a, etag := "\"t1\"" }] "reachable" false 4
  done.queuedCount == 0 && done.since == 0 && done.visits == 0 &&
    merged.queuedCount == 1 && (merged.entries.head?.map (·.etag)) == some "\"t1\"" &&
    (merged.entries.head?.map (·.body)) == some ab

private def runProfileOp (name : String) (request : Json) : Except String Json := do
  let some answer ← op name request | throw "browser profile operation is unavailable"
  let some result := parse answer | throw "browser profile operation returned invalid JSON"
  return result

/-- The text size of a page at `url`: its website's own size (a pinch set it), else the size of
Settings (issue 1568). -/
def Settings.textSizeFor (s : Settings) (url : String) : Nat :=
  (s.siteTextSizes.lookup (WebFeeds.hostOf url)).getD s.textSize

/-- `sizes` with the size of `site` set to `n`. A size equal to the default of Settings removes
the site's own size, so the site follows the default again. -/
def setSiteTextSize (sizes : List (String × Nat)) (site : String) (n default : Nat) : List (String × Nat) :=
  let rest := sizes.filter (·.1 != site)
  if n == default || site.isEmpty then rest else ((site, n) :: rest).take 1000

private def siteTextSizesJson (sizes : List (String × Nat)) : Json :=
  .array (sizes.map fun (site, n) => .object [("foafnaut:site", .string site), ("foafnaut:textSize", num n)])

#guard ({siteTextSizes := [("www.gutenberg.org", 175)]} : Settings).textSizeFor "https://www.gutenberg.org/cache/epub/11/pg11-images.html" == 175
#guard ({textSize := 125, siteTextSizes := [("www.gutenberg.org", 175)]} : Settings).textSizeFor "https://example.org/" == 125
#guard setSiteTextSize [("a.test", 150)] "a.test" 100 100 == [] && setSiteTextSize [] "a.test" 150 100 == [("a.test", 150)]

/-- The text size of a page and the zoom to draw it with (`textSizeFor` of a profile transaction):
the chosen size, the system text size from the host's facts (`osTextCategory`, iOS Dynamic Type;
`osFontScaleMilli`, Android's font scale in thousandths), the size drawn and its zoom
(`textScalePercent`) at the request's `zoomUnit`, and the state label. -/
def textSizeAnswer (settings : Settings) (request : Json) : Json :=
  let chosen := settings.textSizeFor (str request "url")
  let os := WebSelection.osTextPercent (str request "osTextCategory")
    (match request.field? "osFontScaleMilli" with | some (.number n) => n.toNat? | _ => none)
  let unit := natField request "zoomUnit" 100
  let (lo, hi) := WebSelection.pinchScaleLimits chosen
  .object [("textSize", num chosen), ("osText", num os), ("drawn", num (WebSelection.drawnTextSize chosen os)),
    ("textScalePercent", num (WebSelection.textSizeZoom chosen os (max 1 unit))),
    ("label", .string (WebSelection.textSizeLabel chosen)), ("minScale", num lo), ("maxScale", num hi)]

#guard (textSizeAnswer {} (.object [("url",.string "https://a.test/"),("zoomUnit",num 300)])).field? "textScalePercent" == some (num 300)
#guard (textSizeAnswer {textSize := 125} (.object [("url",.string "https://a.test/"),("zoomUnit",num 300),
  ("osTextCategory",.string "UICTContentSizeCategoryXL")])).field? "drawn" == some (num 140)
#guard (textSizeAnswer {} (.object [("osFontScaleMilli",num 1300)])).field? "textScalePercent" == some (num 130)

/-- Canonical runtime values accompany every native settings read/write. Hosts
need no independent default, alias or permission parser. -/
def desktopRuntimeFields (settings : Settings) : List (String × Json) :=
  [("scripts",.string (WebRuntimeSettings.storedScriptSetting settings.scripts)),
    ("permitAudio",.bool settings.permitAudio),("boringMode",.bool settings.boringMode),
    ("sound",.bool settings.sound),("textSize",num settings.textSize),
    ("textSizeLabel",.string (WebSelection.textSizeLabel settings.textSize)),
    -- The chrome settings that the host puts in each `shell` (issue 1609).
    ("toolbar",.object [("toolbarSize",num settings.toolbarSize),("haptics",.bool settings.haptics)])]

/-- A whole profile transaction, using the existing WebState operations and
the original JSON-LD bodies. Reads and skipped visits give no new snapshot. -/
def profileTransaction (request : Json) : Except String String := do
  let stored ← readProfile (str request "snapshot")
  -- With a pod address in Settings and the host's copy of the pod (`pod`), bookmarks and history
  -- are the pod's (`PodCopy.view`): the ones kept on the device are not read, and a change to
  -- them goes to the copy, queued for the pod (issue 1500). Settings stay on the device.
  let remotePod := (storedSettings stored).remotePod
  let hasPod := (request.field? "pod").isSome
  let copy := (PodCopy.ofText (str request "pod")).forPod remotePod
  let podMode := hasPod && !remotePod.isEmpty
  let resources := if podMode then stored.filter (fun entry => !podKind entry.1) ++ copy.view else stored
  let action := str request "action"
  let page := str request "page"
  let pageAnswer := fun rs => runProfileOp "statePage" (.object
    [("page", .string page), ("resources", profileResources rs), ("localProfile", .bool true)])
  if action == "themeRead" then return (Json.object [themeShell (storedTheme resources)]).toString
  if action == "desktopSettingsRead" then
    let settings := storedSettings resources
    let zoom := settings.textZoomUnit.toList.flatMap fun unit =>
      [("textZoom", num settings.textZoom), ("textZoomUnit", num unit)]
    let search := if settings.search.isEmpty then [] else [("search", .string settings.search)]
    let encoding := if settings.encoding.isEmpty then [] else [("encoding", .string (encodingSetting settings.encoding))]
    return (Json.object (themeShell ((themeChoice settings.theme).getD "next") ::
      (zoom ++ search ++ encoding ++ [("tlsRoots", .string (tlsRootsUsed settings.tlsRoots)),
        ("remotePod", .string settings.remotePod),
        ("feeds", .array ((feedsOf resources).map fun (u, n) => .object [("url", .string u), ("name", .string n)]))] ++
        desktopRuntimeFields settings ++
        [("diagnostics",WebRuntimeSettings.audioDiagnostics settings.permitAudio true)]))).toString
  if action == "show" then return (← pageAnswer resources).toString
  -- Text size (issue 1568): the size of a page and its zoom, and the rule of a pinch gesture.
  if action == "textSizeFor" then return (textSizeAnswer (storedSettings resources) request).toString
  if action == "pinchPlan" then
    return WebSelection.pinchPlan ((storedSettings resources).textSizeFor (str request "site"))
  if action == "bookmarked" then
    return (Json.object [("bookmarked", .bool (bookmarkedIn resources (str request "url")))]).toString
  if action == "read" then
    return (← runProfileOp "stateRead" (.object [("resources", profileResources resources)])).toString
  -- The new tab page with its feeds (`WebFeeds`); the cache draws it at once.
  if action == "newTabPage" then
    return (Json.object [("url", .string WebShell.desktopNewTabURL), ("page", .string "newtab"),
      ("source", .string (WebFeeds.newTabSource (feedsOf resources) (feedCacheOf resources)))]).toString
  if action == "feedsDue" then
    let (urls, wait) := WebFeeds.due (feedsOf resources) (feedCacheOf resources) (natField request "now")
    return (Json.object [("feeds", .array (urls.map .string)), ("waitMs", num wait)]).toString
  if action == "feedsSettle" || action == "feedAdd" || action == "feedRemove" then
    let now := natField request "now"
    let feeds := feedsOf resources
    let (path, body) ← if action == "feedsSettle" then do
        let results := match (request.field? "result").bind (·.field? "results") with
          | some (.array rs) => rs.map WebFeeds.Result.ofJson
          | _ => []
        pure (feedCachePath, (feedCacheDoc (WebFeeds.settle feeds (feedCacheOf resources) results now)).toString)
      else do
        let typed := (str request "argument").trimAscii.toString
        let url := (WebFeeds.feedUrl typed).toOption.getD typed
        let next ← if action == "feedRemove" then pure (feeds.filter (·.1 != url)) else do
          let url ← match WebFeeds.feedUrl typed with | .ok u => pure u | .error e => throw e
          if feeds.any (·.1 == url) then pure feeds
          else if feeds.length ≥ WebFeeds.maxFeeds then throw "at most 20 feeds"
          else pure (feeds ++ [(url, "")])
        pure (feedsPath, (feedsDoc next now).toString)
    let (kept, podField) ← if podMode && podKind path then do
        let copy' ← copy.record path body now
        pure ([], [("pod", Json.string copy'.text)])
      else do
        let local_ := replaceProfileResource stored path body
        let snapshot := profileSnapshot local_
        if snapshot.utf8ByteSize > profileMaxBytes then throw "browser profile exceeds its byte limit"
        let podField := if hasPod then
          [("pod", Json.string (copy.forPod (storedSettings local_).remotePod).text)] else []
        pure ([("snapshot", Json.string snapshot)], podField)
    return (Json.object (kept ++ podField)).toString
  -- Settings, "Sync now", and a saved access token (the host asks): no failure wait, a read now.
  if action == "podSyncNow" then
    return (Json.object (if podMode then [("pod", Json.string copy.syncNow.text)] else [])).toString
  let theme ← if action == "theme" then
    match chooseTheme (storedTheme resources) (str request "argument") with
    | some choice => pure (some choice)
    | none => throw "unknown chrome theme"
    else pure none
  let search := if action == "search" then
    [("search", .string (searchStored (str request "argument")))] else []
  let encoding := if action == "encoding" then
    [("encoding", .string (encodingSetting (str request "argument")))] else []
  let scripts ← if action == "scripts" then do
    let some (.string argument) := request.field? "argument" | throw "page script engine choice required"
    let some choice := WebRuntimeSettings.setting? argument | throw "unknown page script engine"
    pure [("scripts", Json.string choice)]
    else pure []
  let audio ← if action == "permitAudio" then do
    let some (.string argument) := request.field? "argument" | throw "sound permission choice required"
    let some choice := WebRuntimeSettings.chooseAudio (storedSettings resources).permitAudio argument |
      throw "sound permission must be on, off or toggle"
    pure [("permitAudio", Json.bool choice)]
    else pure []
  let tlsRoots := if action == "tlsRoots" then
    [("tlsRoots", .string (tlsRootsSetting (str request "argument")))] else []
  let pod ← if action == "storageRoot" then
      match podAddress (str request "argument") with
      | .ok url => pure [("remotePod", Json.string url)]
      | .error reason => throw reason
    else pure []
  let boring ← if action == "boringMode" then
    match chooseBoring (storedSettings resources).boringMode (str request "argument") with
    | some choice => pure [("boringMode", Json.bool choice)]
    | none => throw "boring mode must be on, off or toggle"
    else pure []
  let sound ← if action == "sound" then
    match chooseSound (storedSettings resources).sound (str request "argument") with
    | some choice => pure [("sound", Json.bool choice)]
    | none => throw "sound must be on, off or toggle"
    else pure []
  let settingsNow := storedSettings resources
  let textSizeFields ← if action == "textSize" then do
      -- From Settings (no `site`): the default; with `site`: that website's own size.
      let site := str request "site"
      let current := if site.isEmpty then settingsNow.textSize else settingsNow.textSizeFor site
      let some n := WebSelection.textSizeAsk (str request "argument") current |
        throw "text size must be up, down, reset or a step of Safari's page zoom"
      if site.isEmpty then pure [("textSize", num n)]
      else pure [("siteTextSizes", siteTextSizesJson
        (setSiteTextSize settingsNow.siteTextSizes (WebFeeds.hostOf site) n settingsNow.textSize))]
    else if action == "textSizePinch" then do
      -- The end of a pinch on a page: the website's size is the step nearest to its size times
      -- the pinch scale (`factor`, thousandths).
      let site := str request "site"
      if site.isEmpty then throw "a pinch needs the page's site"
      let n := WebSelection.pinchTextSize (settingsNow.textSizeFor site) (natField request "factor" 1000)
      pure [("siteTextSizes", siteTextSizesJson
        (setSiteTextSize settingsNow.siteTextSizes (WebFeeds.hostOf site) n settingsNow.textSize))]
    else pure []
  let hapticsFields ← if action == "haptics" then
    match chooseBoring (storedSettings resources).haptics (str request "argument") with
    | some choice => pure [("haptics", Json.bool choice)]
    | none => throw "haptics must be on, off or toggle"
    else pure []
  let toolbarFields ← if action == "toolbarSize" then
      match (str request "argument").toNat? with
      | some n => pure [("toolbarSize", num (WebShell.toolbarSizeSetting n))]
      | none => throw "toolbar size must be a number of percent"
    else pure []
  let stateAction ←
    if theme.isSome || action == "textZoom" || action == "textSize" || action == "textSizePinch" || action == "search" || action == "encoding" ||
        action == "scripts" || action == "permitAudio" || action == "tlsRoots" ||
        action == "storageRoot" || action == "boringMode" || action == "sound" || action == "toolbarSize" || action == "haptics" then pure "stateSettings"
    else if action == "visit" then pure "stateVisit"
    else if action == "bookmark" then pure "stateBookmark"
    else if action == "unbookmark" then pure "stateUnbookmark"
    else throw "unknown browser profile operation"
  let tags := ((str request "argument").splitOn ",").map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  let fields := [("url", .string (str request "url")), ("title", .string (str request "title")),
    ("from", .string (str request "from")), ("now", num (natField request "now"))] ++
    (if tags.isEmpty then [] else [("tags", .array (tags.map .string))]) ++
    (theme.toList.map fun choice => ("theme", .string choice)) ++
    search ++ encoding ++ scripts ++ audio ++ tlsRoots ++ pod ++ boring ++ sound ++ textSizeFields ++ toolbarFields ++ hapticsFields ++
    (if action == "textZoom" then
      [("textZoom", num (natField request "textZoom")), ("textZoomUnit", num (natField request "textZoomUnit"))] else [])
  let plan ← runProfileOp stateAction (.object fields)
  if plan.field? "skip" == some (.bool true) then return "{}"
  let path := str plan "path"
  let plan ← match resources.lookup path with
    | some currentBody => runProfileOp stateAction (.object (fields ++ [("current", .string currentBody)]))
    | none => pure plan
  let some (.string body) := plan.field? "body" | throw "browser profile write has no body"
  if kindOf path == .other || str plan "path" != path then throw "browser profile write changed its path"
  let next := replaceProfileResource resources path body
  -- A bookmark or history change in pod mode goes to the copy of the pod; the device's
  -- snapshot does not change. Every other change goes to the snapshot.
  let (kept, podField) ← if podMode && podKind path then do
      let copy' ← copy.record path body (natField request "now")
      pure ([], [("pod", Json.string copy'.text)])
    else do
      let local_ := replaceProfileResource stored path body
      let snapshot := profileSnapshot local_
      if snapshot.utf8ByteSize > profileMaxBytes then throw "browser profile exceeds its byte limit"
      -- A new pod address starts an empty copy (`forPod`); a saved address, new or the same,
      -- makes a read due at once (`syncNow`, issue 1500).
      let forNew := copy.forPod (storedSettings local_).remotePod
      let podField := if hasPod then
        [("pod", Json.string (if action == "storageRoot" then forNew.syncNow else forNew).text)] else []
      pure ([("snapshot", Json.string snapshot)], podField)
  let response ← if page.isEmpty then pure [] else do
    let .object response ← pageAnswer next | throw "browser profile page returned no document"
    pure response
  let runtime := if stateAction == "stateSettings" then
    let before := storedSettings resources
    let after := storedSettings next
    desktopRuntimeFields after ++ [("tlsRoots", .string (tlsRootsUsed after.tlsRoots)),
      ("remotePod", .string after.remotePod), ("diagnostics",
      WebRuntimeSettings.audioDiagnostics (!before.permitAudio && after.permitAudio))]
    else []
  return (Json.object (kept ++ podField ++
    (theme.toList.map themeShell ++ search ++ encoding ++ runtime ++ response))).toString

#guard let saved := profileTransaction (.object [("action",.string "visit"),
    ("url",.string "https://example.test/steel"),("title",.string "Steel Archive"),("now",num 4000)])
  match saved.toOption >>= parse >>= (·.field? "snapshot") with
  | some (.string snapshot) =>
    ((profileSearch "steel archive" snapshot).toOption.map Prod.fst) ==
      some [("History", "https://example.test/steel", "Steel Archive")] &&
    (profileSearch "other" snapshot).toOption.map Prod.fst == some []
  | _ => false

private def snapshotOfFeeds (r : Except String String) : String :=
  match r.toOption >>= parse >>= (·.field? "snapshot") with | some (.string v) => v | _ => ""
private def sampleFeedResult : WebFeeds.Result :=
  { url := "https://a.test/rss",
    outcome := .ok { title := "A feed", items := [{ title := "Item one", link := "https://a.test/1", date := "2026-12-08" }] } }
-- The feed list (WebFeeds): add, remove, and the cache after a fetch; the new tab page shows it.
#guard
  let added := snapshotOfFeeds (profileTransaction (.object [("action",.string "feedAdd"),
    ("argument",.string "https://a.test/rss"),("now",num 1000)]))
  let settled := snapshotOfFeeds (profileTransaction (.object [("action",.string "feedsSettle"),
    ("snapshot",.string added),("now",num 2000),("result",.object [("results",.array [
      (WebFeeds.Result.json sampleFeedResult)])])]))
  let page := match (profileTransaction (.object [("action",.string "newTabPage"),("snapshot",.string settled)])).toOption >>= parse with
    | some j => str j "source"
    | none => ""
  let removed := snapshotOfFeeds (profileTransaction (.object [("action",.string "feedRemove"),
    ("argument",.string "https://www.w3.org/news/feed/"),("snapshot",.string settled),("now",num 3000)]))
  ((readProfile added).toOption.map (fun rs => feedsOf rs)) == some (WebFeeds.defaults ++ [("https://a.test/rss", "")]) &&
  (page.splitOn "<a href=\"https://a.test/1\">Item one</a> <span class=\"src\">A feed, 2026-12-08</span>").length == 2 &&
  (page.splitOn "W3C News: not loaded yet").length == 2 &&
  ((readProfile removed).toOption.map feedsOf) == some [("https://hnrss.org/frontpage", "Hacker News"), ("https://a.test/rss", "")] &&
  (profileTransaction (.object [("action",.string "feedAdd"),("argument",.string "ftp://a.test/")])).isOk == false

-- The bookmark star (issue 1473): a bookmark makes the page bookmarked, an unbookmark removes it;
-- the store keeps the bookmark as an LWS resource (`bookmarkPath`), a schema.org BookmarkAction.
private def snapshotOf (r : Except String String) : String :=
  match r.toOption >>= parse >>= (·.field? "snapshot") with | some (.string v) => v | _ => ""
private def starredAnswer (snapshot url : String) : Option String :=
  (profileTransaction (.object [("action",.string "bookmarked"),("url",.string url),("snapshot",.string snapshot)])).toOption
#guard starredAnswer "" "https://example.test/a" == some "{\"bookmarked\":false}"
#guard let marked := snapshotOf (profileTransaction (.object [("action",.string "bookmark"),
    ("url",.string "https://example.test/a"),("title",.string "A"),("now",num 5000)]))
  starredAnswer marked "https://example.test/a" == some "{\"bookmarked\":true}" &&
  starredAnswer marked "https://example.test/b" == some "{\"bookmarked\":false}" &&
  ((readProfile marked).toOption.map (·.map Prod.fst)) == some [bookmarkPath "https://example.test/a"] &&
  (let unmarked := snapshotOf (profileTransaction (.object [("action",.string "unbookmark"),
      ("url",.string "https://example.test/a"),("now",num 6000),("snapshot",.string marked)]));
    starredAnswer unmarked "https://example.test/a" == some "{\"bookmarked\":false}")
-- The TLS trust anchors and the remote pod are settings of the profile.
#guard let chosen := snapshotOf (profileTransaction (.object [("action",.string "tlsRoots"),("argument",.string "webpki")]))
  ((profileTransaction (.object [("action",.string "desktopSettingsRead"),("snapshot",.string chosen)])).toOption >>= parse >>=
    (·.field? "tlsRoots")) == some (.string "webpki")
#guard (profileTransaction (.object [("action",.string "desktopSettingsRead")])).toOption.any (·.contains "\"tlsRoots\":\"platform\"")
#guard let pod := snapshotOf (profileTransaction (.object [("action",.string "storageRoot"),("argument",.string "https://pod.example/me/")]))
  ((profileTransaction (.object [("action",.string "desktopSettingsRead"),("snapshot",.string pod)])).toOption >>= parse >>=
    (·.field? "remotePod")) == some (.string "https://pod.example/me/")
#guard (profileTransaction (.object [("action",.string "storageRoot"),("argument",.string "http://pod.example/")])).isOk == false
-- Boring mode: on by default in a settings read; a toggle turns it off and the read says so.
#guard (profileTransaction (.object [("action",.string "desktopSettingsRead")])).toOption.any (·.contains "\"boringMode\":true")
#guard let off := snapshotOf (profileTransaction (.object [("action",.string "boringMode"),("argument",.string "toggle")]))
  (profileTransaction (.object [("action",.string "desktopSettingsRead"),("snapshot",.string off)])).toOption.any
    (·.contains "\"boringMode\":false")
-- Text size (issue 1568): Settings steps the default; a pinch sets the site's own size; the read
-- for a page gives the site's size times the system size, as a zoom at the screen's unit.
#guard (profileTransaction (.object [("action",.string "desktopSettingsRead")])).toOption.any
  (·.contains "\"textSize\":100,\"textSizeLabel\":\"Text size: 100%\"")
#guard let up := snapshotOf (profileTransaction (.object [("action",.string "textSize"),("argument",.string "up")]))
  (profileTransaction (.object [("action",.string "desktopSettingsRead"),("snapshot",.string up)])).toOption.any
    (·.contains "\"textSize\":115")
#guard (profileTransaction (.object [("action",.string "textSize"),("argument",.string "120")])).isOk == false
#guard let pinched := snapshotOf (profileTransaction (.object [("action",.string "textSizePinch"),
    ("site",.string "https://www.gutenberg.org/cache/epub/11/pg11-images.html"),("factor",num 1500)]))
  let read := fun (url : String) => (profileTransaction (.object [("action",.string "textSizeFor"),("url",.string url),
    ("zoomUnit",num 300),("osTextCategory",.string "UICTContentSizeCategoryL"),("snapshot",.string pinched)])).toOption
  read "https://www.gutenberg.org/cache/epub/11/" == some "{\"textSize\":150,\"osText\":100,\"drawn\":150,\"textScalePercent\":450,\"label\":\"Text size: 150%\",\"minScale\":334,\"maxScale\":2000}" &&
    (read "https://example.org/").any (·.contains "\"textSize\":100")
#guard (profileTransaction (.object [("action",.string "pinchPlan"),("site",.string "https://a.test/")])).toOption.any
  (·.contains "\"maxScale\":3000")
-- Sound (issue 1528): on by default in a settings read; "off" turns it off, the read says so, and
-- the other settings stay.
#guard (profileTransaction (.object [("action",.string "desktopSettingsRead")])).toOption.any (·.contains "\"sound\":true")
#guard let off := snapshotOf (profileTransaction (.object [("action",.string "sound"),("argument",.string "off")]))
  (profileTransaction (.object [("action",.string "desktopSettingsRead"),("snapshot",.string off)])).toOption.any
    (fun r => r.contains "\"sound\":false" && r.contains "\"boringMode\":true")
#guard (profileTransaction (.object [("action",.string "sound"),("argument",.string "loud")])).isOk == false

#guard profileEdit false "bookmark" == none && profileEdit true "bookmark" == some "bookmark"
#guard (profileTransaction (.object [("action", .string "visit"), ("url", .string "foafnaut:history")])).toOption == some "{}"
#guard (profileTransaction (.object [("action", .string "read"), ("snapshot", .string "invalid")])).isOk == false

#guard chooseTheme "next" "" == some "dark" && chooseTheme "dark" "" == some "light"
#guard (profileTransaction (.object [("action",.string "theme"),("argument",.string "unknown")])).isOk == false
#guard (profileTransaction (.object [("action",.string "themeRead")])).toOption ==
  some "{\"shell\":{\"theme\":\"next\"}}"
#guard let written := profileTransaction (.object [("action",.string "theme"),("argument",.string "arcade")])
  let snapshot := written.toOption >>= parse >>= (·.field? "snapshot")
  match snapshot with
  | some (.string source) =>
    (profileTransaction (.object [("action",.string "themeRead"),("snapshot",.string source)])).toOption ==
      some "{\"shell\":{\"theme\":\"arcade\"}}"
  | _ => false

#guard let existing : Settings := {search := "duckduckgo", textZoom := 175, scripts := "quickjs"}
  let seeded := profileSnapshot [(settingsPath, existing.doc.toString)]
  let request := Json.object [("action",.string "theme"),("argument",.string "classic"),("snapshot",.string seeded)]
  match (profileTransaction request).toOption >>= parse >>= (·.field? "snapshot") with
  | some (.string snapshot) =>
    let value := ((readProfile snapshot).toOption >>= (·.lookup settingsPath) >>= parse).map Settings.ofDoc
    value.any fun s => s.theme == "classic" && s.search == "duckduckgo" &&
      s.textZoom == 175 && s.scripts == "quickjs"
  | _ => false

#print axioms themeCommand_untrusted
#guard let original : Settings := {theme := "arcade", scripts := "quickjs", textZoom := 175}
  let snapshot := profileSnapshot [(settingsPath, original.doc.toString)]
  let write := profileTransaction (.object [("action", .string "textZoom"), ("textZoom", num 265),
    ("textZoomUnit", num 200), ("snapshot", .string snapshot)])
  match write.toOption >>= parse >>= (·.field? "snapshot") with
  | some (.string saved) =>
    (profileTransaction (.object [("action", .string "desktopSettingsRead"), ("snapshot", .string saved)])).toOption ==
      some (Json.object [themeShell "arcade", ("textZoom", num 265), ("textZoomUnit", num 200),
        ("tlsRoots",.string "platform"),("remotePod",.string ""),("feeds",.array (WebFeeds.defaults.map fun (u, n) => .object [("url",.string u),("name",.string n)])),
        ("scripts",.string "quickjs"),("permitAudio",.bool false),("boringMode",.bool true),("sound",.bool true),
        ("textSize",num 100),("textSizeLabel",.string "Text size: 100%"),
        ("toolbar",.object [("toolbarSize",num 100),("haptics",.bool false)]),
        ("diagnostics",.array [])]).toString &&
    ((readProfile saved).toOption.bind (·.lookup settingsPath) >>= parse).map
      (fun json => let next := Settings.ofDoc json; (next.theme, next.scripts)) == some ("arcade", "quickjs")
  | _ => false

-- The toolbar size from Settings (issue 1609): saved, read back, and given to the host as `toolbar`.
#guard
  match (profileTransaction (.object [("action",.string "toolbarSize"),("argument",.string "166")])).toOption >>= parse with
  | some answer =>
    answer.field? "toolbar" == some (.object [("toolbarSize",num 166),("haptics",.bool false)]) &&
    (match answer.field? "snapshot" with
     | some (.string saved) =>
       (profileTransaction (.object [("action",.string "desktopSettingsRead"),("snapshot",.string saved)])).toOption.any
         (·.contains "\"toolbar\":{\"toolbarSize\":166,\"haptics\":false}")
     | _ => false)
  | none => false
#guard (profileTransaction (.object [("action",.string "toolbarSize"),("argument",.string "big")])).toOption.isNone

#guard
  let template := "https://example.test/?q=%s"
  let write := profileTransaction (.object [("action", .string "search"), ("argument", .string template)])
  match write.toOption >>= parse >>= (·.field? "snapshot") with
  | some (.string saved) =>
    let cleared := profileTransaction (.object [("action", .string "search"), ("argument", .string ""),
      ("snapshot", .string saved)])
    (profileSearch "test" saved).toOption.map Prod.snd == some template &&
      match cleared.toOption >>= parse >>= (·.field? "snapshot") with
      | some (.string reset) => (profileSearch "test" reset).toOption.map Prod.snd == some ""
      | _ => false
  | _ => false

#print axioms untouched_profile_resource
#print axioms profileEdit_requires_typing

end WebState
