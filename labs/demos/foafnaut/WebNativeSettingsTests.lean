import WebDocument

open L4Factoidal

private def obj (fields : List (String × JSON.Json)) : JSON.Json := .object fields
private def ask (operation : String) (fields : List (String × JSON.Json) := [])
    (source : String := "") : Option JSON.Json := do
  let text ← (WebDocument.run source (obj (("op",.string operation)::fields)) 320 180).toOption
  (JSON.parseJson text).toOption

private def profile (action : String) (argument : JSON.Json := .string "")
    (snapshot : String := "") : Option JSON.Json :=
  (WebState.profileTransaction (obj [("action",.string action),("argument",argument),
    ("snapshot",.string snapshot)])).toOption >>= WebState.parse

private def snapshotOf (answer : JSON.Json) : Option String := do
  let .string snapshot ← answer.field? "snapshot" | none
  return snapshot

private def diagnostics (answer : JSON.Json) : List JSON.Json :=
  match answer.field? "diagnostics" with | some (.array ds) => ds | _ => []

private def runtimeFields (answer : JSON.Json) : Option (String × Bool) := do
  let .string scripts ← answer.field? "scripts" | none
  let .bool audio ← answer.field? "permitAudio" | none
  return (scripts,audio)

#guard (profile "desktopSettingsRead" >>= runtimeFields) == some ("bubblepop",false)
#guard (profile "scripts" (.string " QuickJS-NG ") >>= runtimeFields) == some ("quickjs",false)
#guard (profile "scripts" (.string "BubblePopJS") >>= runtimeFields) == some ("bubblepop",false)
#guard (profile "scripts" (.string "none") >>= runtimeFields) == some ("none",false)
#guard (profile "scripts" (.string "unknown")).isNone
#guard (profile "permitAudio" (.string "true")).isNone
#guard (profile "permitAudio" (.bool true)).isNone
#guard (WebState.profileTransaction (obj [("action",.string "permitAudio")])).isOk == false

-- Both persistent and memory-only hosts feed this same snapshot reduction.
private def audioRoundTrip : Option (List Bool) := do
  let enabled ← profile "permitAudio" (.string "on")
  let saved ← snapshotOf enabled
  let restored ← profile "desktopSettingsRead" (.string "") saved
  let repeated ← profile "permitAudio" (.string "on") saved
  let disabled ← profile "permitAudio" (.string "toggle") saved
  return [runtimeFields enabled == some ("bubblepop",true),
    (diagnostics enabled).length == 1, (diagnostics restored).length == 1,
    (diagnostics repeated).isEmpty, runtimeFields disabled == some ("bubblepop",false),
    (diagnostics disabled).isEmpty]
#guard audioRoundTrip == some [true,true,true,true,true,true]

private def seeded (settings : WebState.Settings) : String :=
  (obj [("format",.string "foafnaut-profile-1"),("resources",.array [
    obj [("path",.string WebState.settingsPath),("body",.string settings.doc.toString)]])]).toString

private def malformedAudio : String :=
  (obj [("format",.string "foafnaut-profile-1"),("resources",.array [
    obj [("path",.string WebState.settingsPath),("body",.string
      (obj [("foafnaut:scripts",.string "QUICKJS-NG"),("foafnaut:permitAudio",.string "true")]).toString)]])]).toString
#guard (profile "desktopSettingsRead" (.string "") malformedAudio >>= runtimeFields) == some ("quickjs",false)
#guard (profile "desktopSettingsRead" (.string "") malformedAudio).any fun reply => (diagnostics reply).isEmpty

-- A non-runtime Settings write still returns the two canonical runtime fields.
private def retained (action argument : String) : Option (String × Bool) := do
  let saved := seeded {scripts := "QuickJS-NG",permitAudio := true}
  let answer ← profile action (.string argument) saved
  runtimeFields answer
#guard retained "theme" "dark" == some ("quickjs",true)
#guard retained "search" "https://example.test/?q=%s" == some ("quickjs",true)
#guard retained "encoding" "sjis" == some ("quickjs",true)

private def settingsBody (answer : JSON.Json) : Option WebState.Settings := do
  let snapshot ← snapshotOf answer
  let document ← WebState.parse snapshot
  let .array resources ← document.field? "resources" | none
  let entry ← resources.find? fun item => item.field? "path" == some (.string WebState.settingsPath)
  let .string text ← entry.field? "body" | none
  return WebState.Settings.ofDoc (← WebState.parse text)

#guard let old : WebState.Settings := {
    theme := "arcade"
    textZoom := 175
    textZoomUnit := some 100
    search := "https://example.test/?q=%s"
    encoding := "Shift_JIS"
    fonts := ["serif"]
    fallback := ["sans"]
    classicUI := false
    liberal := false }
  (profile "scripts" (.string "quickjs") (seeded old) >>= settingsBody).any fun next =>
    next.scripts == "quickjs" && next.theme == old.theme && next.textZoom == old.textZoom &&
    next.textZoomUnit == old.textZoomUnit && next.search == old.search && next.encoding == old.encoding &&
    next.fonts == old.fonts && next.fallback == old.fallback && next.classicUI == old.classicUI &&
    next.liberal == old.liberal && !next.permitAudio

private def route (document base href : String) : Option JSON.Json :=
  ask "shellRoute" [("document",.string document),("base",.string base),
    ("href",.string href),("nativeProfile",.bool true)]

#guard (route "foafnaut://settings" "foafnaut://settings" "foafnaut://scripts/QuickJS-NG" >>=
  (·.field? "preference")).any fun effect =>
    effect.field? "action" == some (.string "scripts") && effect.field? "argument" == some (.string "quickjs")
#guard (route "foafnaut://settings" "foafnaut://settings" "foafnaut://permit-audio/on" >>=
  (·.field? "preference")).any fun effect => effect.field? "action" == some (.string "permitAudio")
#guard (route "https://example.test/" "foafnaut://settings" "foafnaut://permit-audio/on" >>=
  (·.field? "preference")).isNone
#guard (route "https://example.test/" "foafnaut://settings" "foafnaut://scripts/none" >>=
  (·.field? "preference")).isNone
#guard (ask "shellRoute" [("document",.string "https://example.test/"),
  ("address",.string ":scripts none"),("nativeProfile",.bool true)] >>=
  (·.field? "preference")).any fun effect => effect.field? "argument" == some (.string "none")
#guard (WebRoute.nativeFormRoute {} "foafnaut://settings" "foafnaut://settings"
  "foafnaut://permit-audio/on" "get" "" true 0 1).isNone

private def startup (setting : String) (scripts : Nat) (form : Bool)
    (availability : Option JSON.Json := none) : Option JSON.Json :=
  ask "scriptPlan" ([("setting",.string setting),("scripts",.number (toString scripts)),
    ("formInput",.bool form)] ++ availability.toList.map ("availability",·))
private def builtinOnly : JSON.Json := obj [("engines",.array [.string "quickjs",.string "bubblepop"]),
  ("module",.bool false),("aotLoaded",.bool false)]
private def wasmGuest : JSON.Json := obj [("engines",.array [.string "quickjs",.string "bubblepop"]),
  ("module",.bool true),("aotLoaded",.bool false)]
private def aotGuest : JSON.Json := obj [("engines",.array [.string "quickjs",.string "bubblepop"]),
  ("module",.bool true),("aotLoaded",.bool true)]

#guard [false,true].all fun form => [0,1,10].all fun scripts =>
  (startup "none" scripts form).any fun reply => reply.field? "run" == some (.bool false)
#guard (startup "quickjs" 0 true (some wasmGuest)).any fun reply =>
  reply.field? "engine" == some (.string "quickjs") && reply.field? "run" == some (.bool true)
#guard (startup "quickjs" 0 true (some builtinOnly)).any fun reply =>
  reply.field? "engine" == some (.string "quickjs") && reply.field? "run" == some (.bool false) &&
  reply.field? "marker" == some (.string "JS REFUSED") && (diagnostics reply).length == 1
#guard (startup "quickjs" 1 false (some aotGuest)).any fun reply => reply.field? "run" == some (.bool false)
#guard (startup "bubblepop" 1 false (some builtinOnly)).any fun reply => reply.field? "run" == some (.bool true)
#guard (startup "bubblepop" 0 false).any fun reply => reply.field? "run" == some (.bool false)

-- Actual native inspection counts this handler flag; only a deliberately stale
-- caller would describe this author-bearing form as a zero-source form.
private def handlerForm := "<form><input oninput='console.log(1)'></form>"
#guard (WebDocument.inspect (DOM.parseHtmlDocument handlerForm) "file:///form.html").toOption.any fun reply =>
  reply.field? "handlers" == some (.bool true) && reply.field? "hasForm" == some (.bool true)
#guard !(WebRenderScript.inputOnlyAllowed (DOM.parseHtmlDocument handlerForm))
#guard (WebRenderScript.defaultInputPlan (DOM.parseHtmlDocument handlerForm) 2 0 false).isNone

private def authorPage := "<div id=target style='width:80px;height:24px;background:blue'></div><script>console.log(1)</script>"
private def authorDOM := DOM.parseHtmlDocument authorPage
private def skipped (notice : String := "") : JSON.Json := obj [
  ("scripting",.bool false),("scriptDisposition",.string "skipped"),("scriptNotice",.string notice)]

#guard !(WebDocument.explicitScriptSkip (obj [("scriptDisposition",.string "skipped")]))
#guard !(WebDocument.explicitScriptSkip (obj [("scripting",.bool true),("scriptDisposition",.string "skipped")]))
#guard !(WebDocument.explicitScriptSkip (obj [("scripting",.string "false"),("scriptDisposition",.string "skipped")]))
#guard !(WebDocument.inspect authorDOM "file:///author.html" (obj [("scripting",.bool false)])).isOk
#guard (WebDocument.inspect authorDOM "file:///author.html" (skipped)).toOption.any fun reply =>
  reply.field? "scripts" == some (.array []) && reply.field? "modules" == some (.number "0")
#guard !(WebRenderScript.inputOnlyAllowed authorDOM)

private def laid (source : String) (request : JSON.Json) : Option WebDocument.Laid :=
  (WebDocument.layOut {} ⟨source,WebDocument.layoutRequest request,320,180,0,[],[],(none,none)⟩).toOption

#guard (laid authorPage (skipped)).isSome
#guard (laid authorPage (obj [("scripting",.bool false)])).isNone
-- The skip disposition changes no unsupported stylesheet or SVG feature policy.
#guard (laid ("<link rel=stylesheet href=missing.css>" ++ authorPage) (skipped)).isNone
#guard (laid "<svg xmlns='http://www.w3.org/2000/svg'><unknown/></svg>"
  (obj [("url",.string "file:///unknown.svg"),("scripting",.bool false),
    ("scriptDisposition",.string "skipped")])).isNone

private def noticeGeometry : Option (List Bool) := do
  let source := "<style>#target:first-child{width:80px}#target:nth-child(2){width:120px}</style>" ++
    "<div id=target style='height:24px;background:blue'></div><script>console.log(1)</script>"
  let dom := DOM.parseHtmlDocument source
  let target ← dom.getElementById 0 "target"
  let before ← laid source (obj [])
  let after ← laid source (skipped "Unavailable")
  let first ← before.boxes.find? (·.source == target)
  let next ← after.boxes.find? (·.source == target)
  let reads := ((WebDocument.measure {} (skipped "Unavailable")) dom 320 180 [] none).1
  let styles ← after.styles.get.toOption
  let computed ← styles[target]?
  let hit := WebHit.nodeAtAnswer after.dom after.scene after.boxes (next.x+2) (next.y+2) 0 0
  return [after.dom.getElementById 0 "target" == some target,
    next.y > first.y, reads target 17 "" == WebDocument.readAnswer after target 17,
    hit.field? "node" == some (.number (toString target)),
    after.scene.glyphRuns.any (fun run => run.text.contains "Unavailable"),
    first.width == 80 && next.width == 120,
    reads target 20 "" == some (Rendering.ComputedValues.text computed)]
#guard noticeGeometry == some [true,true,true,true,true,true,true]
#guard WebDocument.layoutRequest (skipped "Unavailable") != WebDocument.layoutRequest (skipped)

#guard (ask "desktopSettingsPage" [("scripts",.string "quickjs"),("permitAudio",.bool true)]).any fun reply =>
  match reply.field? "source" with
  | some (.string source) => source.contains "foafnaut://scripts/quickjs" &&
      source.contains "Sound permission: on" && source.contains "foafnaut://permit-audio/off"
  | _ => false


private def noticeFonts (notice : String) (fallbackOnly : Bool := false) : Option JSON.Json :=
  ask "bundledFonts" [("scripting",.bool false),("scriptDisposition",.string "skipped"),
    ("scriptNotice",.string notice),("fallbackOnly",.bool fallbackOnly)] authorPage

-- A graphic-only source still needs text fonts for the browser's notice. The
-- fallback query must also see non-ASCII notice glyphs, independently of page text.
#guard (noticeFonts "Unavailable").any fun reply =>
  match reply.field? "fonts" with
  | some (.array fonts) => !fonts.isEmpty
  | _ => false
#guard (noticeFonts "題" true).any fun reply =>
  match reply.field? "fonts" with
  | some (.array fonts) => !fonts.isEmpty
  | _ => false
