import WebDocument

/-! System fonts in `bundledFonts` and in the font load
(https://github.com/danbri/factoidal/issues/1233). The `#guard` lines use a fake inventory.
The `#eval` reads a CJK font that a Linux system installs, when one is present, loads it under its
system token and lays Japanese text out with it; with none present it prints SKIP. -/

open L4Factoidal

private def obj := JSON.Json.object

private def ask (fields : List (String × JSON.Json)) (source : String) : Option JSON.Json := do
  let text ← (WebDocument.run source (obj (("op",.string "bundledFonts")::fields)) 320 180).toOption
  (JSON.parseJson text).toOption

private def face (id family : String) (weight : Int := 0) : JSON.Json :=
  obj [("id",.string id),("family",.string family),("weight",.number (toString weight))]

private def families (answer : Option JSON.Json) (key : String) : List String :=
  match answer.bind (·.field? key) with
  | some (.array items) => items.filterMap (·.getString? "family")
  | _ => []

private def japanese := "<p>日本語のテキスト</p>"
private def linuxCjk : List (String × JSON.Json) :=
  [("platform",.string "linux"),("weightScale",.string "fontconfig"),
   ("systemFaces",.array [face "/f/wqy.ttc" "WenQuanYi Zen Hei" 80, face "/f/dejavu.ttf" "DejaVu Sans" 80])]

-- No inventory: the pinned Japanese fallbacks, no system face.
#guard (families (ask [] japanese) "fonts").contains "Noto Sans JP Kana"
#guard families (ask [] japanese) "systemFonts" == []
-- A Linux inventory with a CJK family: that family draws the kana and Han, and the pinned
-- Japanese fallbacks are not asked for. Latin stays on the pinned Noto Sans.
#guard families (ask linuxCjk japanese) "systemFonts" == ["WenQuanYi Zen Hei"]
#guard !(families (ask linuxCjk japanese) "fonts").contains "Noto Sans JP Kana"
#guard (families (ask linuxCjk japanese) "fonts").contains "Noto Sans"
-- The request turns system fonts off: as with no inventory.
#guard families (ask (("systemFonts",.bool false) :: linuxCjk) japanese) "systemFonts" == []
-- Apple: Helvetica Neue is the first font; the pinned Noto Sans is not asked for. A script face
-- loads after the standard items (`after`); a generic face first.
private def appleAnswer := ask [("platform",.string "ios"),
  ("systemFaces",.array [face "HelveticaNeue" "Helvetica Neue", face "HiraginoSans-W3" "Hiragino Sans"])]
  japanese
#guard families appleAnswer "systemFonts" == ["Helvetica Neue", "Hiragino Sans"]
#guard !(families appleAnswer "fonts").contains "Noto Sans"
#guard match appleAnswer.bind (·.field? "systemFonts") with
  | some (.array [a, b]) => a.field? "after" == some (.number "0") && a.field? "mode" == some (.number "0") &&
      b.field? "mode" == some (.number "1") && b.getString? "name" == some "system:file:0:HiraginoSans-W3"
  | _ => false
-- Emoji stay on the pinned set even when the system has an emoji family.
#guard families (ask [("platform",.string "ios"),
  ("systemFaces",.array [face "AppleColorEmoji" "Apple Color Emoji"])] "<p>😀</p>") "systemFonts" == []

/-! Expected failures: https://github.com/danbri/factoidal-core/issues/1482 (sbix, variable
instances, named installed families). Each line holds while the gap is open; when the feature
lands the line fails and is turned into a real assertion. -/
-- sbix-only faces (Apple Color Emoji) are refused.
#guard ((Rendering.FontPolicy.readDirectory ⟨#[0,1,0,0, 0,2, 0,32, 0,1, 0,0,
    115,98,105,120, 0,0,0,0, 0,0,0,44, 0,0,0,0,
    104,101,97,100, 0,0,0,0, 0,0,0,44, 0,0,0,0]⟩).toOption.bind
    (fun dir => (Rendering.FontPolicy.systemFormat dir).toOption)).isNone
-- A page that names an installed family (`Georgia`) gets the serif face, not that family: no
-- system choice names Georgia.
#guard !(families (ask [("platform",.string "macos"), ("systemFaces",.array [face "Georgia" "Georgia",
  face "Times-Roman" "Times"])] "<p style='font-family:Georgia'>Text</p>") "systemFonts").contains "Georgia"

/-- Installed CJK fonts that Linux distributions place here, in order. -/
private def cjkCandidates : List (String × String) := [
  ("/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc", "Noto Sans CJK JP"),
  ("/usr/share/fonts/truetype/wqy/wqy-zenhei.ttc", "WenQuanYi Zen Hei")]

#eval show IO Unit from do
  let mut found := none
  for (path, family) in cjkCandidates do
    if ← System.FilePath.pathExists path then
      found := some (path, family)
      break
  let some (path, family) := found | IO.println "SKIP system CJK font: none installed"; return
  let fail := fun (what : String) => IO.userError s!"system font {path}: {what}"
  -- The engine chooses the face from the inventory and names its token.
  let fields := [("platform",.string "linux"),("weightScale",.string "fontconfig"),
    ("systemFaces",.array [obj [("id",.string path),("family",.string family),
      ("weight",.number "80"),("face",.number "0")]])]
  let some answer := ask fields japanese | throw (fail "no bundledFonts answer")
  let some (.array [choice]) := answer.field? "systemFonts" | throw (fail s!"no system choice: {answer.toString}")
  let some name := choice.getString? "name" | throw (fail "no token")
  let bytes ← IO.FS.readBinFile path
  -- The token reads the file at its face index, through the format check and the policy.
  let font ← IO.ofExcept ((WebDocument.readHeldFont bytes family name).mapError fail)
  for ch in "日本語のテキスト".toList do
    let g ← IO.ofExcept ((font.face.glyph font.bytes ch).mapError fail)
    if g == 0 then throw (fail s!"no glyph for {ch}")
  -- The engine holds it and draws the page with it.
  let (e, loaded) := WebDocument.fontLoadBin {} bytes family name 1
  let some reply := (JSON.parseJson loaded).toOption | throw (fail loaded)
  unless reply.getString? "family" == some family do throw (fail s!"load answer {loaded}")
  let (_, drawn) ← WebDocument.compile e japanese (obj [("op",.string "render")]).toString 320 180
  if drawn.startsWith "{\"error\"" then throw (fail s!"render: {drawn.take 200}")
  IO.println s!"PASS system CJK font {family} ({path}): {bytes.size} bytes, 8 glyphs, render {drawn.length} bytes"
