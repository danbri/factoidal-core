import WebDocument

open L4Factoidal

private def request (fields : List (String × JSON.Json) := []) : JSON.Json :=
  .object ([("op",.string "documentRuntimePlan"),("url",.string "https://example.test/p/"),
    ("liberal",.bool true)] ++ fields)

private def answer (html : String) (fields : List (String × JSON.Json) := [])
    (width : Nat := 480) (height : Nat := 240) : Option JSON.Json := do
  let text ← (WebDocument.run html (request fields) width height).toOption
  (JSON.parseJson text).toOption

private def starts (html : String) (fields : List (String × JSON.Json) := [])
    (width : Nat := 480) (height : Nat := 240) : Option Bool := do
  let value ← answer html fields width height
  let .bool starts ← value.field? "startSession" | none
  return starts

private def frames := "@keyframes motion { from {opacity:1} to {opacity:0.25} }"
private def animationPage (declarations : String) : String :=
  "<style>" ++ frames ++ " #box{" ++ declarations ++ "}</style><div id=box>Box</div>"

#guard starts "<p>Static page</p>" == some false
#guard starts (animationPage "transition:opacity 1s") == some false
#guard starts (animationPage "animation:none") == some false
#guard starts (animationPage "animation:unknown 1s") == some false
#guard starts ("<style>" ++ frames ++ " #absent{animation:motion 1s}</style><p>Static</p>") == some false
#guard starts (animationPage "animation:motion 1s linear") == some true
#guard starts (animationPage "animation:motion 1s linear paused") == some true
#guard starts (animationPage "animation:motion 1s linear 5s backwards") == some true
#guard starts (animationPage "animation:motion 0s forwards") == some true
#guard starts (animationPage "animation:motion 1s" ++ "<script>console.log('author')</script>") == some false
#guard starts (animationPage "animation:motion 1s" ++ "<input onfocus='f()'>") == some false
#guard starts (animationPage "animation:motion 1s" ++ "<iframe srcdoc='<p>Child</p>'></iframe>") == some false
#guard starts (animationPage "animation:motion 1s" ++ "<script type=application/json>{}</script>") == some true
#guard ((answer (animationPage "animation:motion 1s")).bind (·.field? "runPageScripts")) == some (.bool false)

private def conditional := "<style>" ++ frames ++
  " @media (min-width:400px) { #box{animation:motion 1s} }</style><div id=box>Box</div>"
#guard starts conditional [] 320 240 == some false
#guard starts conditional [] 480 240 == some true
-- Native scaling supplies both fields: 640 device pixels are 320 CSS pixels at 2x.
#guard starts conditional [("zoomUnit",.number "200"),("textScalePercent",.number "200")]
  640 480 == some false
-- The ratio alone retains the default text scale, which means 50% relative zoom.
#guard starts conditional [("zoomUnit",.number "200")] 640 480 == some true

private def linked := "<link rel=stylesheet href=sheet.css><div id=box>Box</div>"
private def linkDOM := DOM.parseHtmlDocument linked
private def linkId := ((linkDOM.treeOrder 0).find? fun id => DOM.Dom.isHtmlElement (linkDOM.get id) "link").getD 0
private def sheet (source : String) : JSON.Json := .object [
  ("nodeId",.number (toString linkId)),("url",.string "https://example.test/p/sheet.css"),
  ("source",.string source)]
private def animatedSheet := frames ++ " #box{animation:motion 1s}"
#guard starts linked == some false
#guard starts linked [("resources",.array [sheet animatedSheet])] == some true
#guard starts linked [("resources",.array [sheet "@import 'animation.css';"])] == some false
#guard starts linked [("resources",.array [sheet "@import 'animation.css';"]),
  ("imported",.array [.object [("url",.string "https://example.test/p/animation.css"),
    ("source",.string animatedSheet)]])] == some true

-- Discovery reads the existing CSS engine; it does not instantiate either JS engine.
#guard let state := (WebDocument.runIn {} (animationPage "animation:motion 1s") (request []) 480 240).1
       state.scripts.session.isNone && state.scripts.leanSession.isNone
