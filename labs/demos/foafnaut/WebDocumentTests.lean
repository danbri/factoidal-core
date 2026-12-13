import WebDocument

open L4Factoidal

#guard WebDocument.bundledFontRuns (DOM.parseHtmlDocument
  "<title>題</title><style>/* বাংলা */</style><script>const a = 'ש'</script><template>ไทย</template><p>&#x531;&amp;</p>") ==
  #["Ա&"]

private def json (fields : List (String × JSON.Json)) : JSON.Json := .object fields
private def resource (id : Nat) (source : String) : JSON.Json :=
  json [("nodeId",.number (toString id)),("source",.string source)]
private def withSheets (dom : DOM.Dom) (sources : List String)
    (fields : List (String × JSON.Json) := []) : JSON.Json :=
  let ids := (dom.treeOrder 0).toList.filter fun id => DOM.Dom.isHtmlElement (dom.get id) "link"
  json (("resources",.array ((ids.zip sources).map fun (id,source) => resource id source))::fields)
private def size (html : String) (sources : List String) : Option Float := do
  let dom := DOM.parseHtmlDocument html
  let rules ← (WebDocument.rules dom (withSheets dom sources)).toOption
  let styles ← (Rendering.CSS.computeAll dom rules).toOption
  let id ← dom.getElementById 0 "target"
  return (← styles[id]?).fontSize
private def editedInput := "<form><input id=field name=q value=original placeholder=hint></form>"

/-- Exercise the same command-to-render path the desktop uses after keyboard input. -/
private def editedInputText (value : JSON.Json) : Option (List String) := do
  let dom := DOM.parseHtmlDocument editedInput
  let id ← dom.getElementById 0 "field"
  let command := json [("op",.string "setValue"),("nodeId",.number (toString id)),("value",value)]
  let request := WebDocument.layoutRequest (json [("commands",.array [command])])
  let laid ← (WebDocument.layOut {} ⟨editedInput,request,320,180,0,[],[],(none,none)⟩).toOption
  return laid.scene.glyphRuns.toList.map (·.text)

#guard editedInputText (.string "typed") == some ["typed"]
#guard editedInputText (.string "") == some ["hint"]
#guard editedInputText .null == some ["original"]

#guard WebRender.styleTypeSupported ""
#guard WebRender.styleTypeSupported "text/css"
#guard WebRender.styleTypeSupported "TEXT/CsS"
#guard !WebRender.styleTypeSupported " text/css "
#guard !WebRender.styleTypeSupported "text/css; charset=utf-8"
#guard WebRender.styleSource (DOM.parseHtmlDocument "<style type='TEXT/CsS'>p{color:red}</style>") == "p{color:red}"
#guard WebRender.styleSource (DOM.parseHtmlDocument "<style type='text/css; charset=utf-8'>p{color:red}</style>") == ""
#guard size "<style type='TEXT/CsS'>p{font-size:10px}</style><p id=target>A</p>" [] == some 10

private def sheetSource := "<style>p{font-size:10px}</style><link rel=stylesheet href=one.css><style>p{font-size:30px}</style><p id=target>A</p>"
-- Embedded/external sheets share document source order, rather than grouping
-- fetched sheets at the beginning or end of the cascade.
#guard size sheetSource ["p{font-size:20px}"] == some 30
#guard size "<style>p{font-size:10px}</style><link rel=stylesheet href=one.css><p id=target>A</p>" ["p{font-size:20px}"] == some 20
#guard size "<link rel=stylesheet href=one.css><style>p{font-size:30px}</style><p id=target style='font-size:40px'>A</p>" ["p{font-size:20px!important}"] == some 20
#guard size "<link rel=stylesheet href=one.css><p id=target style='font-size:40px!important'>A</p>" ["p{font-size:20px!important}"] == some 40
#guard size "<link rel=stylesheet href=one.css><link rel=stylesheet href=two.css><p id=target>A</p>" ["p{font-size:20px}","p{font-size:24px}"] == some 24

-- XML pages with an XSLT stylesheet: discovery, engine choice, HTML output.
private def xmlPage := "<?xml version=\"1.0\"?><?xml-stylesheet type=\"text/xsl\" href=\"a.xsl\"?><r><t>Hi</t></r>"
private def xslt (version body : String) : String :=
  s!"<xsl:stylesheet version=\"{version}\" xmlns:xsl=\"http://www.w3.org/1999/XSL/Transform\"><xsl:template match=\"/\">{body}</xsl:template></xsl:stylesheet>"
private def page (version : String) : Option (String × String) :=
  (WebXslt.transform xmlPage (xslt version "<html><head><title/></head><body><div/><br/><p><xsl:value-of select=\"r/t\"/></p></body></html>") "file:///p.xml" "file:///a.xsl").toOption
#guard (WebXslt.stylesheetHref xmlPage).toOption == some (some "a.xsl")
#guard (WebXslt.stylesheetHref "<!doctype html><p>&lt;?xml-stylesheet?&gt; <?xml-stylesheet href=a?></p>").toOption == some none
#guard (WebXslt.stylesheetHref "<p>plain</p>").toOption == some none
#guard (WebXslt.stylesheetHref "<?xml version=\"1.0\"?><r/>").toOption == some none
#guard (WebXslt.stylesheetHref "<?xml version=\"1.0\"?><?xml-stylesheet type=\"text/css\" href=\"a.css\"?><r/>").toOption.isNone
#guard (WebXslt.stylesheetHref "<?xml version=\"1.0\"?><?xml-stylesheet type=\"text/xsl\" href=\"#s\"?><r/>").toOption.isNone
#guard (WebXslt.stylesheetHref "<?xml version=\"1.0\"?><?xml-stylesheet type='text/xsl' href='a.xsl'?><r>").toOption.isNone
#guard WebXslt.pseudoAttrs "type='text/xsl' href=\"a b.xsl\"" == [("type","text/xsl"),("href","a b.xsl")]
#guard WebXslt.expandEmptyTags "<title/><br/><a b=\"/>\"/><!-- <i/> --><p>x</p>" == "<title></title><br/><a b=\"/>\"></a><!-- <i/> --><p>x</p>"
#guard (page "1.0").map (·.2) == some "xslt-1.0"
#guard (page "3.0").map (·.2) == some "xslt-4 (version 3.0)"
#guard (page "4.0").map (·.2) == some "xslt-4 (version 4.0)"
#guard ["1.0","3.0","4.0"].all fun version => match page version with
  | some (text,_) => (text.splitOn "<p>Hi</p>").length == 2
  | none => false
#guard (page "1.0").map (fun p => (p.1.splitOn "<title></title>").length) == some 2
#guard (page "9.0").isNone
#guard (WebXslt.transform xmlPage "<notxslt version=\"1.0\"/>" "u" "s").toOption.isNone
#guard (WebXslt.transform xmlPage "<broken" "u" "s").toOption.isNone
#guard match WebXslt.transform xmlPage "<xsl:stylesheet version=\"1.0\" xmlns:xsl=\"http://www.w3.org/1999/XSL/Transform\"><xsl:output method=\"text\"/><xsl:template match=\"/\">a&lt;b</xsl:template></xsl:stylesheet>" "u" "s" with
  | .ok (text,_) => text == "<!doctype html><pre>a&lt;b</pre>"
  | _ => false
-- A stylesheet can reach no other document: both engines stop with a refusal
-- or an empty result, never with file content.
#guard (WebXslt.transform xmlPage (xslt "1.0" "<xsl:copy-of select=\"document('/etc/passwd')\"/>") "u" "s").toOption.all (fun r => (r.1.splitOn "root:").length == 1)
#guard (WebXslt.transform xmlPage (xslt "3.0" "<xsl:copy-of select=\"unparsed-text('/etc/passwd')\"/>") "u" "s").toOption.isNone

private def externalDOM := DOM.parseHtmlDocument "<link rel=stylesheet href=one.css><p>A</p>"
private def linkId := ((externalDOM.treeOrder 0).find? fun id => DOM.Dom.isHtmlElement (externalDOM.get id) "link").getD 0
#guard (WebDocument.rules externalDOM (json [])).toOption.isNone
#guard (WebDocument.rules externalDOM (json [("resources",.array [resource linkId "p{}",resource linkId "p{}"])])).toOption.isNone
#guard (WebDocument.rules externalDOM (json [("resources",.string "bad")])).toOption.isNone
#guard size "<link rel=stylesheet href=one.css disabled><p id=target>A</p>" [] == some 16
#guard size "<style media=print>p{font-size:90px}</style><p id=target>A</p>" [] == some 16
#guard size "<style media=print>p{display:grid;unknown-print-property:unsupported}</style><p id=target>A</p>" [] == some 16
-- A media feature with no viewport (no width given to `rules`) does not hold (MediaQuery).
#guard size "<style media='screen and (min-width:1px)'>p{font-size:90px}</style><p id=target>A</p>" [] == some 16
#guard size "<link rel=stylesheet href=one.css type=text/plain><p id=target>A</p>" [] == some 16


private def urlDOM := DOM.parseHtmlDocument "<base href='./assets/'><base href='https://ignored.test/'><link rel=stylesheet href='../css/main.css'><script src='./scripts/app.js'></script><p>A</p>"
private def inspected := (WebDocument.inspect urlDOM "https://example.test/a/page.html").toOption.getD (.object [])
#guard inspected.field? "baseURL" == some (.string "https://example.test/a/assets/")
#guard match inspected.field? "stylesheets" with
  | some (.array [sheet]) => sheet.field? "url" == some (.string "https://example.test/a/css/main.css")
  | _ => false
#guard match inspected.field? "scripts" with
  | some (.array [script]) => script.field? "url" == some (.string "https://example.test/a/assets/scripts/app.js")
  | _ => false
#guard inspected.field? "startupScripts" == some (.number "1")

private def startupScriptsOf (html : String) (request : JSON.Json := json []) : Option JSON.Json :=
  (WebDocument.inspect (DOM.parseHtmlDocument html) "https://example.test/" request).toOption.bind
    (·.field? "startupScripts")

#guard startupScriptsOf "<p>Static document</p>" == some (.number "0")
#guard startupScriptsOf "<script type=application/json>{}</script>" == some (.number "0")

-- A page whose only script is an event handler content attribute says so (`handlers`).
#guard WebDocument.hasHandlerAttributes (DOM.parseHtmlDocument "<body onload='f()'><p>A</p>")
#guard !WebDocument.hasHandlerAttributes (DOM.parseHtmlDocument "<body one-x=1 on=1><p>A</p>")
#guard inspected.field? "handlers" == some (.bool false)
#guard match WebDocument.inspect (DOM.parseHtmlDocument "<body onload='f()'>") "https://example.test/" with
  | .ok value => value.field? "handlers" == some (.bool true) &&
      value.field? "startupScripts" == some (.number "1")
  | .error _ => false

-- The scripting snapshot is the authoritative MIME classifier. Legacy classic
-- types survive inspection and data blocks remain inert.
private def ecmaInspection := WebDocument.inspect
  (DOM.parseHtmlDocument "<script type=' text/ecmascript '>classic()</script><script type='application/json'>{}</script>")
  "https://example.test/"
#guard match ecmaInspection with
  | .ok value => match value.field? "scripts" with
    | some (.array [script]) => script.field? "kind" == some (.string "classic") &&
        script.field? "source" == some (.string "classic()")
    | _ => false
  | .error _ => false
-- A module script is the script session's to fetch and run (`LeanJSModules`): the page is
-- accepted, and the host is given no script for it.
#guard match WebDocument.inspect (DOM.parseHtmlDocument "<script type=' module '>export{}</script>") "https://example.test/" with
  | .ok value => value.field? "scripts" == some (.array []) && value.field? "modules" == some (.number "1") &&
      value.field? "startupScripts" == some (.number "1")
  | .error _ => false

private def mixedScriptHTML :=
  "<body onload='f()' onresize='g()'><script>const a=1</script><script src='b.js'></script>" ++
  "<script type=module>export{}</script><script type=application/json>{}</script>"
#guard startupScriptsOf mixedScriptHTML == some (.number "4")
#guard startupScriptsOf mixedScriptHTML
  (json [("scripting",.bool false),("scriptDisposition",.string "skipped")]) == some (.number "0")

-- With scripting off there is no module to start a session for (issue 1161)
#guard (((WebDocument.inspect (DOM.parseHtmlDocument "<p>x</p>") "https://example.test/").toOption.bind
  (·.field? "modules")) == some (.number "0"))
#guard WebDocument.documentTitle (L4Factoidal.DOM.parseHtmlDocument "<title>  Two\n  words </title>") == "Two words"
#guard WebDocument.documentTitle (L4Factoidal.DOM.parseHtmlDocument "<p>none</p>") == ""

private def dynamicHTML := "<link rel=stylesheet href=font.css><p id=target>stale</p><span>office</span>"
private def dynamicDOM := DOM.parseHtmlDocument dynamicHTML
private def target := (dynamicDOM.getElementById 0 "target").getD 0
private def command : JSON.Json := json [("op",.string "setTextContent"),("nodeId",.number (toString target)),("value",.string "November2026 café edited")]
private def dynamicOptions (op : String) (fontData : String := "") :=
  withSheets dynamicDOM ["body{font-family:Arial;font-size:20px;line-height:28px;background:white;color:black}span{font-size:28px}"]
    [("op",.string op),("commands",.array [command]),("fontData",.string fontData)]
private def requested : Option (List (String × Nat × String)) := do
  let dom ← (WebDocument.prepareDOM dynamicHTML (dynamicOptions "fontRequests")).toOption
  let rules ← (WebDocument.rules dom (dynamicOptions "fontRequests")).toOption
  let requests ← (WebRenderFontRequests.collectDOMWithRules dom rules).toOption
  return requests.toList.map fun request => (request.family,request.pixelSize,request.text)
#guard requested == some [("Arial",20," "),("Arial",20,"November2026"),("Arial",20,"café"),("Arial",20,"edited"),("Arial",28,"office")]
#guard (WebDocument.run dynamicHTML (dynamicOptions "fontRequests") 420 100).toOption.isSome
#guard (WebDocument.run dynamicHTML (dynamicOptions "render") 420 100).toOption.isSome
-- A style sheet link that a script removed after the host fetched its sheet (2026-11-14): the
-- sheet is left out and the page is drawn; before, the request was refused. With no script
-- commands, a resource for a node that is no style sheet link is still refused.
private def dynamicLink := ((dynamicDOM.treeOrder 0).find? fun id => DOM.Dom.isHtmlElement (dynamicDOM.get id) "link").getD 0
private def unlink : JSON.Json := json [("op",.string "removeChild"),
  ("parent",.number (toString ((dynamicDOM.get dynamicLink).parent.getD 0))),("nodeId",.number (toString dynamicLink))]
#guard (WebDocument.run dynamicHTML (withSheets dynamicDOM ["body{font-size:20px}"]
  [("op",.string "render"),("commands",.array [unlink]),("fontData",.string "")]) 420 100).toOption.isSome
#guard (WebDocument.run dynamicHTML (json [("op",.string "render"),("resources",.array [resource target "p{}"])]) 420 100).toOption.isNone
#guard WebDocument.staleResourceLeftOut (json [("commands",.array [unlink])]) && !WebDocument.staleResourceLeftOut (json [("commands",.array [])]) &&
  !WebDocument.staleResourceLeftOut (json [])
#guard (WebDocument.run dynamicHTML (json [("op",.string "fontRequests"),("resources",.array [resource 1048576 "p{}"])]) 420 100).toOption.isNone
#guard (WebDocument.run "<p>A</p>" (json [("resources",.string "bad")]) 420 100).toOption.isNone

-- Both shaping requests and rendering accept the same text scale: at least 50, no maximum.
private def textScaleOptions (percent : JSON.Json) (op : String := "render") :=
  json [("op",.string op),("textScalePercent",percent)]
#guard (WebDocument.run "<p>A</p>" (textScaleOptions (.number "150")) 200 100).toOption.isSome
#guard (WebDocument.run "<p>A</p>" (textScaleOptions (.number "49")) 200 100).toOption.isNone
#guard (WebDocument.run "<p>A</p>" (textScaleOptions (.number "251")) 200 100).toOption.isSome
#guard (WebDocument.run "<p>A</p>" (textScaleOptions (.number "2000")) 200 100).toOption.isSome
#guard (WebDocument.run "<p>A</p>" (textScaleOptions (.number "100000")) 200 100).toOption.isSome
#guard (WebDocument.run "<p>A</p>" (textScaleOptions (.number "150.5")) 200 100).toOption.isNone
#guard (WebDocument.run "<p>A</p>" (textScaleOptions (.string "150")) 200 100).toOption.isNone
#guard (WebDocument.run "<p>A</p>" (textScaleOptions (.number "49") "fontRequests") 200 100).toOption.isNone

-- Selection and window commands: the host sends only numbers and positions.
private def textOf (selection : JSON.Json) (html : String := "<p>Hello big world</p><p>Next</p>") : Option String := do
  let output ← (WebDocument.run html (json [("op",.string "selectedText"),("selection",selection)]) 400 200).toOption
  let (value,_) ← (JSON.parseJsonText output).toOption
  match value.field? "text" with | some (.string text) => some text | _ => none
#guard textOf (.string "all") == some "Hello big world\nNext"
#guard textOf (.string "all") (html := "<p>one <b>two</b> three</p>") == some "one two three"
#guard textOf (.array [.number "0",.number "0",.number "0",.number "0"]) == some ""
#guard (textOf (.array [.number "0",.number "0"])).isNone
#guard (WebDocument.run "<p>A</p>" (json [("selection",.string "all")]) 200 100).toOption.isSome
-- Find in page (Command-F): matches of the laid-out text, case folded, across inline elements.
private def findOf (query : String) (current : Nat := 0)
    (html : String := "<p>Hel<b>lo</b> wor<i>ld</i></p><p>HELLO again, hello</p>") : Option (Nat × Nat × Nat) := do
  let output ← (WebDocument.run html (json [("op",.string "findInPage"),
    ("find",json [("query",.string query),("current",.number (toString current))])]) 400 300).toOption
  let (value,_) ← (JSON.parseJsonText output).toOption
  let count ← match value.field? "count" with | some (.number n) => n.toNat? | _ => none
  let at_ ← match value.field? "current" with | some (.number n) => n.toNat? | _ => none
  let rects := match value.field? "rects" with | some (.array r) => r.length | _ => 0
  some (count,at_,rects)
#guard findOf "hello" == some (3,0,1)
#guard findOf "Hello" 4 == some (3,1,1)
#guard findOf "lo wor" == some (1,0,1)
#guard findOf "LO   WORLD" == some (1,0,1)
#guard findOf "zzz" == some (0,0,0)
#guard findOf "" == some (0,0,0)
-- A native wheel answer uses the current laid-out page and clamps at both ends.
private def wheelPosition (offset : Nat) (motion : Int) : Option Nat := do
  let output ← (WebDocument.run "<p style='height:600px'>Tall page</p>"
    (json [("shell",json [("scroll",.number (toString offset))]),("nativeScroll",.bool true),
      ("wheelMotion",.number (toString motion))]) 400 240).toOption
  let (value,_) ← (JSON.parseJsonText output).toOption
  match value.field? "scrollPosition" with | some (.number n) => n.toNat? | _ => none

#guard wheelPosition 0 0 == none
#guard wheelPosition 0 (-17) == some 17
#guard wheelPosition 17 20 == some 0
#guard match wheelPosition 0 (-4000) with
  | some bottom => bottom > 250 && bottom < 600 && wheelPosition bottom (-5) == some bottom
  | none => false

-- A frame with find draws its marks: more primitives than the same frame without.
private def findPrimitives (find : Bool) : Option Nat := do
  let output ← (WebDocument.run "<p>one two one</p>" (json ([("binary",.bool false)] ++
    (if find then [("find",json [("query",.string "one")])] else []))) 300 100).toOption
  let (value,_) ← (JSON.parseJsonText output).toOption
  match value.field? "primitiveCount" with | some (.number n) => n.toNat? | _ => none
#guard match findPrimitives true, findPrimitives false with
  | some a, some b => a == b+2 | _, _ => false
private def primitives (request : JSON.Json) : Option JSON.Json := do
  let output ← (WebDocument.run "<p>A</p>" request 200 100).toOption
  let (value,_) ← (JSON.parseJsonText output).toOption
  value.field? "primitiveCount"
#guard primitives (json []) != primitives (json [("selection",.string "all")])
private def historyField' (request : List (String × JSON.Json)) (key : String) : Option JSON.Json := do
  let output ← (WebDocument.run "" (json request) 1 1).toOption
  let (value,_) ← (JSON.parseJsonText output).toOption
  value.field? key
#guard historyField' [("op",.string "download"),("url",.string "https://a.test/report"),
    ("contentType",.string "text/html"),("disposition",.string "attachment; filename=old.html")]
  "name" == some (.string "old.html")
private def externalMail : String := "mailto:author@example.test?subject=one%20two"

#guard historyField'
  [("op",.string "shellRoute"),("address",.string externalMail),("nativeOutside",.bool true)]
  "route" == some (.string "outside")

private def externalOpen (committed : String) (activated : Bool) : Option JSON.Json :=
  historyField' [("op",.string "desktopOutsideOpen"),("committed",.string committed),
    ("href",.string externalMail),("activated",.bool activated)] "open"

#guard externalOpen externalMail true == some (.string externalMail)
#guard externalOpen "https://example.test/" true == some .null
#guard externalOpen externalMail false == some .null

private def menu (number : Nat) (percent : Nat := 100) : Option String :=
  (WebDocument.run "" (json [("op",.string "command"),("command",.number (toString number)),("textScalePercent",.number (toString percent))]) 1 1).toOption
#guard menu 1 == some "{\"action\":\"zoomIn\",\"textScalePercent\":110}"
#guard menu 2 == some "{\"action\":\"zoomOut\",\"textScalePercent\":90}"
#guard menu 3 300 == some "{\"action\":\"zoomReset\",\"textScalePercent\":100}"
-- On a 3x phone (zoomUnit 300) the reset is normal CSS text size: zoom 300.
#guard historyField' [("op",.string "command"),("command",.number "3"),("textScalePercent",.number "450"),("zoomUnit",.number "300")] "textScalePercent" == some (.number "300")
-- The settings page's text size (foafnaut:zoom/...): Lean answers the zoom and what it shows.
private def zoomLink (argument : String) (percent unit : Nat) : List (String × JSON.Json) :=
  [("op",.string "textZoom"),("zoom",.string argument),("textScalePercent",.number (toString percent)),("zoomUnit",.number (toString unit))]
#guard historyField' (zoomLink "up" 600 300) "textScalePercent" == some (.number "675")
#guard historyField' (zoomLink "up" 600 300) "shown" == some (.number "225")
#guard historyField' (zoomLink "down" 200 100) "textScalePercent" == some (.number "175")
#guard historyField' (zoomLink "400" 600 300) "textScalePercent" == some (.number "1200")
#guard historyField' (zoomLink "" 450 300) "shown" == some (.number "150") && (historyField' (zoomLink "" 450 300) "refused").isNone
#guard historyField' (zoomLink "big" 450 300) "textScalePercent" == some (.number "450") && (historyField' (zoomLink "big" 450 300) "refused").isSome
#guard historyField' (zoomLink "" 600 300) "max" == some (.number "3000") && historyField' (zoomLink "" 600 300) "default" == some (.number "300")
#guard menu 4 == some "{\"action\":\"copy\",\"target\":\"page\",\"textScalePercent\":100}"
-- Edit commands act on the address bar when it has the focus; paste always does (issue 1268).
private def focusedMenu (number : Nat) : Option JSON.Json :=
  historyField' [("op",.string "command"),("command",.number (toString number)),("textScalePercent",.number "100"),("focused",.bool true)] "target"
#guard focusedMenu 5 == some (.string "address") && focusedMenu 15 == some (.string "address") && focusedMenu 1 == none
-- Paste and Select All act on a focused text control of the page, not the address bar (issue 1578).
private def controlMenu (number : Nat) (addressFocused : Bool) : Option JSON.Json :=
  historyField' [("op",.string "command"),("command",.number (toString number)),("textScalePercent",.number "100"),
    ("focused",.bool addressFocused),("pageTextEntry",.bool true)] "target"
#guard controlMenu 14 false == some (.string "control") && controlMenu 5 false == some (.string "control")
#guard controlMenu 4 false == some (.string "page") && controlMenu 14 true == some (.string "address")
#guard (menu 14).map (fun t => decide ((t.splitOn "address").length > 1)) == some true
#guard menu 6 == some "{\"action\":\"back\",\"textScalePercent\":100}"
private def pages : JSON.Json := json [("entries",.array [.string "a",.string "b"]),("index",.number "1")]
private def historyField (request : List (String × JSON.Json)) (key : String) : Option JSON.Json := do
  let output ← (WebDocument.run "" (json request) 1 1).toOption
  let (value,_) ← (JSON.parseJsonText output).toOption
  value.field? key
private def historyCommand (number : Nat) : List (String × JSON.Json) :=
  [("op",.string "command"),("command",.number (toString number)),("history",pages)]
#guard historyField (historyCommand 6) "url" == some (.string "a")
#guard historyField (historyCommand 7) "url" == some .null
#guard historyField (historyCommand 8) "url" == some (.string "b")
#guard historyField (historyCommand 6) "canForward" == some (.bool true)
#guard historyField [("op",.string "historyPush"),("history",pages),("url",.string "c")] "canBack" == some (.bool true)
#guard (WebDocument.run "" (json [("op",.string "historyPush"),("url",.string "c"),
  ("history",json [("entries",.array []),("index",.number "3")])]) 1 1).toOption.isNone
#guard historyField [("op",.string "keyCommand"),("platform",.string "other"),("modifier",.string "alt"),("key",.string "ArrowLeft")] "command" == some (.number "6")
-- Tab, scroll, stop and find commands (issue 1268): Lean answers the tab and the scroll.
private def counted (command : Nat) (more : List (String × JSON.Json)) : List (String × JSON.Json) :=
  [("op",.string "command"),("command",.number (toString command)),("textScalePercent",.number "100")] ++ more
#guard historyField (counted 29 [("tabs",.number "4"),("active",.number "1")]) "tab" == some (.number "3")
#guard historyField (counted 31 [("tabs",.number "4"),("active",.number "0")]) "tab" == some (.number "3")
#guard historyField (counted 33 [("scroll",.number "100"),("view",.number "500"),("scrollLimit",.number "2000"),("scale",.number "2")]) "scrollTo" == some (.number "500")
#guard historyField (counted 38 [("scroll",.number "100"),("view",.number "500"),("scrollLimit",.number "2000"),("scale",.number "2")]) "scrollTo" == some (.number "0")
#guard historyField (counted 39 []) "action" == some (.string "stop") && historyField (counted 20 []) "action" == some (.string "reopenTab")
-- Find in page is implemented (WebSelection.findMatches): no command is refused.
#guard (historyField (counted 32 []) "refused").isNone && historyField (counted 32 []) "action" == some (.string "find")
#guard historyField (counted 41 []) "action" == some (.string "about") && historyField (counted 45 []) "action" == some (.string "savePage")
#guard historyField [("op",.string "pageKey"),("key",.number "49"),("modifiers",.number "1")] "command" == some (.number "34")
#guard historyField [("op",.string "pageKey"),("key",.number "0"),("modifiers",.number "0")] "command" == some .null
#guard menu 1 250 == some "{\"action\":\"zoomIn\",\"textScalePercent\":275}"
#guard menu 1 2000 == some "{\"action\":\"zoomIn\",\"textScalePercent\":2200}"
#guard menu 99 == some "{\"action\":\"none\",\"textScalePercent\":100}"
private def up (fx : String) : Option String :=
  (WebDocument.run "" (json [("op",.string "pointerUp"),("selection",.array [.number "10",.number "10",.number fx,.number "10"])]) 1 1).toOption
#guard up "11" == some "{\"action\":\"click\"}"
#guard up "40" == some "{\"action\":\"select\"}"

-- The kept layout: a render that takes it answers as one that lays out again.
#guard WebDocument.layoutRequest (json [("shell",json [("scroll",.number "40")]),("url",.string "u"),
  ("selection",.string "all"),("textScalePercent",.number "150"),("live",.bool true)]) ==
  json [("url",.string "u"),("textScalePercent",.number "150")]
private def keptPage : String := "<style>p{margin:0}</style>" ++ String.join ((List.range 40).map fun i => s!"<p>Line {i} of the page</p>")
private def frame (scroll : Nat) (extra : List (String × JSON.Json) := []) (percent := "150") : JSON.Json :=
  json ([("shell",json [("tabs",.array [json [("title",.string "t")]]),("active",.number "0"),("address",.string "a"),
    ("cursor",.number "0"),("scroll",.number (toString scroll))]),("textScalePercent",.number percent),("binary",.bool true)] ++ extra)
private def frames : List (String × JSON.Json × Nat) :=
  [(keptPage,frame 0,300),(keptPage,frame 40,300),(keptPage,frame 80 [("selection",.string "all")],300),
   (keptPage,frame 80 [("op",.string "selectedText"),("selection",.array [.number "0",.number "0",.number "300",.number "90"])],300),
   (keptPage,frame 80,280),(keptPage,frame 80 [] "165",280),
   (keptPage ++ "<p>more</p>",frame 80,280),(keptPage,frame 0 [("checks",.bool false)],280),(keptPage,frame 0,280)]
/-- The answers of a sequence of requests on one engine, which keeps layouts between them. -/
private def keptRuns (items : List (String × JSON.Json × Nat × Nat)) : List (Except String String) :=
  (items.foldl (fun (e,out) (html,request,width,height) =>
    let (e,r) := WebDocument.runIn e html request width height
    (e,out.push r)) (({} : WebDocument.Engine),(#[] : Array (Except String String)))).2.toList
/-- Each answer on one engine is the answer with no kept layout. -/
private def keptAgree (items : List (String × JSON.Json × Nat × Nat)) : Bool :=
  (keptRuns items).zip items |>.all fun (kept,(html,request,width,height)) =>
    kept.toOption.isSome && kept.toOption == (WebDocument.runUncached html request width height).toOption
#guard keptAgree (frames.map fun (html,request,width) => (html,request,width,200))
#guard (WebDocument.run keptPage (frame 0 [("checks",.bool false)]) 280 200).toOption.any (·.contains "\"checks\":[]")

/-! Layers (issue 1268). The CPU sampler of the composite of the two layers must
give the colour of one frame at the same scroll, at every point tried, for scrolls
inside a band that was made at another scroll. -/
private def layerShell (scroll : Nat) : WebShell.Shell := {tabs := #[{title := "t"}],address := "a",scroll}
private def sameAsFrame (html : String) (width height frameScroll : Nat) (scrolls : List Nat) : Bool :=
  let top := WebShell.height (layerShell 0) width
  let view := max 1 (height-top)
  let b := WebDocument.band frameScroll view
  match WebDocument.layOut {} ⟨html,WebDocument.layoutRequest (json []),width,height,top,[],[],(none,none)⟩ with
  | .error _ => false
  | .ok laid =>
    match WebRenderSVG.toScene (WebDocument.pageLayer laid.scene [] b) with
    | .error _ => false
    | .ok page => scrolls.all fun scroll =>
      match WebRenderSVG.toScene (WebShell.compose (layerShell scroll) laid.scene width height),
          WebRenderSVG.toScene (WebDocument.chromeLayer (layerShell scroll) laid.scene width) with
      | .ok full,.ok chrome =>
        let points := (List.range ((height+12)/13)).flatMap fun row => [41,150,width-2].map (·,row*13)
        let offset := scroll-b.top
        let pagePoints := (points.filter (·.2 ≥ top)).map fun (x,y) => (x,y-top+offset)
        let chromePoints := points.filter (·.2 < top)
        let want := full.samplePixels (chromePoints ++ points.filter (·.2 ≥ top))
        let got := chrome.samplePixels chromePoints ++ page.samplePixels pagePoints
        b.fits view scroll && want.length == got.length &&
          (want.zip got).all fun (a,c) => a.r == c.r && a.g == c.g && a.b == c.b
      | _,_ => false
#guard sameAsFrame keptPage 300 200 100 [60,137]
#guard sameAsFrame keptPage 300 200 700 [733]
-- The band holds the view, and a layered render answers both layers in band rows.
#guard WebDocument.band 100 161 == ⟨0,1185⟩
#guard WebDocument.band 700 161 == ⟨188,1185⟩
#guard WebDocument.band 0 4096 == ⟨0,4096⟩
#guard (WebDocument.run keptPage (frame 80 [("layers",.bool true),("checks",.bool false)]) 300 200).toOption.any fun text =>
  match JSON.parseJson text with
  | .ok value => (value.field? "layers").bind (·.field? "bandTop") == some (.number "0") &&
      (value.field? "page").bind (·.field? "height") == some (.number "1185") &&
      (value.field? "chrome").bind (·.field? "height") == some (.number "39")
  | .error _ => false
#guard (WebDocument.run keptPage (frame 80 [("layers",.bool true)]) 300 200).toOption ==
  (WebDocument.runUncached keptPage (frame 80 [("layers",.bool true)]) 300 200).toOption

/-! Press acknowledgement and element state (issue 1268). -/
private def pressAnswer (fields : List (String × JSON.Json)) : Option JSON.Json :=
  (WebDocument.run "" (json (("op",.string "press")::fields)) 1 1).toOption.bind fun text => (JSON.parseJson text).toOption
private def pressShell := json [("tabs",.array [json [("title",.string "t")]]),("canBack",.bool true)]
-- A chrome button: its control and its box. A press on the address bar darkens nothing.
#guard (pressAnswer [("shell",pressShell),("width",.number "1000"),("x",.number "70"),("y",.number "40")]).map (·.toString) ==
  some "{\"control\":\"reload\",\"rects\":[[64,30,28,28]]}"
#guard ((pressAnswer [("shell",pressShell),("width",.number "1000"),("x",.number "400"),("y",.number "40")]).bind (·.field? "rects")) == some (.array [])
-- A link: every region of the same anchor, in source rows (page-layer row + top 65).
private def pressLinks := JSON.Json.array [.array [.number "7",.string "u",.number "10",.number "105",.number "30",.number "14"],
  .array [.number "7",.string "u",.number "0",.number "121",.number "12",.number "14"],
  .array [.number "8",.string "v",.number "50",.number "105",.number "30",.number "14"]]
#guard (pressAnswer [("shell",pressShell),("width",.number "1000"),("x",.number "20"),("y",.number "70"),("row",.number "105"),("links",pressLinks)]).map (·.toString) ==
  some "{\"control\":null,\"sourceNode\":7,\"href\":\"u\",\"rects\":[[10,170,30,14],[0,186,12,14]]}"
#guard ((pressAnswer [("shell",pressShell),("width",.number "1000"),("x",.number "200"),("y",.number "70"),("row",.number "105"),("links",pressLinks)]).bind (·.field? "sourceNode")) == some .null
-- The composite darkens the source pixel of a rectangle, at any offset in the band.
#guard WebDocument.inRects [(10,170,30,14)] 20 (WebDocument.sourceRow 65 100 75)
#guard !WebDocument.inRects [(10,170,30,14)] 20 (WebDocument.sourceRow 65 120 75)
#guard WebDocument.compositePress (· + 100) (fun _ _ => 1) (fun _ _ => 2) 65 100 [(10,170,30,14)] 20 75 == 102
#guard WebDocument.compositePress (· + 100) (fun _ _ => 1) (fun _ _ => 2) 65 100 [(64,30,28,28)] 70 40 == 101
#guard WebDocument.compositePress (· + 100) (fun _ _ => 1) (fun _ _ => 2) 65 100 [(64,30,28,28)] 10 40 == 1
#guard (WebDocument.compositeShader.splitOn s!"array<vec4u,{WebDocument.maxPressRects+2}>").length == 2
-- `visited` is a layout field; `active` and `hover` are painted on the layout with no
-- pointer state (`WebRepaint`), or laid out with the pointer in the key when a style of
-- theirs changes geometry. Either way the frame is the one a layout with the state gives
-- (`runUncached`), and an active link is drawn otherwise than an idle one.
private def linkPage := "<p><a href='https://x.test/a'>Go there</a> <a href='b'>B</a></p>"
private def anchorId : Nat :=
  let dom := DOM.parseHtmlDocument linkPage
  ((dom.treeOrder 0).find? fun id => DOM.Dom.isHtmlElement (dom.get id) "a").getD 0
private def stateFrames : List JSON.Json :=
  [frame 0, frame 0 [("active",.number (toString anchorId))], frame 0 [("hover",.number (toString anchorId))],
   frame 0 [("visited",.array [.string "https://x.test/a"])], frame 0 [("active",.number "99999")]]
#guard keptAgree (stateFrames.map fun request => (linkPage,request,300,200))
#guard (WebDocument.run linkPage (frame 0 [("active",.number (toString anchorId))]) 300 200).toOption !=
  (WebDocument.run linkPage (frame 0) 300 200).toOption
#guard (WebDocument.run linkPage (frame 0 [("visited",.array [.string "https://x.test/a"])]) 300 200).toOption !=
  (WebDocument.run linkPage (frame 0) 300 200).toOption
-- Author pointer styles: colours, backgrounds, a border colour, a button's :active border
-- style (colours only), an underline colour, inherited colours; and styles that change
-- geometry (a font size, an underline that comes, a background that comes, a padding).
-- Each frame through the kept layout is the frame of a layout with the pointer state.
private def pointerPages : List String :=
  ["<style>a{color:#0000ee;background-color:#eeeeee}a:hover{color:#ff0000;background-color:#ffff00}</style>",
   "<style>p{color:#333333}p:hover{color:#00aa00}a:hover{text-decoration-color:red}</style>",
   "<style>a{border:2px solid #000000}a:hover{border-color:#ff0000}</style>",
   "<style>a{text-decoration:underline;color:#0000ee}a:hover{color:#ee0000}</style>",
   "<style>body{background-color:#ffffff}body:hover{background-color:#fafafa}</style>",
   "<style>a:hover{font-size:30px}</style>",
   "<style>a{text-decoration:none}a:hover{text-decoration:underline}</style>",
   "<style>a:hover{background-color:#ffff00}</style>",
   "<style>a:hover{padding:4px;border:1px solid red}</style>",
   "<style>a{color:#ff0000;background-color:#0000ff}a:hover{color:#0000ff;background-color:#ff0000}</style>"].map (· ++ linkPage)
#guard keptAgree (pointerPages.flatMap fun html =>
  [frame 0 [("hover",.number (toString anchorId))],frame 0 [("active",.number (toString anchorId))],
   frame 0 [("hover",.number (toString anchorId)),("active",.number (toString anchorId))],frame 0].map fun request =>
    (html,request,300,200))
-- A button: its :active style sinks the border (inset) and darkens the background.
private def buttonPage := "<p><button id=b>Press</button></p>"
private def buttonId : Nat :=
  let dom := DOM.parseHtmlDocument buttonPage
  ((dom.treeOrder 0).find? fun id => DOM.Dom.isHtmlElement (dom.get id) "button").getD 0
#guard keptAgree ([frame 0 [("hover",.number (toString buttonId))],frame 0 [("active",.number (toString buttonId))],frame 0].map
  fun request => (buttonPage,request,300,200))
-- The pointer is not in the layout request: the shell and the hover and active nodes are
-- not layout fields (`pointer_not_layout_field`).
#guard WebDocument.layoutRequest (json [("hover",.number "3"),("active",.number "4"),("url",.string "u")]) ==
  json [("url",.string "u")]
-- `WebRepaint.recolor` answers a scene for colours only, and none for geometry.
private def restyled (html : String) : Option Bool :=
  let dom := DOM.parseHtmlDocument html
  match WebDocument.layOut {} ⟨html,WebDocument.layoutRequest (json []),300,200,0,[],[],(none,none)⟩ with
  | .ok laid => some (WebDocument.restyle laid (some (((dom.treeOrder 0).find? fun id => DOM.Dom.isHtmlElement (dom.get id) "a").getD 0),none)).isSome
  | .error _ => none
#guard restyled (pointerPages[0]!) == some true
#guard restyled (pointerPages[5]!) == some false
#guard restyled (pointerPages[6]!) == some false
-- An id outside the document is no element: the frame is the idle one.
#guard (WebDocument.run linkPage (frame 0 [("active",.number "99999")]) 300 200).toOption ==
  (WebDocument.run linkPage (frame 0) 300 200).toOption
-- The layers answer says whether an author rule names `:hover`.
private def hoverRulesOf (html : String) : Option JSON.Json :=
  (WebDocument.run html (frame 0 [("layers",.bool true),("checks",.bool false)]) 300 200).toOption.bind fun text =>
    (JSON.parseJson text).toOption.bind (·.field? "layers") |>.bind (·.field? "hoverRules")
#guard hoverRulesOf linkPage == some (.bool false)
#guard hoverRulesOf ("<style>a:hover{color:red}</style>" ++ linkPage) == some (.bool true)

/-- Optional runtime evidence uses actual HarfBuzz/FreeType records generated
from the requests above. It does not replace the pure cascade/request guards. -/
def main (args : List String) : IO UInt32 := do
  let [fontDataPath] := args | throw (IO.userError "usage: WebDocumentTests.lean ACTUAL_FONT_DATA.json")
  let data ← IO.FS.readFile fontDataPath
  let .ok output := WebDocument.run dynamicHTML (dynamicOptions "render" data) 420 100
    | throw (IO.userError "actual font document render failed")
  let .ok value := JSON.parseJson output | throw (IO.userError "invalid rendered document JSON")
  let some metadata := value.field? "webRender" | throw (IO.userError "render metadata missing")
  let some (.array runs) := metadata.field? "glyphRuns" | throw (IO.userError "glyph runs missing")
  let texts := runs.filterMap fun run => match run.field? "text" with | some (.string text) => some text | _ => none
  if !["November2026","café","edited","office"].all texts.contains || texts.contains "stale" then
    throw (IO.userError "DOM command text did not reach actual font render")
  IO.println "PASS document command → supplied CSS → dynamic font requests → actual font scene"
  return 0

#print axioms WebDocument.run
#print axioms WebDocument.compile

-- SVG `image` in a document: `inspect` names what the host fetches, by key and URL, and
-- `render` takes the bytes. No bytes and a reference outside HTTP stay refusals.
private def imagePage := "<svg xmlns='http://www.w3.org/2000/svg' width='20' height='20'><image href='a.png' width='20' height='20'/></svg>"
private def imageBytes := "iVBORw0KGgoAAAANSUhEUgAAAAIAAAACCAYAAABytg0kAAAAFElEQVR4nGP4z8DwHwwZGP6DCAYAP9IF+9wCo9QAAAAASUVORK5CYII="
private def contains (text part : String) : Bool := (text.splitOn part).length > 1
#guard contains (WebDocument.compileText imagePage "{\"op\":\"inspect\",\"url\":\"https://e.test/p/\"}" 40 40)
  "\"images\":[{\"key\":\"https://e.test/p/a.png\",\"url\":\"https://e.test/p/a.png\"}]"
#guard contains (WebDocument.compileText imagePage "{\"op\":\"render\",\"url\":\"https://e.test/p/\"}" 40 40)
  "image resource not supplied: https://e.test/p/a.png"
#guard !contains (WebDocument.compileText imagePage ("{\"op\":\"render\",\"url\":\"https://e.test/p/\",\"images\":[{\"key\":\"https://e.test/p/a.png\",\"base64\":\"" ++ imageBytes ++ "\"}]}") 40 40) "\"error\""
#guard contains (WebDocument.compileText imagePage "{\"op\":\"render\",\"url\":\"https://e.test/p/\",\"images\":[{\"key\":\"https://e.test/p/a.png\",\"base64\":\"aGk=\"}]}" 40 40)
  "image is not PNG, JPEG or GIF"
#guard contains (WebDocument.compileText imagePage "{\"op\":\"render\",\"url\":\"https://e.test/p/\",\"images\":3}" 40 40) "document images must be an array"

-- HTML `img` (Layout `Picture`): `inspect` lists its key; with the bytes it is drawn as an
-- image, and with none (missing, broken, or an older host) as its alt text.
private def imgPage := "<body style='margin:0'><img src='a.png' alt='Gone' style='display:block'></body>"
#guard contains (WebDocument.compileText imgPage "{\"op\":\"inspect\",\"url\":\"https://e.test/p/\"}" 40 40)
  "\"images\":[{\"key\":\"https://e.test/p/a.png\",\"url\":\"https://e.test/p/a.png\"}]"
private def imgDrawn := WebDocument.compileText imgPage ("{\"op\":\"render\",\"url\":\"https://e.test/p/\",\"images\":[{\"key\":\"https://e.test/p/a.png\",\"base64\":\"" ++ imageBytes ++ "\"}]}") 40 40
#guard !contains imgDrawn "\"error\"" && !contains imgDrawn "[Gone]"
#guard contains (WebDocument.compileText imgPage "{\"op\":\"render\",\"url\":\"https://e.test/p/\"}" 40 40) "\"text\":\"[Gone]\""
#guard contains (WebDocument.compileText imgPage ("{\"op\":\"render\",\"url\":\"https://e.test/p/\",\"images\":[{\"key\":\"https://e.test/p/a.png\",\"base64\":\"aGk=\"}]}") 40 40) "\"text\":\"[Gone]\""

-- `content: url(...)` on `::before` (issue 874): the sheet's URL is made absolute against the
-- document, `inspect` lists the image to fetch (with the background images), and with its bytes
-- the page is drawn with the image in the paragraph; with none, or with bytes that are not an
-- image, the page is drawn as with no image (CSS 2.1 §12.2) and is not refused.
private def contentPage := "<style>p::before{content:url(a.png)}</style><body style='margin:0'><p id=t style='margin:0'>A</p></body>"
#guard contains (WebDocument.compileText contentPage "{\"op\":\"inspect\",\"url\":\"https://e.test/p/\"}" 40 40)
  "\"backgroundImages\":[{\"key\":\"https://e.test/p/a.png\",\"url\":\"https://e.test/p/a.png\"}]"
private def contentWith (bytes : String) := WebDocument.compileText contentPage ("{\"op\":\"render\",\"url\":\"https://e.test/p/\",\"images\":[{\"key\":\"https://e.test/p/a.png\",\"base64\":\"" ++ bytes ++ "\"}]}") 40 40
private def contentNone := WebDocument.compileText contentPage "{\"op\":\"render\",\"url\":\"https://e.test/p/\"}" 40 40
#guard !contains (contentWith imageBytes) "\"error\"" && !contains contentNone "\"error\""
#guard contentWith imageBytes != contentNone
-- bytes that do not decode: as no image
#guard contentWith "aGk=" == contentNone

-- `border-image` (CSS Backgrounds 3 §6, issue 874 part 2): its URL is made absolute against the
-- document and listed to fetch; with the image's bytes the border is drawn from the image (the
-- page differs from the page with no image), with none or with bytes that are not an image, the
-- border style is drawn and the page is not refused (§6.1).
private def borderImagePage := "<style>div{border:6px solid red;border-image:url(a.png) 1 repeat}</style><body style='margin:0'><div style='width:20px;height:10px'></div></body>"
#guard contains (WebDocument.compileText borderImagePage "{\"op\":\"inspect\",\"url\":\"https://e.test/p/\"}" 60 60)
  "\"backgroundImages\":[{\"key\":\"https://e.test/p/a.png\",\"url\":\"https://e.test/p/a.png\"}]"
private def borderWith (bytes : String) := WebDocument.compileText borderImagePage ("{\"op\":\"render\",\"url\":\"https://e.test/p/\",\"images\":[{\"key\":\"https://e.test/p/a.png\",\"base64\":\"" ++ bytes ++ "\"}]}") 60 60
private def borderNone := WebDocument.compileText borderImagePage "{\"op\":\"render\",\"url\":\"https://e.test/p/\"}" 60 60
#guard !contains (borderWith imageBytes) "\"error\"" && !contains borderNone "\"error\""
#guard borderWith imageBytes != borderNone
#guard borderWith "aGk=" == borderNone

-- An SVG file as the image of an `img` (2026-11-14; before, its alt text): the document is drawn
-- on the CPU into a bitmap of twice its size, with alpha, and laid out by the size of its root.
private def svgFile := "<svg xmlns='http://www.w3.org/2000/svg' width='20' height='10' viewBox='0 0 20 10'><rect width='10' height='10' fill='#ff0000'/></svg>"
private def svgFileBase64 := "PHN2ZyB4bWxucz0naHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmcnIHdpZHRoPScyMCcgaGVpZ2h0PScxMCcgdmlld0JveD0nMCAwIDIwIDEwJz48cmVjdCB3aWR0aD0nMTAnIGhlaWdodD0nMTAnIGZpbGw9JyNmZjAwMDAnLz48L3N2Zz4="
private def svgImgPage := "<body style='margin:0'><img src='a.svg' alt='Logo' style='display:block'></body>"
private def svgImgDrawn := WebDocument.compileText svgImgPage ("{\"op\":\"render\",\"url\":\"https://e.test/p/\",\"images\":[{\"key\":\"https://e.test/p/a.svg\",\"base64\":\"" ++ svgFileBase64 ++ "\"}]}") 40 40
#guard !contains svgImgDrawn "\"error\"" && !contains svgImgDrawn "[Logo]"
#guard contains (WebDocument.compileText svgImgPage "{\"op\":\"render\",\"url\":\"https://e.test/p/\"}" 40 40) "\"text\":\"[Logo]\""
private def svgPicture := (WebRender.vectorPicture svgFile.toUTF8).bind (·.toOption)
#guard svgPicture.map (fun (b,w,h,_) => (b.width,b.height,b.rgba.size,w,h)) == some (40,20,40*20*4,20,10)
-- the left half is the red rectangle, opaque; the right half is not painted: alpha 0
#guard svgPicture.map (fun (b,_,_) => (b.rgba.extract ((10*40+10)*4) ((10*40+10)*4+4)).toList) == some [255,0,0,255]
#guard svgPicture.map (fun (b,_,_) => (b.rgba.extract ((10*40+30)*4) ((10*40+30)*4+4)).toList) == some [0,0,0,0]
#guard (WebRender.vectorPicture "not an image".toUTF8).isNone
-- for a canvas (`canvasEnv`, issue 1557): the same file at its natural size, 20 by 10 pixels,
-- red at (5, 5) and transparent at (15, 5)
private def svgNatural := WebRender.vectorPictureNatural svgFile.toUTF8
#guard svgNatural.map (fun b => (b.width, b.height, b.rgba.size)) == some (20, 10, 20*10*4)
#guard svgNatural.map (fun b => (b.rgba.extract ((5*20+5)*4) ((5*20+5)*4+4)).toList) == some [255,0,0,255]
#guard svgNatural.map (fun b => (b.rgba.extract ((5*20+15)*4) ((5*20+15)*4+4)).toList) == some [0,0,0,0]
#guard (WebRender.vectorPictureNatural "not an image".toUTF8).isNone
#guard (WebRender.vectorPictureNatural "<svg xmlns='http://www.w3.org/2000/svg' width='0' height='10'><rect width='10' height='10'/></svg>".toUTF8).isNone
-- The image an `img` shows (2026-11-14; before, its `src` alone): chosen from `srcset` and the
-- `source` elements of a `picture`, passing over formats the engine does not decode.
private def keysOf (html : String) : List String :=
  (WebRender.htmlImageKeys (DOM.parseHtmlDocument html) (some "https://e.test/p/")).map (·.2)
#guard keysOf "<img src='a.png'>" == ["https://e.test/p/a.png"]
#guard keysOf "<img srcset='b.png'>" == ["https://e.test/p/b.png"]
#guard keysOf "<img src='a.png' srcset='b.png 2x'>" == ["https://e.test/p/a.png"]
#guard keysOf "<img src='a.jpg' srcset='b.webp 1x, c.webp 2x'>" == ["https://e.test/p/b.webp"]
#guard keysOf "<img src='a.jpg' srcset='small.jpg 100w, big.jpg 2000w' sizes='50px'>" == ["https://e.test/p/small.jpg"]
#guard keysOf "<picture><source srcset='w.webp' type='image/webp'><img src='a.jpg'></picture>" == ["https://e.test/p/w.webp"]
#guard keysOf "<picture><source srcset='p.png'><img src='a.jpg'></picture>" == ["https://e.test/p/p.png"]
#guard keysOf "<img alt='none'>" == []
#guard !WebRender.undecodablePath "https://e.test/a.JPG.WEBP?x=1#f" && WebRender.undecodablePath "x.avif" && !WebRender.undecodablePath "x.webp.png"
#guard WebRender.plainImage (DOM.parseHtmlDocument "<img id=i src='a.png'>") ((DOM.parseHtmlDocument "<img id=i src='a.png'>").getElementById 0 "i" |>.getD 0)

-- Discovery and the layout store use the same initial CSS viewport and density.
private def responsiveDom := DOM.parseHtmlDocument
  "<img src='fallback.jpg' srcset='small.jpg 360w, medium.jpg 580w, large.jpg 920w, retina.jpg 1520w' sizes='(min-width: 48em) 50vw, 100vw'>"
private def responsiveViewport := json [("imageViewport", .array [.number "2560", .number "1600", .number "2"])]
private def responsiveURL := "https://e.test/"
private def inspectedImageKeys (request : JSON.Json) : List String :=
  match (WebDocument.inspect responsiveDom responsiveURL request).toOption.bind
    (·.field? "images") with
  | some (.array images) => images.filterMap fun image =>
    match image.field? "key" with
    | some (.string key) => some key
    | _ => none
  | _ => []
#guard inspectedImageKeys (json []) == ["https://e.test/large.jpg"]
#guard inspectedImageKeys responsiveViewport == ["https://e.test/retina.jpg"]
#guard (WebRender.storeKeys responsiveDom (some responsiveURL)
  (WebDocument.imageSourceEnv responsiveViewport)).toOption == some (inspectedImageKeys responsiveViewport)

-- `@import` (2026-11-14; before, no import was followed): `inspect` names the sheets to fetch,
-- the host gives them in `imported`, and each is read before the sheet that imports it, under
-- the import's conditions. A nested import is asked for once its parent is given.
private def importPage := "<style>@import url(a.css); p{color:red}</style><p id=target>A</p>"
private def importDOM := DOM.parseHtmlDocument importPage
private def importRequest (fields : List (String × JSON.Json)) : JSON.Json :=
  json ([("url",.string "https://e.test/p/"),("liberal",.bool true)] ++ fields)
private def importsOf (fields : List (String × JSON.Json)) : Option JSON.Json :=
  (WebDocument.inspect importDOM "https://e.test/p/" (importRequest fields)).toOption.bind (·.field? "imports")
private def importSize (fields : List (String × JSON.Json)) : Option Float := do
  let rules ← (WebDocument.rules importDOM (importRequest fields)).toOption
  let styles ← (Rendering.CSS.computeAll importDOM rules).toOption
  let id ← importDOM.getElementById 0 "target"
  return (← styles[id]?).fontSize
private def importedSheet (url source : String) : JSON.Json := json [("url",.string url),("source",.string source)]
private def sheetA := importedSheet "https://e.test/p/a.css" "@import 'sub/b.css' screen; p{font-size:30px}"
#guard importsOf [] == some (.array [json [("url",.string "https://e.test/p/a.css")]])
#guard importsOf [("imported",.array [sheetA])] == some (.array [json [("url",.string "https://e.test/p/sub/b.css")]])
#guard importsOf [("imported",.array [sheetA,importedSheet "https://e.test/p/sub/b.css" "p{font-size:40px}"])] == none
#guard ((WebDocument.inspect (DOM.parseHtmlDocument "<style>p{color:red}</style><p>A</p>") "https://e.test/p/" (importRequest [])).toOption.bind (·.field? "imports")) == none
#guard importSize [] == some 16
#guard importSize [("imported",.array [sheetA])] == some 30
-- the nested sheet comes before the sheet that imports it: a.css's 30px is the later rule
#guard importSize [("imported",.array [sheetA,importedSheet "https://e.test/p/sub/b.css" "p{font-size:40px}"])] == some 30
-- A redirected import keeps its requested URL as the lookup key. Nested imports, image
-- and font URLs use their own final response URLs. The parent still wins the cascade.
private def redirectSheetA := json [("url",.string "https://e.test/p/a.css"),
  ("responseUrl",.string "https://e.test/bundle/a.css"),
  ("source",.string "@import 'nested/b.css'; p{font-size:31px;background-image:url(parent.png)}")]
private def redirectSheetB := json [("url",.string "https://e.test/bundle/nested/b.css"),
  ("responseUrl",.string "https://e.test/assets/b.css"),
  ("source",.string ("@import '/p/a.css'; @import '/bundle/a.css'; " ++
    "@font-face{font-family:Fixture;src:url(face.woff2)} p{font-size:41px;background-image:url(child.png)}"))]
private def redirectImports : List (String × JSON.Json) := [("imported",.array [redirectSheetA,redirectSheetB])]
#guard importsOf [("imported",.array [redirectSheetA])] ==
  some (.array [json [("url",.string "https://e.test/bundle/nested/b.css")]])
#guard importsOf redirectImports == none
#guard importSize redirectImports == some 31
#guard WebDocument.backgroundImageRequests importDOM "https://e.test/p/" (importRequest redirectImports) ==
  ["https://e.test/bundle/parent.png", "https://e.test/assets/child.png"]
#guard (WebDocument.fontFaces importDOM (importRequest redirectImports)).toOption.map
  (·.map (·.sources)) == some #[["https://e.test/assets/face.woff2"]]
#guard (WebDocument.importedSheets (json [("imported",.array [json [("url",.string "a.css"),
  ("source",.string ""),("responseUrl",.number "5")]])])).toOption.isNone
-- A top-level linked sheet carries its own final URL and recovers the requested alias
-- from the link. A back-edge to either alias does not open another request.
private def linkedRedirectDOM := DOM.parseHtmlDocument "<link id=sheet rel=stylesheet href='a.css'><p>A</p>"
private def linkedRedirectOptions (dom : DOM.Dom) : JSON.Json :=
  let id := (dom.getElementById 0 "sheet").getD 0
  importRequest [("resources",.array [json [("nodeId",.number (toString id)),
    ("url",.string "https://e.test/bundle/a.css"),
    ("source",.string "@import '/p/a.css'; @import '/bundle/a.css'; @import 'nested/b.css';")]])]
#guard WebDocument.importsLacking linkedRedirectDOM "https://e.test/p/" (linkedRedirectOptions linkedRedirectDOM) ==
  ["https://e.test/bundle/nested/b.css"]
-- an imported sheet that takes the document's sheets past 8 MiB (here 5 MiB of the page's own
-- sheet and an import of 3.5 MiB; imports alone stop at 4 MiB, `importedSheets`) is left out
-- and reported (issue 865)
private def bigImportSkips (importBytes : Nat) : Option Nat := do
  let dom := DOM.parseHtmlDocument ("<style>@import url(a.css);" ++ "".pushn ' ' 5242880 ++ "</style><p>A</p>")
  let sheet := importedSheet "https://e.test/p/a.css" ("".pushn ' ' importBytes ++ "p{font-size:30px}")
  let (_,ds) ← (WebDocument.sheetsIn .liberal dom (importRequest [("imported",.array [sheet])]) (WebDocument.mediaEnv "screen" 800 600 100)).toOption
  return (ds.filter (·.skip == .stylesheetBytes)).length
#guard bigImportSkips 3670016 == some 1
#guard bigImportSkips 1024 == some 0
-- an import under a media query that does not hold is not applied; one that holds is
#guard importSize [("imported",.array [importedSheet "https://e.test/p/a.css" "@import 'b.css' print;",
  importedSheet "https://e.test/p/b.css" "p{font-size:40px}"])] == some 16
#guard importSize [("imported",.array [importedSheet "https://e.test/p/a.css" "@import 'b.css' screen;",
  importedSheet "https://e.test/p/b.css" "p{font-size:40px}"])] == some 40
#guard WebDocument.wrapImport {url := "b.css", media := "print"} "p{}" == "@media print {\np{}\n}"
#guard WebDocument.wrapImport {url := "b.css", layer := some "base", supports := some "display: grid"} "p{}" ==
  "@supports (display: grid) {\n@layer base {\np{}\n}\n}"
#guard WebDocument.wrapImport {url := "b.css"} "p{}" == "p{}"
-- the faces a host fetches: with every face named by a rule the text is not asked (no cascade)
#guard (WebDocument.facesFetched #[true,true] fun _ => throw "asked").toOption == some #[true,true]
#guard (WebDocument.facesFetched #[] fun _ => throw "asked").toOption == some #[]
#guard (WebDocument.facesFetched #[true,false] fun _ => pure #[false,true]).toOption == some #[true,true]
#guard (WebDocument.facesFetched #[false,false] fun _ => pure #[false,true]).toOption == some #[false,true]
#guard (WebDocument.facesFetched #[false] fun _ => throw "refused").toOption == none
#guard (WebDocument.importedSheets (json [("imported",.string "bad")])).toOption.isNone

-- The store made ahead of a page's first layout (2026-11-14: a page's scripts start before its
-- first frame, and each layout their reads asked for decoded every image again) is the one
-- the layout's own lookup finds: no second store is made. With SVG content and text beside it.
private def aheadDom := DOM.parseHtmlDocument "<body><img src='a.svg'><svg xmlns='http://www.w3.org/2000/svg' width='4' height='4'><text>t</text><image href='b.png'/></svg></body>"
private def aheadImages : List (String × ByteArray) := [("https://e.test/a.svg",svgFile.toUTF8)]
private def aheadMade := WebRender.storeAhead #[] aheadDom (some "https://e.test/") aheadImages
#guard aheadMade.isSome
#guard (WebRender.storeKeys aheadDom (some "https://e.test/")).toOption == some ["https://e.test/b.png","https://e.test/a.svg"]
#guard match aheadMade with
  | some made => match WebRender.makeReplacedIn (WebRender.keepStore #[] made) {} aheadDom (some "https://e.test/") aheadImages with
    | .ok (_,_,again,_) => again.isNone
    | .error _ => false
  | none => false
#guard (WebRender.storeAhead #[] (DOM.parseHtmlDocument "<p>no image</p>") none []).isNone
-- from a script session's start request: made once, then kept
private def aheadStart : JSON.Json := json [("action",.string "start"),("layout",json [("url",.string "https://e.test/p/"),
  ("images",.array [json [("key",.string "https://e.test/p/a.svg"),("base64",.string svgFileBase64)]])])]
#guard (WebDocument.storeAheadOf {} {} svgImgPage aheadStart).isSome
#guard (WebDocument.storeAheadOf {} (WebDocument.keepStoreAhead {} {} svgImgPage aheadStart) svgImgPage aheadStart).isNone
#guard (WebDocument.storeAheadOf {} {} "<p>no image</p>" aheadStart).isNone
#guard (WebRender.vectorPicture "<svg xmlns='http://www.w3.org/2000/svg'><rect".toUTF8).any (·.toOption.isNone)
-- unpainted: white on white, black on black; red at half cover: (255,128,128) on white, (128,0,0) on black
#guard (WebRender.alphaFrom (ByteArray.mk #[255,255,255,255, 255,128,128,255]) (ByteArray.mk #[0,0,0,255, 128,0,0,255])).toList == [0,0,0,0, 255,0,0,127]
-- the size of an SVG image: width and height; one and the viewBox ratio; the viewBox; 300 by 150
private def sizeOfRoot (attrs : List (String × String)) : Nat × Nat :=
  NativeSVGForgiving.imageSize (attrs.map fun (k,v) => NativeSVGText.mkAttr k v)
#guard sizeOfRoot [("width","18"),("height","18")] == (18,18)
#guard sizeOfRoot [("width","100px"),("viewBox","0 0 50 25")] == (100,50)
#guard sizeOfRoot [("height","10"),("viewBox","0 0 50 25")] == (20,10)
#guard sizeOfRoot [("viewBox","0 0 486 169")] == (486,169)
#guard sizeOfRoot [("width","100%"),("height","100%"),("viewBox","0 0 24 24")] == (24,24)
#guard sizeOfRoot [] == (300,150)
#guard NativeSVGForgiving.imageRaster 18 18 == (36,36)
#guard NativeSVGForgiving.imageRaster 128 128 == (256,256)
#guard NativeSVGForgiving.imageRaster 200 200 == (200,200)
#guard NativeSVGForgiving.imageRaster 486 169 == (432,151)
-- A divisor of 45/8 fits; the preceding divisor, 44/8, exceeds the pixel cap.
#guard NativeSVGForgiving.imageRaster 2000 1000 == (356,178)
#guard 356*178 ≤ NativeSVGForgiving.maxImagePixels && 364*182 > NativeSVGForgiving.maxImagePixels

-- The tab icon (HTML §4.6.7.8): a scalable icon first, then the smallest at least 32
-- device pixels, the last of equal ones; ICO is skipped (issue 1282); with no icon link,
-- an apple-touch-icon; with none, no icon and no `/favicon.ico`.
private def iconOf (head : String) : Option String :=
  let dom := DOM.parseHtmlDocument s!"<html><head>{head}</head><body></body></html>"
  WebDocument.iconURL dom "https://e.test/p/"
#guard iconOf "<link rel='shortcut icon' href='a.png'><link rel=icon href='b.svg'><link rel=icon href='c.png'>" == some "https://e.test/p/b.svg"
#guard iconOf "<link rel=icon sizes='16x16' href='s.png'><link rel=icon sizes='64x64' href='l.png'><link rel=icon sizes='32x32' href='m.png'>" == some "https://e.test/p/m.png"
#guard iconOf "<link rel=icon href='a.png'><link rel=ICON href='b.png'>" == some "https://e.test/p/b.png"
#guard iconOf "<link rel=icon href='a.ico'><link rel=icon type='image/x-icon' href='b'>" == none
#guard iconOf "<link rel=apple-touch-icon href='t.png'>" == some "https://e.test/p/t.png"
#guard iconOf "<link rel=apple-touch-icon href='t.png'><link rel=icon href='i.png'>" == some "https://e.test/p/i.png"
#guard iconOf "<link rel=stylesheet href='a.css'>" == none
#guard contains (WebDocument.compileText "<link rel=icon href='i.svg'>" "{\"op\":\"inspect\",\"url\":\"https://e.test/p/\"}" 40 40) "\"icon\":\"https://e.test/p/i.svg\""
private def prepared (base64 : String) : String :=
  WebDocument.compileText "" ("{\"op\":\"iconPrepare\",\"scale\":1,\"base64\":\"" ++ base64 ++ "\"}") 1 1
#guard contains (prepared imageBytes) "\"kind\":\"bitmap\",\"width\":2,\"height\":2"
-- <svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 4 4'><rect width='4' height='4'/></svg>
#guard contains (prepared "PHN2ZyB4bWxucz0naHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmcnIHZpZXdCb3g9JzAgMCA0IDQnPjxyZWN0IHdpZHRoPSc0JyBoZWlnaHQ9JzQnLz48L3N2Zz4=") "\"kind\":\"svg\""
#guard contains (prepared "aGk=") "not PNG, JPEG or GIF"
-- A large bitmap is fitted to 16 device pixels a side, keeping its ratio.
#guard (WebDocument.fitBitmap {width := 64,height := 32,rgba := NativeImage.zeroBytes (64*32*4)} 16).width == 16
#guard (WebDocument.fitBitmap {width := 64,height := 32,rgba := NativeImage.zeroBytes (64*32*4)} 16).height == 8
#guard (WebDocument.fitBitmap {width := 64,height := 32,rgba := NativeImage.zeroBytes (64*32*4)} 16).rgba.size == 16*8*4

/-! The FOAF graph page with no SVG text (issue 1268). `WebGraph.directScene` builds the
scene from the model; these differential guards (not a proof) check that it is the scene
of the SVG text of `NativeSceneSVG.serialize`: the same artifact (every primitive, in the
same order, its storage floats, its tiles and the tree), and the same document render
through `graphModel` as through the page text. -/
private def foafTurtle := "@prefix foaf: <http://xmlns.com/foaf/0.1/> .\n@prefix ex: <https://example.org/friends/> .\nex:alice a foaf:Person ; foaf:name \"Alice\" ; foaf:knows ex:bob, ex:carol .\nex:bob a foaf:Person ; foaf:name \"Bob\" ; foaf:knows ex:carol .\nex:carol a foaf:Person ; foaf:name \"Carol\" .\n"
private def foafModels : List NativeFoafNaut.Model :=
  match FoafGraph.fromTurtle foafTurtle none NativeFoafNaut.graphLimits with
  | .ok graph =>
    let m := NativeFoafNaut.initial graph 400 300
    [m, (NativeFoafNaut.update m 2 120 90).1, (NativeFoafNaut.update m 7 500 0).1]
  | .error _ => []
private def sameSceneAsText (m : NativeFoafNaut.Model) : Bool :=
  match NativeSceneSVG.serialize m.scene with
  | .error _ => false
  | .ok svg =>
    match NativeSVG.parse svg 400 300, WebGraph.directScene m.scene 400 300 with
    | .ok parsed, .ok direct =>
      parsed.artifact false false false == direct.artifact false false false &&
        parsed.compiled.length == direct.compiled.length
    | _, _ => false
#guard foafModels.length == 3
#guard foafModels.all sameSceneAsText
private def graphRequest (m : Option NativeFoafNaut.Model) : JSON.Json :=
  .object ([("op",.string "render"),("url",.string "foafnaut://graph"),("checks",.bool false)] ++
    (match m with | some m => [("graphModel",.string m.encode)] | none => []))
#guard foafModels.all fun m =>
  match WebGraph.page m.encode with
  | .ok html => WebDocument.runUncached html (graphRequest none) 400 300 ==
      WebDocument.runUncached "" (graphRequest (some m)) 400 300 &&
      (WebDocument.runUncached "" (graphRequest (some m)) 400 300).isOk
  | .error _ => false

/-! The inspector tree is in a render answer only when the request asks for it
(`tree:true`, issue 1268). Without it the answer has `"tree":null` and is otherwise the
same, for one frame and for layers. -/
private def treeRequest (tree : Option Bool) (layers : Bool) : JSON.Json :=
  .object ([("op",.string "render"),("url",.string "https://e.test/"),("checks",.bool false)] ++
    (if layers then [("layers",.bool true),("shell",.object [("scroll",.number "0")])] else []) ++
    ((tree.map fun t => [("tree",.bool t)]).getD []))
private def treeAnswer (tree : Option Bool) (layers : Bool) : String :=
  (WebDocument.runUncached "<p>A <b>B</b></p><svg width='20' height='20'><g><rect width='9' height='9'/></g></svg>"
    (treeRequest tree layers) 200 100).toOption.getD ""
private def dropField (key : String) : JSON.Json → JSON.Json
  | .object fields => .object (fields.filter (·.1 != key))
  | other => other
/-- The answer with no `tree` field, at the top and in each layer. -/
private def dropTree (j : JSON.Json) : JSON.Json :=
  match dropField "tree" j with
  | .object fields => .object (fields.map fun (k,v) => (k,dropField "tree" v))
  | other => other
private def sameButTree (a b : String) : Bool :=
  match JSON.parseJsonText a, JSON.parseJsonText b with
  | .ok (x,_), .ok (y,_) => dropTree x == dropTree y
  | _, _ => false
#guard [false,true].all fun layers =>
  contains (treeAnswer none layers) "\"tree\":null" &&
  treeAnswer none layers == treeAnswer (some false) layers &&
  !contains (treeAnswer (some true) layers) "\"tree\":null" &&
  contains (treeAnswer (some true) layers) "\"tree\":[" &&
  sameButTree (treeAnswer none layers) (treeAnswer (some true) layers)

/-! Answers with sections (issue 1268). Differential guards, not a proof: the head with
each section put back as the Base64 text and the decimal tiles is the text answer of
the same request with `binary:true`, for one frame and for layers. -/
private def wordsOf (b : ByteArray) : List JSON.Json :=
  (List.range (b.size/4)).map fun i =>
    .number (toString (b[4*i]!.toNat + 256*b[4*i+1]!.toNat + 65536*b[4*i+2]!.toNat + 16777216*b[4*i+3]!.toNat))
-- `damage` is in the binary answer only (the retained compile says what changed): the host reads it.
private def fillOne (sections : Array ByteArray) : JSON.Json → JSON.Json
  | .object fields => .object ((fields.filter (·.1 != "damage")).map fun (k,v) => match k, v with
      | "dataSection", .number n => ("dataBase64",.string (NativeSVG.base64Bytes (sections.getD n.toNat! .empty)))
      | "tilesSection", .number n => ("tiles",.array (wordsOf (sections.getD n.toNat! .empty)))
      | _, _ => (k,v))
  | other => other
private def fillSections (sections : Array ByteArray) (j : JSON.Json) : JSON.Json :=
  match fillOne sections j with
  | .object fields => .object (fields.map fun (k,v) => (k,fillOne sections v))
  | other => other
private def sectionPage := "<p>A <b>B</b> and more text to wrap</p><svg width='120' height='60'><g><rect width='90' height='9'/><circle cx='30' cy='30' r='20' fill='red'/></g></svg>"
private def sectionRequest (layers : Bool) : JSON.Json :=
  .object ([("op",.string "render"),("url",.string "https://e.test/"),("binary",.bool true),("checks",.bool false)] ++
    (if layers then [("layers",.bool true),("shell",.object [("scroll",.number "0")])] else []))
private def sameAsText (layers : Bool) : Bool :=
  match WebDocument.answerUncached true sectionPage (sectionRequest layers) 200 100,
      WebDocument.runUncached sectionPage (sectionRequest layers) 200 100 with
  | .ok (head,sections), .ok text =>
    match JSON.parseJsonText head, JSON.parseJsonText text with
    | .ok (h,_), .ok (t,_) => sections.size == (if layers then 4 else 2) && fillSections sections h == t &&
        !contains head "dataBase64"
    | _, _ => false
  | _, _ => false
#guard sameAsText false
#guard sameAsText true

/-! Native hit-testing uses the presented frame's typed links. -/
private def nativeOldLink : Rendering.LinkRegion := ⟨7,"old",10,10,20,20⟩
private def nativeNewLink : Rendering.LinkRegion := ⟨9,"new",10,10,20,20⟩

private def nativeLinksAboveOldLimit : Bool :=
  let long := String.ofList (List.replicate 2000 'a')
  let remote : Rendering.LinkRegion := ⟨8,long,60,60,20,20⟩
  let regions := (Array.replicate 550 remote).push nativeOldLink
  let rejected := match Rendering.Links.decode (Rendering.Links.encode regions) with
    | .error message => message == "link regions: input exceeds 1MiB"
    | .ok _ => false
  let frames := ({} : WebDocument.NativeLinkFrames).issue 0 100 100 regions.toList
  rejected && frames.hit 1 12 12 == "{\"sourceNode\":7,\"href\":\"old\"}" &&
    frames.hit 1 1 1 == "null"

#guard nativeLinksAboveOldLimit

private def nativeRetainsPresented : Bool :=
  let start := ({} : WebDocument.NativeLinkFrames).issue 0 100 100 [nativeOldLink]
  let failed := start.issue 1 100 100 [nativeNewLink]
  let retried := failed.issue 1 100 100 [nativeNewLink]
  let advanced := retried.issue 3 100 100 []
  let old := "{\"sourceNode\":7,\"href\":\"old\"}"
  let new := "{\"sourceNode\":9,\"href\":\"new\"}"
  let hit := WebDocument.nativeLinkHit retried
  start.hit 1 12 12 == old && failed.hit 1 12 12 == old && retried.hit 1 12 12 == old &&
    retried.hit 2 12 12 == "null" && advanced.hit 1 12 12 == "null" &&
    advanced.hit 3 12 12 == new && retried.hit 0 12 12 == "null" &&
    hit (json [("frame",.number "1"),("x",.number "-1"),("y",.number "12")]) == "null" &&
    hit (json [("frame",.number "1"),("x",.number "12"),("y",.number "100")]) == "null" &&
    hit (json [("frame",.number "1"),("x",.string "12"),("y",.number "12")]) == "null"

#guard nativeRetainsPresented

private def nativePlainRender : Option Bool := do
  let source := "<a href='next' style='display:block;width:80px;height:30px'>Link</a>"
  let fields : List (String × JSON.Json) := [("op",.string "render"),("url",.string "https://e.test/"),("checks",.bool false),
    ("shell",.object [("scroll",.number "0")])]
  let (engine,native) := Id.run (WebDocument.answerIn (M := Id) {} false source
    (json (("nativeLinkFrame",.number "0")::fields)) 320 240)
  let (engine,legacy) := Id.run (WebDocument.answerIn (M := Id) engine false source (json fields) 320 240)
  let native ← JSON.parseJson? (← native.toOption).1
  let legacy ← JSON.parseJson? (← legacy.toOption).1
  let nativeLinks ← (native.field? "webRender").bind (·.field? "links")
  let legacyLinks ← (legacy.field? "webRender").bind (·.field? "links")
  let regions ← (Rendering.Links.decode legacyLinks.toString).toOption
  let region ← regions.head?
  let x := region.x + region.width / 2
  let y := region.y + region.height / 2
  let (_,picked) := Id.run (WebDocument.answerIn (M := Id) engine false ""
    (json [("op",.string "nativeLinkHit"),("frame",.number "1"),("x",.number (toString x)),
      ("y",.number (toString y))]) 1 1)
  return native.field? "nativeLinkFrame" == some (.number "1") &&
    (legacy.field? "nativeLinkFrame").isNone && nativeLinks == .array [] &&
    -- The answer is `targetJSON` with the region's `box` (in window pixels) after it.
    (picked.toOption.map (·.1.startsWith ((Rendering.Links.targetJSON (some region)).dropEnd 1).toString)) == some true &&
    (picked.toOption.map (·.1.contains '[')) == some true

#guard nativePlainRender == some true

/-- Request field `"stats": true`: the answer has `frameClass`, an object of numbers (the first
render makes one layout; the same render again makes none); without the field, no `frameClass`
(https://github.com/danbri/factoidal-core/issues/1381, BubblePopView `-BubblePopFrameStats 1`). -/
private def frameClassStats : Option Bool := do
  let source := "<p style='width:80px'>Stats</p>"
  let fields : List (String × JSON.Json) := [("op",.string "render"),("url",.string "https://e.test/"),
    ("checks",.bool false)]
  let (engine,first) := Id.run (WebDocument.answerIn (M := Id) {} false source
    (json (("stats",.bool true)::fields)) 320 240)
  let (engine,second) := Id.run (WebDocument.answerIn (M := Id) engine false source
    (json (("stats",.bool true)::fields)) 320 240)
  let (_,plain) := Id.run (WebDocument.answerIn (M := Id) engine false source (json fields) 320 240)
  let first ← JSON.parseJson? (← first.toOption).1
  let second ← JSON.parseJson? (← second.toOption).1
  let plain ← JSON.parseJson? (← plain.toOption).1
  let c1 ← first.field? "frameClass"
  let c2 ← second.field? "frameClass"
  return c1.field? "layout" == some (.number "1") && c2.field? "layout" == some (.number "0") &&
    plain.field? "frameClass" == none

#guard frameClassStats == some true

-- Other answers have no section.
#guard (WebDocument.answerUncached true "" (json [("op",.string "shellSubmit"),("address",.string "a")]) 1 1).toOption.map (·.2.size) == some 0
-- The layout of `packAnswer`.
#guard (WebDocument.packAnswer "{}" #[⟨#[1,2,3,4,5]⟩]).data.toList ==
  [28,0,0,0, 4,0,0,0, 1,0,0,0, 5,0,0,0, 123,125,32,32, 1,2,3,4,5,0,0,0]
-- The address edit op: the edit state and the text for the clipboard (issue 1268).
private def shellEdit (action text : String) (shell : JSON.Json) : Option JSON.Json := do
  let output ← (WebDocument.run "" (json [("op",.string "shellEdit"),("action",.string action),("text",.string text),("shell",shell)]) 1 1).toOption
  return (← (JSON.parseJsonText output).toOption).1
#guard ((shellEdit "focus" "https://x.org/" (json [])).bind (·.field? "anchor")) == some (.number "0")
#guard ((shellEdit "copy" "" (json [("address",.string "abc"),("cursor",.number "3"),("anchor",.number "1")])).bind (·.field? "clipboard")) == some (.string "bc")
#guard ((shellEdit "cut" "" (json [("address",.string "abc"),("cursor",.number "3"),("anchor",.number "1")])).bind (·.field? "address")) == some (.string "a")
#guard ((shellEdit "copy" "" (json [("address",.string "abc"),("cursor",.number "3")])).bind (·.field? "clipboard")) == some .null
#guard (WebDocument.run "" (json [("op",.string "keyTable"),("platform",.string "mac")]) 1 1).toOption.map (fun t => decide ((t.splitOn "\"p\"").length > 1)) == some true
-- Issue 1031: Command-click on macOS opens a background tab; a plain click follows the link.
#guard (WebDocument.run "" (json [("op",.string "linkGesture"),("platform",.string "mac"),("button",.number "0"),("modifiers",.number "2")]) 1 1).toOption.map (fun t => decide ((t.splitOn "\"backgroundTab\"").length > 1)) == some true
#guard (WebDocument.run "" (json [("op",.string "linkGesture"),("platform",.string "other"),("button",.number "0"),("modifiers",.number "0")]) 1 1).toOption.map (fun t => decide ((t.splitOn "\"follow\"").length > 1)) == some true
-- A double click does not follow a link: it selects a word (issue 1031).
#guard (WebDocument.run "" (json [("op",.string "pointerUp"),("selection",.array [.number "5",.number "5",.number "5",.number "5"]),("clicks",.number "2")]) 1 1).toOption.map (fun t => decide ((t.splitOn "\"select\"").length > 1)) == some true
#guard (WebDocument.run "" (json [("op",.string "pointerUp"),("selection",.array [.number "5",.number "5",.number "5",.number "5"]),("clicks",.number "1")]) 1 1).toOption.map (fun t => decide ((t.splitOn "\"click\"").length > 1)) == some true
-- The context menu (issue 1031): a link under the press gives the link menu, none the page menu.
#guard (WebDocument.run "" (json [("op",.string "shellContext"),("shell",.object []),("link",.string "https://x.org/"),("selection",.bool false)]) 1 1).toOption.map (fun t => decide ((t.splitOn "\"context\":\"link\"").length > 1)) == some true
#guard (WebDocument.run "" (json [("op",.string "shellContext"),("shell",.object []),("link",.null),("selection",.bool true)]) 1 1).toOption.map (fun t => decide ((t.splitOn "\"contextSelection\":true").length > 1)) == some true

-- XHTML (HTML §14): a `.xht` URL is read as XML, so a style sheet in a CDATA section
-- applies (the WPT reference ref-filled-green-100px-square.xht has one).
private def xhtmlSource := "<!DOCTYPE html PUBLIC \"-//W3C//DTD XHTML 1.0 Strict//EN\" \"http://www.w3.org/TR/xhtml1/DTD/xhtml1-strict.dtd\">\n<html xmlns=\"http://www.w3.org/1999/xhtml\"><head><style type=\"text/css\"><![CDATA[\n div { width: 100px }\n ]]></style></head><body><div id=\"target\">a</div></body></html>"
private def xhtmlWidth (url : String) : Option String := do
  let request := json [("url",.string url)]
  let dom ← (WebDocument.prepareDOM xhtmlSource request).toOption
  let rules ← (WebDocument.rules dom request).toOption
  let styles ← (Rendering.CSS.computeAll dom rules).toOption
  let id ← dom.getElementById 0 "target"
  return reprStr (← styles[id]?).width
#guard xhtmlWidth "https://example.test/a.xht" == some (reprStr (Rendering.CSS.Length.px 100))
#guard xhtmlWidth "https://example.test/a.XHTML?x=1#y" == some (reprStr (Rendering.CSS.Length.px 100))
-- The same text as HTML: the CDATA markers are text in the style element, the rule is lost.
#guard xhtmlWidth "https://example.test/a.html" == some (reprStr Rendering.CSS.Length.auto)
-- Not well-formed XML is refused, as an XML user agent shows a parse error.
#guard (WebDocument.prepareDOM "<html xmlns=\"http://www.w3.org/1999/xhtml\"><p></html>" (json [("url",.string "a.xht")])).toOption.isNone

/-! ### Media queries against the viewport, and liberal mode (WebAccept)

Each blocking construct of the real sites of 8 November has an original case here:
a `media` condition on a `link` or `style`, a module script, a stylesheet that was not
fetched, and nesting deeper than layout reads. -/
private def liberal : String × JSON.Json := ("liberal",.bool true)
private def asks : String × JSON.Json := ("diagnostics",.bool true)
private def sizeAt (w : Nat) (html : String) (sources : List String) (fields : List (String × JSON.Json) := []) : Option Float := do
  let dom := DOM.parseHtmlDocument html
  let rules ← (WebDocument.rules dom (withSheets dom sources fields) (WebDocument.mediaEnv "screen" w 600 100)).toOption
  let styles ← (Rendering.CSS.computeAll dom rules).toOption
  let id ← dom.getElementById 0 "target"
  return (← styles[id]?).fontSize
-- The viewport of a layout in CSS px: device pixels over the text scale.
#guard (WebDocument.mediaEnv "screen" 1600 1000 200).width == some 800
#guard sizeAt 800 "<style media='(min-width: 500px)'>p{font-size:30px}</style><p id=target>A</p>" [] == some 30
#guard sizeAt 400 "<style media='(min-width: 500px)'>p{font-size:30px}</style><p id=target>A</p>" [] == some 16
#guard sizeAt 800 "<link rel=stylesheet href=wide.css media='screen and (min-width: 500px)'><p id=target>A</p>" ["p{font-size:30px}"] == some 30
#guard sizeAt 400 "<link rel=stylesheet href=wide.css media='only screen and (min-width: 500px)'><p id=target>A</p>" ["p{font-size:30px}"] == some 16
#guard sizeAt 400 "<style>@media (max-width: 600px){p{font-size:12px}} @media print{p{font-size:50px}}</style><p id=target>A</p>" [] == some 12
#guard sizeAt 800 "<style>@media (max-width: 600px){p{font-size:12px}}</style><p id=target>A</p>" [] == some 16
#guard sizeAt 800 "<style media='not print'>p{font-size:20px}</style><style media='(prefers-color-scheme: dark)'>p{font-size:40px}</style><p id=target>A</p>" [] == some 20
-- A media condition that can not be read: strict refuses the page, liberal does not apply the sheet.
#guard sizeAt 800 "<style media='screen or print'>p{font-size:30px}</style><p id=target>A</p>" [] == none
#guard sizeAt 800 "<style media='screen or print'>p{font-size:30px}</style><p id=target>A</p>" [] [liberal] == some 16
#guard sizeAt 800 "<link rel=stylesheet href=a.css media='screen or print'><p id=target>A</p>" ["p{font-size:30px}"] [liberal] == some 16
-- An external stylesheet that was not fetched: strict refuses, liberal draws without it.
#guard (WebDocument.rules externalDOM (json [liberal])).toOption.isSome
#guard (WebDocument.rules externalDOM (json [("resourceFailures",.array [json [("nodeId",.number (toString linkId)),("reason",.string "HTTP 404")]])])).toOption.isNone
#guard (WebDocument.rules externalDOM (json [liberal,("resourceFailures",.array [json [("nodeId",.number (toString linkId)),("reason",.string "HTTP 404")]])])).toOption.isSome
-- Malformed resources stay refused in both modes.
#guard (WebDocument.rules externalDOM (json [liberal,("resources",.array [resource linkId "p{}",resource linkId "p{}"])])).toOption.isNone
#guard (WebDocument.rules externalDOM (json [liberal,("resources",.string "bad")])).toOption.isNone
-- Module scripts: both modes accept the page with no diagnostic; the host is given the
-- classic scripts only (the script session fetches and runs the modules).
private def moduleDOM := DOM.parseHtmlDocument "<script type=module>import x from './x.js'</script><script>var a=1</script><p>A</p>"
private def diagnosticsOf (j : JSON.Json) : Nat := match j.field? "diagnostics" with | some (.array ds) => ds.length | _ => 0
#guard match WebDocument.inspect moduleDOM "https://e.test/" with
  | .ok j => diagnosticsOf j == 0 && (match j.field? "scripts" with | some (.array [_]) => true | _ => false)
  | _ => false
#guard match WebDocument.inspect moduleDOM "https://e.test/" (json [liberal]) with
  | .ok j => diagnosticsOf j == 0 && (match j.field? "scripts" with | some (.array [_]) => true | _ => false)
  | _ => false
-- Scripts off (the host runs no page scripts): liberal leaves every page script out, classic
-- and module, and says so once.
#guard match WebDocument.inspect moduleDOM "https://e.test/" (json [liberal,("scripting",.bool false)]) with
  | .ok j => diagnosticsOf j == 1 && j.field? "scripts" == some (.array [])
  | _ => false
-- A document that strict mode accepts: liberal mode gives the same answer and no diagnostics.
#guard (WebDocument.inspect urlDOM "https://example.test/a/page.html" (json [liberal])).toOption == some inspected

-- Renders: the answer, its diagnostics, and the note that links to the console.
private def renderText (html : String) (fields : List (String × JSON.Json)) : String :=
  (WebDocument.runUncached html (json ([("op",.string "render"),("url",.string "https://e.test/p.html")] ++ fields)) 400 300).toOption.getD ""
private def mentions (text part : String) : Nat := (text.splitOn part).length - 1
-- (The example is a media condition that can not be read; a module script is no longer a skip.)
private def mediaPage := "<!doctype html><title>M</title><style media='screen or print'>p{color:red}</style><p>Words</p>"
#guard renderText mediaPage [] == ""
#guard mentions (renderText mediaPage [liberal,asks]) "\"diagnostics\"" == 1
#guard mentions (renderText mediaPage [liberal]) "\"diagnostics\"" == 0
#guard mentions (renderText mediaPage [liberal]) "foafnaut://console" ≥ 1
#guard mentions (renderText mediaPage [liberal,asks]) "\"feature\":\"stylesheet media condition\"" ≥ 1
private def plainPage := "<!doctype html><title>P</title><style media='(min-width: 100px)'>p{color:red}</style><p>Words <a href=x.html>link</a></p>"
#guard renderText plainPage [] != ""
#guard renderText plainPage [liberal] == renderText plainPage []
#guard mentions (renderText plainPage [liberal,asks]) "diagnostics" == 0
-- Nesting deeper than layout reads (64 levels): strict refuses, liberal draws the page
-- without the deepest content and says so.
private def deepPage := "<!doctype html><title>D</title><p>Top</p>" ++ String.join (List.replicate 80 "<div>") ++ "deep" ++
  String.join (List.replicate 80 "</div>")
#guard renderText deepPage [] == ""
#guard mentions (renderText deepPage [liberal,asks]) "\"feature\":\"nesting depth\"" == 1
-- A resource limit that a page reaches is reported in both modes (issue 865): 65 different
-- background images, past `maxBackgroundImages` (64); a page under the limit reports nothing.
private def backgroundsPage (n : Nat) : String := "<!doctype html><title>B</title>" ++
  String.join ((List.range n).map fun i => s!"<div style='width:4px;height:4px;background-image:url(b{i}.png)'></div>")
#guard mentions (renderText (backgroundsPage 65) [asks]) "\"limit\":\"maxBackgroundImages\"" == 1
#guard mentions (renderText (backgroundsPage 65) [liberal,asks]) "\"limit\":\"maxBackgroundImages\"" == 1
#guard mentions (renderText (backgroundsPage 3) [asks]) "\"diagnostics\"" == 0
-- 70 `@font-face` rules, past `FontFaceRule.maxFaces` (64)
private def facesPage : String := "<!doctype html><title>F</title><style>" ++
  String.join ((List.range 70).map fun i => "@font-face{font-family:f" ++ toString i ++ ";src:url(f" ++ toString i ++ ".woff2)}") ++ "</style><p>A</p>"
#guard mentions (renderText facesPage [asks]) "\"limit\":\"maxFaces\"" == 1
-- a render that names 20 different web fonts, past `maxWebFonts` (16); 3 report nothing
private def namedFonts (n : Nat) : String × JSON.Json := ("webFonts",.array ((List.range n).map fun i =>
  .object [("url",.string s!"https://e.test/f{i}.woff2"),("sha256",.string s!"{i}")]))
#guard mentions (renderText facesPage [asks,namedFonts 20]) "\"limit\":\"maxWebFonts\"" == 1
#guard mentions (renderText facesPage [liberal,asks,namedFonts 20]) "\"limit\":\"maxWebFonts\"" == 1
#guard mentions (renderText facesPage [asks,namedFonts 3]) "\"limit\":\"maxWebFonts\"" == 0
-- A 1×2 image repeated across 400×300 uses one repeating paint record.
private def tilesPage : String := "<!doctype html><title>T</title><div style='width:400px;height:300px;" ++
  "background-image:url(data:image/png;base64,iVBORw0KGgoAAAANSUhEUgAAAAEAAAACCAIAAAAW4yFwAAAAEElEQVR4nGP4z8DAwMDwHwAIAAH/B2G9UwAAAABJRU5ErkJggg==);background-size:1px 2px'></div>"
#guard renderText tilesPage [asks] != ""
#guard mentions (renderText tilesPage [asks]) "\"diagnostics\"" == 0

-- `content` with 65 parts, past `Content.maxPieces` (64): one hit with the count; 64 report nothing (issue 865)
private def piecesPage (n : Nat) : String := "<!doctype html><title>C</title><style>p::before{content:" ++
  String.join (List.replicate n "'a' ") ++ "}</style><p>A</p>"
#guard mentions (renderText (piecesPage 65) [asks]) "\"limit\":\"maxPieces\"" == 1
#guard mentions (renderText (piecesPage 65) [asks]) "\"wanted\":65" == 1
#guard mentions (renderText (piecesPage 65) [liberal,asks]) "\"limit\":\"maxPieces\"" == 1
#guard mentions (renderText (piecesPage 64) [asks]) "\"limit\":\"maxPieces\"" == 0
-- custom properties that double at each reference, so one passes `CssVars.maxValueBytes` (1 MiB):
-- 1000 bytes, doubled 11 times, is 2,048,000. 10 doublings stay under it.
private def doublingPage (n : Nat) : String := "<!doctype html><title>V</title><style>:root{--b0:" ++ "".pushn 'x' 1000 ++ ";" ++
  String.join ((List.range n).map fun i => s!"--b{i+1}:var(--b{i}) var(--b{i});") ++ "}p{margin:0}</style><p>A</p>"
#guard mentions (renderText (doublingPage 11) [asks]) "\"limit\":\"maxValueBytes\"" == 1
#guard mentions (renderText (doublingPage 11) [liberal,asks]) "\"limit\":\"maxValueBytes\"" == 1
#guard mentions (renderText (doublingPage 8) [asks]) "\"limit\":\"maxValueBytes\"" == 0
-- one custom property longer than the limit, declared as it is
#guard mentions (renderText ("<!doctype html><title>V</title><style>:root{--big:" ++ "".pushn 'x' 1048577 ++ "}</style><p>A</p>") [asks]) "\"limit\":\"maxValueBytes\"" == 1
-- `var()` fallbacks nested 32 deep end the fuel (`CssVars.maxFallbacks`); 31 deep do not
private def nestedPage (n : Nat) : String := "<!doctype html><title>N</title><style>p{width:" ++
  String.join (List.replicate n "var(--a, ") ++ "1px" ++ "".pushn ')' n ++ "}</style><p>A</p>"
#guard mentions (renderText (nestedPage 32) [asks]) "\"limit\":\"maxFallbacks\"" == 1
#guard mentions (renderText (nestedPage 31) [asks]) "\"limit\":\"maxFallbacks\"" == 0
-- a document sheet past `Style.maxSheetBytes` (8 MiB) is left out whole and reported as `stylesheetBytes` (issue 865)
private def bigSheetSkips (n : Nat) : Option Nat := do
  let dom := DOM.parseHtmlDocument ("<style>" ++ "".pushn ' ' n ++ "p{margin:0}</style><p>A</p>")
  let (_,ds) ← (WebDocument.sheetsIn .liberal dom (importRequest []) (WebDocument.mediaEnv "screen" 800 600 100)).toOption
  return (ds.filter (·.skip == .stylesheetBytes)).length
#guard bigSheetSkips 8388700 == some 1
#guard bigSheetSkips 1000 == some 0
-- grid axes with more fixed tracks than `Grid.maxTracks` (100000): one hit with the most asked
private def gridStyleOf (cols : String) : Array Rendering.CSS.Computed :=
  #[{grid := (Rendering.CSS.GridStyle.set 16 {} "grid-template-columns" cols).getD {}}]
#guard (WebDocument.gridLimits (gridStyleOf "repeat(200000, 10px)")).map (fun h => (h.name,h.limit,h.wanted)) == [("maxTracks",100000,200000)]
#guard (WebDocument.gridLimits (gridStyleOf "repeat(100000, 10px)")).isEmpty
#guard (WebDocument.gridLimits (gridStyleOf "repeat(auto-fill, 10px)")).isEmpty
#guard mentions (renderText deepPage [liberal]) "foafnaut://console" ≥ 1
-- Inline SVG the SVG reader refuses (here the attribute `filter`): strict refuses the page,
-- liberal draws it without that svg.
private def svgPage := "<!doctype html><title>S</title><p>Icon <svg width=\"16\" height=\"16\" viewBox=\"0 0 32 32\" filter=\"url(#f)\"><path d=\"M0 0h32v32H0z\"/></svg> here</p>"
-- Metadata attributes on inline SVG (`focusable` on gov.uk, `class` and `aria-hidden` on BBC News,
-- `role`, `tabindex`, `data-*`) say nothing about what is drawn: the svg is read, in both modes.
private def svgMetaPage := "<!doctype html><title>S</title><p>Icon <svg width=\"16\" height=\"16\" viewBox=\"0 0 32 32\" focusable=\"false\" class=\"icon\" aria-hidden=\"true\" role=\"img\" tabindex=\"-1\" data-x=\"1\" lang=\"en\" alt=\"an icon\"><path class=\"p\" aria-label=\"x\" d=\"M0 0h32v32H0z\"/></svg> here</p>"
#guard renderText svgMetaPage [] != ""
#guard mentions (renderText svgMetaPage [liberal,asks]) "\"feature\":\"inline SVG\"" == 0
#guard NativeSVG.inertAttribute "focusable" && NativeSVG.inertAttribute "aria-hidden" && NativeSVG.inertAttribute "data-icon" && NativeSVG.inertAttribute "alt"
#guard !NativeSVG.inertAttribute "filter" && !NativeSVG.inertAttribute "transform" && !NativeSVG.inertAttribute "fill"
#guard NativeSVG.inertAttribute "onload" && NativeSVG.inertAttribute "onclick" && NativeSVG.inertAttribute "onbegin"
#guard !NativeSVG.inertAttribute "on" && !NativeSVG.inertAttribute "opacity" && !NativeSVG.inertAttribute "onLoad"
-- A root sized in `em` (BBC News: width="7em"): the layout computed the box, the reader takes it.
private def svgEmPage := "<!doctype html><title>S</title><p>Icon <svg width=\"2em\" height=\"1em\" viewBox=\"0 0 64 32\"><path d=\"M0 0h32v32H0z\"/></svg> here</p>"
#guard renderText svgEmPage [] != ""
#guard renderText svgPage [] == ""
#guard mentions (renderText svgPage [liberal,asks]) "\"feature\":\"inline SVG\"" == 1
-- An SVG box with a percentage height and no definite containing height: the height is auto
-- (CSS 2.1 §10.5; here 10 px, from the width and the viewBox). Strict mode draws the page, and
-- liberal mode has no inline SVG diagnostic. (Until 2026-11-14 strict refused the page and
-- liberal took the svg out.)
private def svgBoxPage := "<!doctype html><title>B</title><div><svg width=\"10\" height=\"100%\" viewBox=\"0 0 10 10\"><rect width=\"10\" height=\"10\"/></svg></div><p>Words</p>"
#guard renderText svgBoxPage [] != ""
#guard mentions (renderText svgBoxPage [liberal,asks]) "\"feature\":\"inline SVG\"" == 0
-- The console page lists the entries a host kept.
#guard mentions (WebConsole.answer (json [("tab",.number "1"),("entries",.array [json [("source",.string "System"),
  ("severity",.string "warning"),("feature",.string "module script"),("message",.string "unsupported JavaScript module script")]])])) "module script" ≥ 1

-- Device pixels (dprfix): a window on a 2x screen (twice the device pixels on each side, twice
-- the zoom, zoomUnit 200) is laid out as the 1x window and drawn at twice the size: each box
-- is the 1x box times two; a 16px margin is 32 device pixels and a 760px column 1520.
private def dprPage := "<!doctype html><style>body{margin:16px}main{width:760px}div{height:20px;background:#c00}</style><main><div></div><p>Words of text in a column of the page, in a few lines.</p><a href=x>link</a></main>"
private def laidAt (width height percent unit : Nat) : Option WebDocument.Laid :=
  (WebDocument.layOut {} ⟨dprPage,WebDocument.layoutRequest (json [("textScalePercent",.number (toString percent)),
    ("zoomUnit",.number (toString unit))]),width,height,0,[],[],(none,none)⟩).toOption
private def scaledBy (k : Nat) : Bool :=
  match laidAt 900 600 200 100, laidAt (900*k) (600*k) (200*k) (100*k) with
  | some a,some b =>
    let f := Float.ofNat k
    a.boxes.size == b.boxes.size && a.boxes.size > 0 &&
      (a.boxes.zip b.boxes).all (fun (p,q) => p.source == q.source && p.x*f == q.x && p.y*f == q.y && p.width*f == q.width && p.height*f == q.height) &&
      a.scene.links.size == b.scene.links.size && a.scene.glyphRuns.size == b.scene.glyphRuns.size &&
      (a.scene.glyphRuns.zip b.scene.glyphRuns).all (fun (p,q) => p.fontSize*f == q.fontSize)
  | _,_ => false
#guard scaledBy 2
#guard scaledBy 3
#guard (laidAt 1800 1200 400 200).map (fun l => l.boxes.any fun b => b.x == 32 && b.width == 1520) == some true
-- Drawn: the red block's middle is red at 2x where the 1x layout puts it, scaled; at zoomUnit 100
-- (no field) the page is the layout of before.
#guard match laidAt 1800 1200 400 200 with
  | some l => match WebRenderSVG.toScene l.scene with
    | .ok s => (s.samplePixels [(2*(16+380),2*(16+10)),(2*(16+790),2*(16+10)),(2*(16+380),8)]).map (fun c => c.r > 0.7 && c.g < 0.1) == [true,false,false]
    | .error _ => false
  | none => false
#guard (laidAt 900 600 200 100).map (·.boxes.size) ==
  (WebDocument.layOut {} ⟨dprPage,WebDocument.layoutRequest (json [("textScalePercent",.number "200")]),900,600,0,[],[],(none,none)⟩).toOption.map (·.boxes.size)
-- A page script sees CSS pixels: the viewport of a 2x window is half its device pixels.
#guard WebScripts.viewport (json [("width",.number "2880"),("height",.number "1800"),("zoomUnit",.number "200")]) == some (1440,900)
#guard WebScripts.viewport (json [("width",.number "1440"),("height",.number "900")]) == some (1440,900)
#guard WebDocument.layoutInputs 2880 1800 400 200 == (1440,900,200)

/-! Text autosizing (issue https://github.com/danbri/factoidal-core/issues/1568). An iPhone 17 Pro
(402 pt wide, scale 3: 1206 device px) in Boring mode lays a page with no viewport `meta` out
980 CSS px wide. Body text of 16 CSS px in a block wider than the screen shows at 17 pt, the
system body size: 51 device px. The CSS is that of the Project Gutenberg e-texts (body margins of
10%, headings in percent); the words are our own. -/
private def gutenbergLike (extra : String := "") (head : String := "") : String :=
  "<!doctype html><html><head>" ++ head ++ "<style>body{text-align:justify}@media screen{body{margin-left:10%;margin-right:10%}}" ++
  "h2{font-size:175%;text-align:center}" ++ extra ++ "</style></head><body><h2>CHAPTER ONE</h2>" ++
  "<p>" ++ String.join (List.replicate 30 "The reader turned the page and found more words waiting there. ") ++ "</p></body></html>"
private def phoneRuns (html : String) (boring : Bool := true) : List (Float × String) :=
  match WebDocument.layOut {} ⟨html,WebDocument.layoutRequest (json [("zoomUnit",.number "300"),
      ("textScalePercent",.number "300"),("platform",.string "ios"),("boringMode",.bool boring)]),1206,2622,0,[],[],(none,none)⟩ with
  | .ok l => l.scene.glyphRuns.toList.map fun r => (r.fontSize, r.text)
  | .error _ => []
private def runSize (runs : List (Float × String)) (word : String) : Float :=
  ((runs.find? fun (_, t) => (t.splitOn word).length > 1).map (·.1)).getD 0
-- The body text: 41 CSS px (16 × 17 × 980 / (16 × 402), rounded) at 1206/980 device px each: 50 to 51.
#guard let z := runSize (phoneRuns gutenbergLike) "reader"; z >= 49 && z <= 52
-- The heading keeps a larger size than the body (Blink's slope above 16 px).
#guard runSize (phoneRuns gutenbergLike) "CHAPTER" > runSize (phoneRuns gutenbergLike) "reader"
-- `text-size-adjust: none` (and the prefixed form): the text of before, 16 × 1206 / 980 = 19.7 device px.
#guard let z := runSize (phoneRuns (gutenbergLike "body{text-size-adjust:none}")) "reader"; z >= 19 && z <= 20.5
#guard let z := runSize (phoneRuns (gutenbergLike "html{-webkit-text-size-adjust:100%}")) "reader"; z >= 19 && z <= 20.5
-- A page with a viewport `meta` element is not autosized: 16 CSS px at scale 3 is 48 device px.
#guard runSize (phoneRuns (gutenbergLike "" "<meta name=viewport content='width=device-width'>")) "reader" == 48
-- Boring mode off: no viewport `meta` width and no autosizing (the window width, 16 × 3).
#guard runSize (phoneRuns gutenbergLike false) "reader" == 48


/-! `WebPaint.cull`: curves off the canvas made lines and long curves cut draw the same
pixels (the CPU raster of the backend, with and without it). -/
private def cullPixels (svg : String) (w : Nat := 80) (h : Nat := 60) : Option Nat :=
  let html := "<!doctype html><style>body{margin:0}</style>" ++ svg
  match WebDocument.layOut {} ⟨html,WebDocument.layoutRequest (json []),w,h,0,[],[],(none,none)⟩ with
  | .error _ => none
  | .ok laid =>
    match WebRenderSVG.toScene laid.scene, WebRenderSVG.toScene (WebPaint.cull laid.scene) with
    | .ok a,.ok b =>
      let x := (a.rasterFast 0 a.height).data; let y := (b.rasterFast 0 b.height).data
      if x.size != y.size then none else
      some ((List.range x.size).foldl (fun n i => if x[i]! != y[i]! then n+1 else n) 0)
    | _,_ => none
private def bigCurves (k : String) : String :=
  "<svg width='80' height='60' viewBox='0 0 80 60'><g transform='translate(40 30) scale(" ++ k ++ ") translate(-40 -30)'>" ++
  "<path d='M10 50 Q40 -20 70 50 C60 70 20 70 10 50Z' fill='#204080'/><path d='M38 28 C39 26 42 26 43 28 C44 31 41 33 40 33 C39 33 37 31 38 28Z' fill='#d04020'/></g></svg>"
#guard cullPixels (bigCurves "1") == some 0
#guard cullPixels (bigCurves "8") == some 0
#guard cullPixels (bigCurves "40") == some 0
#guard cullPixels (bigCurves "200") == some 0
-- The svg in a window larger than it: what is outside its box is not drawn.
#guard cullPixels (bigCurves "40") 160 120 == some 0



-- A render that names more images than the engine holds is drawn, not refused (issue 831):
-- the names past `maxHeldImages` are left out.
private def manyNamed := JSON.Json.object [("heldImages",.array ((List.range 200).map fun i =>
  .object [("key",.string s!"https://example.test/{i}.png"),("sha256",.string "00")]))]
#guard (WebDocument.namedImages manyNamed).toOption.map (·.length) == some WebDocument.maxHeldImages

/-! ## Op `navigation` and op `subresource` in Tor mode (issue 1060) -/

private def navStart (fields : List (String × JSON.Json)) : Net.Navigation.Table × String :=
  WebDocument.navigationOp {} (json (("action",.string "start") :: fields))
private def wireOfAnswer (s : String) : Option JSON.Json :=
  (JSON.parseJson? s).bind (·.field? "wire")
private def hdr (w : JSON.Json) (name : String) : Option String :=
  match w.field? "headers" with
  | some (.array hs) => hs.findSome? fun
    | .array [.string n, .string v] => if n.toLower == name then some v else none
    | _ => none
  | _ => none
private def navAnswer (tab : Net.Navigation.Table) (answer : JSON.Json) :=
  WebDocument.navigationOp tab (json [("action",.string "answer"),("id",.number "1"),("answer",answer)])

-- a navigation start in Tor mode gives a wire marked tor, in the partition of the target's origin
#guard match wireOfAnswer (navStart [("url",.string "https://a.example/x"),("tor",.bool true)]).2 with
  | some w => w.field? "tor" == some (.bool true) && w.field? "partition" == some (.string "https://a.example") &&
      w.field? "resolve" == none && w.field? "address" == none
  | none => false
-- a redirect hop keeps the partition of the first URL
#guard
  let (tab, _) := navStart [("url",.string "https://a.example/r"),("tor",.bool true)]
  let (_, out) := navAnswer tab (json [("id",.number "1"),("status",.number "302"),
    ("headers",.array [.array [.string "Location",.string "https://b.example/y"]])])
  match wireOfAnswer out with
  | some w => w.field? "url" == some (.string "https://b.example/y") && w.field? "tor" == some (.bool true) &&
      w.field? "partition" == some (.string "https://a.example")
  | none => false
-- a POST followed by a 303 becomes a GET with no body
#guard
  let (tab, first) := navStart [("url",.string "https://a.example/post"),("method",.string "POST"),
    ("bodyBase64",.string "cT0x"),("bodyType",.string "application/x-www-form-urlencoded"),
    ("initiator",.string "https://a.example/form"),("tor",.bool true)]
  let (_, out) := navAnswer tab (json [("id",.number "1"),("status",.number "303"),
    ("headers",.array [.array [.string "Location",.string "/done"]])])
  (match wireOfAnswer first with
   | some w => w.field? "method" == some (.string "POST") && w.field? "bodyBase64" == some (.string "cT0x")
   | none => false) &&
  (match wireOfAnswer out with
   | some w => w.field? "method" == some (.string "GET") && w.field? "bodyBase64" == none &&
       hdr w "content-type" == none && w.field? "url" == some (.string "https://a.example/done")
   | none => false)
-- a direct-mode .onion navigation fails
#guard match JSON.parseJson? (navStart [("url",.string "http://abcdefghijklmnop.onion/")]).2 with
  | some j => (j.field? "fail").isSome && j.field? "wire" == none
  | none => false
-- the final answer: done, with the status, type and URL
#guard
  let (tab, _) := navStart [("url",.string "https://a.example/"),("tor",.bool true)]
  let (_, out) := navAnswer tab (json [("id",.number "1"),("status",.number "200"),
    ("headers",.array [.array [.string "Content-Type",.string "text/html"]])])
  match (JSON.parseJson? out).bind (·.field? "done") with
  | some d => d.field? "status" == some (.number "200") && d.field? "type" == some (.string "text/html") &&
      d.field? "url" == some (.string "https://a.example/") && (d.field? "download").isNone
  | none => false
private def nativeNavAnswer (tab : Net.Navigation.Table) (answer : JSON.Json) :=
  WebDocument.navigationOp tab (json [("action",.string "answer"),("id",.number "1"),
    ("nativeDownload",.bool true),("answer",answer)])

private def downloadFields (headers : List (String × String)) : JSON.Json :=
  .array (headers.map fun (name, value) => .array [.string name,.string value])

private def finalDownload (status contentType : String) (headers : List (String × String)) :
    Option JSON.Json := do
  let (tab, _) := navStart [("url",.string "https://a.example/report"),("tor",.bool true)]
  let (_, reply) := nativeNavAnswer tab (json [("status",.number status),
    ("headers",downloadFields (("Content-Type",contentType) :: headers))])
  let done ← (JSON.parseJson? reply).bind (·.field? "done")
  done.field? "download"

private def attachment := ("Content-Disposition","attachment; filename=other.html")
private def inlineDisposition := ("content-disposition","inline")
#guard finalDownload "200" "text/html" [] == some (json [("action",.string "show")])
#guard finalDownload "200" "text/html" [attachment] ==
  some (json [("action",.string "save"),("name",.string "other.html")])
#guard finalDownload "200" "text/html" [attachment,inlineDisposition] ==
  some (json [("action",.string "show")])
#guard finalDownload "200" "application/octet-stream" [inlineDisposition,attachment] ==
  some (json [("action",.string "save"),("name",.string "report")])
#guard finalDownload "404" "text/html" [attachment] == some (json [("action",.string "show")])
#guard (finalDownload "300" "text/html" [attachment]).bind (·.field? "action") == some (.string "refuse")
#guard
  let (tab, _) := navStart [("url",.string "https://a.example/start"),("tor",.bool true)]
  let (tab, redirected) := nativeNavAnswer tab (json [("status",.number "302"),
    ("headers",downloadFields [("Location","/report"),attachment])])
  let (_, final) := nativeNavAnswer tab (json [("status",.number "200"),
    ("headers",downloadFields [("Content-Type","text/html")])])
  (JSON.parseJson? redirected).any (fun reply => (reply.field? "wire").isSome && (reply.field? "done").isNone) &&
    (((JSON.parseJson? final).bind (·.field? "done")).bind (·.field? "download")) ==
      some (json [("action",.string "show")])

-- `"stats":true`: the first render lays out (`firstFrame`), the same render again keeps the layout
-- and the scene, another document lays out (`documentChanged`)
private def statsPage := "<p>a</p>"
private def statsRequest := "{\"op\":\"render\",\"url\":\"https://e.test/p/\",\"stats\":true}"
#guard
  let first := WebDocument.runIn {} statsPage ((JSON.parseJson? statsRequest).getD .null) 40 40
  let second := WebDocument.runIn first.1 statsPage ((JSON.parseJson? statsRequest).getD .null) 40 40
  let other := WebDocument.runIn second.1 "<p>b</p>" ((JSON.parseJson? statsRequest).getD .null) 40 40
  let plain := WebDocument.runIn first.1 statsPage ((JSON.parseJson? "{\"op\":\"render\",\"url\":\"https://e.test/p/\"}").getD .null) 40 40
  let field := fun (a : String) (f : String) => (JSON.parseJson? a).bind (·.field? f)
  match first.2, second.2, other.2, plain.2 with
  | .ok a, .ok b, .ok d, .ok c =>
    -- `frameClass` is the object of counts of `frameClassJson`
    let count := fun (x : String) (k : String) => ((field x "frameClass").bind (·.field? k)).map (·.toString)
    count a "layout" == some "1" && field a "layoutWhy" == some (.string "firstFrame") &&
    count b "layout" == some "0" && count b "kept" == some "1" && field b "layoutWhy" == none &&
    count d "layout" == some "1" && field d "layoutWhy" == some (.string "documentChanged") &&
    field c "frameClass" == none
  | _, _, _, _ => false

-- subresource start with "tor": true gives a tor wire, in the document's partition
#guard
  let (_, _, out) := WebDocument.subresourceOp {} (json [("action",.string "start"),("kind",.string "image"),
    ("url",.string "https://b.example/x.png"),("documentURL",.string "https://a.example/page.html"),("tor",.bool true)])
  match wireOfAnswer out with
  | some w => w.field? "tor" == some (.bool true) && w.field? "partition" == some (.string "https://a.example") &&
      w.field? "resolve" == none && w.field? "address" == none
  | none => false
-- and without it, the name is resolved first (direct mode), with no tor mark
#guard
  let (_, _, out) := WebDocument.subresourceOp {} (json [("action",.string "start"),("kind",.string "image"),
    ("url",.string "https://b.example/x.png"),("documentURL",.string "https://a.example/page.html")])
  match wireOfAnswer out with
  | some w => w.field? "resolve" == some (.bool true) && w.field? "tor" == none
  | none => false

/-! ### The address text with an emoji (issue 1473)

The vendored OFL fonts (`third_party/fonts`) are read from the file system when this file is
checked: Liberation Mono is the monospace face, Noto Color Emoji Animals the page font list.
A missing font file fails the check. -/

private def fontRoots : List String := ["../../third_party/fonts","third_party/fonts","../../../third_party/fonts"]

private def readFontFile (rel : String) : IO Rendering.SfntProfile.Font := do
  for root in fontRoots do
    let p := System.FilePath.mk root / rel
    if ← p.pathExists then
      match Rendering.SfntProfile.Font.read (← IO.FS.readBinFile p) rel "" with
      | .ok f => return f
      | .error e => throw (IO.userError s!"{rel}: {e}")
  throw (IO.userError s!"font {rel} not found under {fontRoots}")

private def imageFills (nodes : List Rendering.Node) : Nat :=
  ((nodes.flatMap (Rendering.Node.lowerTR Rendering.identity [])).filter fun i =>
    match i.primitive.style.fill with | .image _ => true | _ => false).length

#eval show IO Unit from do
  let mono ← readFontFile "liberation-mono/LiberationMono-Regular.ttf"
  let emoji ← readFontFile "noto-color-emoji/NotoColorEmoji-Animals.ttf"
  let held : WebDocument.HeldFont := ⟨#[emoji],{}⟩
  let h0 : WebDocument.Holds := default
  let h : WebDocument.Holds := {h0 with mono := #[mono], addressFont := WebDocument.addressFontOf mono, font := some held}
  let check := fun (ok : Bool) (what : String) => unless ok do throw (IO.userError s!"issue 1473: {what}")
  let text := "https://example.org/" ++ String.singleton (Char.ofNat 0x1F995)
  let n := text.length
  -- ASCII needs no shaping: the monospace cells draw it, as before.
  check (!h.addressFont.needsShaping "https://example.org/a") "ASCII keeps the monospace cells"
  check (h.addressFont.needsShaping text) "an emoji address is shaped"
  let some w := WebDocument.addressWordOf h text | throw (IO.userError "issue 1473: no shaped word")
  check ((w.glyphs.back?.bind (·.colour)).isSome) "the emoji glyph comes from the colour face"
  let font := {h.addressFont with shaped := some (text,w)}
  let s : WebShell.Shell := {address := text, cursor := n, anchor := n, focused := true}
  -- With the shaped word, the emoji is one image fill (its COLR paint); without it, none (a
  -- bitmap "?").
  check (imageFills (WebShell.nodes s 1200 font) == 1) "one colour image for the emoji"
  check (imageFills (WebShell.nodes s 1200 h.addressFont) == 0) "no colour image on the cell path"
  -- A printable ASCII address draws the same nodes with or without a shaped word.
  let ascii : WebShell.Shell := {s with address := "https://example.org/a"}
  check (reprStr (WebShell.nodes ascii 1200 font) == reprStr (WebShell.nodes ascii 1200 h.addressFont))
    "ASCII nodes unchanged"
  -- Caret places: the ASCII cells are 12 px at lettering size 2; the emoji is wider.
  let some v := WebShell.addressView font text 2000 2 false | throw (IO.userError "issue 1473: no view")
  check (v.caretX 0 (n-1)-v.caretX 0 (n-2) == 12) "an ASCII cell is 12 px"
  check (v.caretX 0 n-v.caretX 0 (n-1) > 12) "the emoji is wider than a cell"
  -- A press just before the end goes after the emoji; one just after the slash before it.
  check (v.indexAt 0 (v.caretX 0 n-1) == n) "a press at the end goes after the emoji"
  check (v.indexAt 0 (v.caretX 0 (n-1)+2) == n-1) "a press at the emoji's start goes before it"
  -- The same through the field of a window (WebShell.addressIndexAt, op shellPlace): a press
  -- far to the right puts the caret at the end.
  check ((s.placeAt font 1200 100000).cursor == n) "a press past the text goes to the end"

/-! ### `line-height: normal` from the font's metrics (issue 1485)

https://github.com/danbri/factoidal-core/issues/1485: Chromium and WebKit make `normal` the
font's ascent, descent and line gap (`hhea`), each rounded to whole pixels
(`Layout.FontProfile.normalLineHeight`): Noto Sans 1069, 293, 0 at 1000 units, so 13.333 px text
has 14 + 4 + 0 = 18 px lines and 16 px text 17 + 5 + 0 = 22; Liberation Serif (1825, 443, 87 at
2048) at 16 px 14 + 3 + 1 = 18. Until 2026-12-07 the engine gave 1.2 em (16 and 19.2 px). A
number or a length is kept. -/

private def lineBoxHeight (f : Rendering.SfntProfile.Font) (html : String) : IO Float := do
  let noSVG : Rendering.Layout.Embedding := fun _ _ _ _ => throw "no SVG"
  let profile ← IO.ofExcept (Rendering.SfntProfile.profile #[f] {})
  let dom := DOM.parseHtmlDocument html
  let some id := dom.getElementById 0 "t" | throw (IO.userError "issue 1485: no #t")
  let (_, boxes) ← IO.ofExcept (Rendering.Layout.render dom (← IO.ofExcept (Rendering.CSS.parse "")) profile noSVG 400 300)
  let some b := boxes.find? (·.source == id) | throw (IO.userError "issue 1485: no box")
  return b.height

#eval show IO Unit from do
  let sans ← readFontFile "noto-sans/NotoSans-Regular.ttf"
  let serif ← readFontFile "liberation-serif/LiberationSerif-Regular.ttf"
  let expect := fun (got want : Float) (what : String) => do
    unless (got-want).abs < 0.01 do
      throw (IO.userError s!"issue 1485: {what} is {got} px, not {want}")
  let p := fun (style : String) => s!"<p id=t style='margin:0;{style}'>x</p>"
  expect (← lineBoxHeight sans (p "font-size:13.333px")) 18 "Noto Sans 13.333 px"
  expect (← lineBoxHeight sans (p "font-size:16px")) 22 "Noto Sans 16 px"
  expect (← lineBoxHeight sans "<p id=t style='margin:0;font-size:16px'>x<br>y</p>") 44 "two lines of Noto Sans 16 px"
  expect (← lineBoxHeight serif (p "font-size:16px")) 18 "Liberation Serif 16 px"
  -- `normal` set again under a number; a number and a length are kept.
  expect (← lineBoxHeight sans ("<div style='line-height:2'>" ++ p "font-size:16px;line-height:normal" ++ "</div>")) 22 "normal under line-height 2"
  expect (← lineBoxHeight sans ("<div style='line-height:2'>" ++ p "font-size:16px" ++ "</div>")) 32 "inherited line-height 2"
  expect (← lineBoxHeight sans (p "font-size:16px;line-height:1.2")) 19.2 "line-height 1.2"
  expect (← lineBoxHeight sans (p "font-size:16px;line-height:20px")) 20 "line-height 20px"
