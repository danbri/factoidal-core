import WebDocument

/-! Bounded executable checks for browser compositor integration (issue 1383).
The production declarations state the cache/metadata/index invariants. These
guards exercise their callers; they do not prove GPU pixel equality, host
presentation success, or support for arbitrary HTML paint targets. -/

open L4Factoidal

private def object (fields : List (String × JSON.Json)) : JSON.Json := .object fields
private def number (n : Nat) : JSON.Json := .number (toString n)
private def nat? (j : JSON.Json) (key : String) : Option Nat :=
  match j.field? key with
  | some (.number n) => n.toNat?
  | _ => none
private def array (j : JSON.Json) (key : String) : List JSON.Json :=
  match j.field? key with
  | some (.array xs) => xs
  | _ => []

private def emptyScene (width : Nat) : Rendering.Scene :=
  {width, height := 80, mapping := {viewportWidth := Float.ofNat width, viewportHeight := 80}, tree := []}

private def baseKey : WebDocument.BrowserLayersKey :=
  {layout := 7, shell := {}, width := 320, height := 180, content := 400, fonts := []}

-- The production key is deliberately complete. A changed field must rebuild
-- the unpatched browser scene even when the page layout serial stays seven.
private def keyChanges : List WebDocument.BrowserLayersKey :=
  [{baseKey with shell := {baseKey.shell with loading := true}},
   {baseKey with shell := {baseKey.shell with address := "https://next.test/"}},
   {baseKey with shell := {baseKey.shell with theme := "dark"}},
   {baseKey with shell := {baseKey.shell with scroll := 10}},
   {baseKey with shell := {baseKey.shell with collapse := 50}},
   {baseKey with width := 321}, {baseKey with height := 181},
   {baseKey with content := 401}, {baseKey with fonts := [("mono","font-digest")]},
   {baseKey with layout := 8}]

private def keyIsolation : Bool :=
  let (first,state) := WebDocument.BrowserLayers.resolve {} baseKey (fun _ => emptyScene 11)
  let (hit,same) := state.resolve baseKey (fun _ => emptyScene 99)
  first.1 == 1 && hit.1 == first.1 && hit.2.width == 11 && same.serial == 1 &&
    keyChanges.all fun key =>
      let (changed,state) := state.resolve key (fun _ => emptyScene 12)
      let (back,state) := state.resolve baseKey (fun _ => emptyScene 13)
      changed.1 == 2 && changed.2.width == 12 && back.1 == 3 &&
        back.2.width == 13 && state.serial == 3

#guard keyIsolation

-- Uncached layouts never certify a retained scene; switching through the
-- shell-free path clears only the entry, not the lifetime counter.
#guard
  let key := {baseKey with layout := 0}
  let (_,state) := WebDocument.BrowserLayers.resolve {} key (fun _ => emptyScene 11)
  let (second,state) := state.resolve key (fun _ => emptyScene 12)
  second.1 == 2 && second.2.width == 12 && state.serial == 2
#guard
  let (_,state) := WebDocument.BrowserLayers.resolve {} baseKey (fun _ => emptyScene 11)
  let (second,_) := {state with kept := none}.resolve baseKey (fun _ => emptyScene 12)
  second.1 == 2 && second.2.width == 12

private def layerScene (colour : String) : Option Rendering.Scene :=
  (NativeSVG.parse ("<svg xmlns='http://www.w3.org/2000/svg' width='96' height='64'>" ++
    "<rect width='96' height='64' fill='" ++ colour ++ "'/>" ++
    "<g id='moving'><rect x='10' y='12' width='20' height='16' fill='teal'/></g></svg>") 96 64).toOption.map
      WebRenderSVG.fromScene

private def layerPlan : WebPaint.Plan :=
  {targets := ({} : Std.TreeMap Nat WebPaint.Target).insert 0
    {node := 0, group := some "moving", path := [], base := ""}}

private def layerInput (st : WebLayers.State) (view : Nat) (colour : String)
    (marks cpu : Bool := false) (refused : List Nat := []) : Option WebLayers.Input := do
  let scene ← layerScene colour
  return {
    scene := scene
    plan := layerPlan
    values := ({} : Std.TreeMap Nat (Rendering.Transform × Option Float)).insert 0 (Rendering.identity,none)
    serial := 17
    view := view
    width := 96
    height := 64
    deviceScale := 1
    hostHas := st.held.toList.map (·.id)
    shaders := WebLayers.shaderVersion
    marks := marks
    cpu := cpu
    refusedIds := refused}

private def composite (st : WebLayers.State) (view : Nat) (colour : String)
    (cpu : Bool := false) : Option (WebLayers.State × JSON.Json × Array ByteArray) := do
  let input ← layerInput st view colour false cpu
  match WebLayers.frameOf st input with
  | (.composite (head,sections),state) => return (state,← JSON.parseJson? head,sections)
  | _ => none

private def viewReuse : Option Bool := do
  let (first,head,_) ← composite {} 1 "red"
  let oldRoot ← first.held.find? (·.layer == 0)
  let oldMoving ← first.held.find? (·.layer != 0)
  let (same,sameHead,_) ← composite first 1 "red"
  let (changed,newHead,_) ← composite same 2 "blue"
  let newRoot ← changed.held.find? (·.layer == 0)
  let newMoving ← changed.held.find? (·.layer != 0)
  return head.field? "compositeSame" == some (.bool false) &&
    sameHead.field? "compositeSame" == some (.bool true) && (array sameHead "rasters").isEmpty &&
    newRoot.id != oldRoot.id && newRoot.data != oldRoot.data && newMoving.id == oldMoving.id &&
    newMoving.data == oldMoving.data && (array newHead "release").contains (number oldRoot.id) &&
    changed.held.all (fun r => r.serial == 17 && r.view == 2) &&
    (array newHead "rasters").all (fun r => r.field? "serial" == some (number 17) && (r.field? "view").isNone)

#guard viewReuse == some true

-- Default view zero retains the raw phone cache behaviour and wire serial.
#guard (do
  let (first,_,_) ← composite {} 0 "red"
  let (same,head,_) ← composite first 0 "red"
  return same.held.all (·.view == 0) && head.field? "compositeSame" == some (.bool true) &&
    (array head "rasters").isEmpty : Option Bool) == some true

private def refusalAcrossMarks : Option Bool := do
  let (first,_,_) ← composite {} 4 "red"
  let refused ← first.held.find? (·.layer != 0)
  let marked ← layerInput first 4 "red" true false [refused.id]
  let (.fallback markedReasons,markedState) := WebLayers.frameOf first marked | none
  let retry ← layerInput markedState 4 "red"
  let (.fallback retryReasons,_) := WebLayers.frameOf markedState retry | none
  let (changed,_,_) ← composite markedState 5 "red"
  return markedReasons.contains "marks" && markedReasons.contains "raster-refused" &&
    retryReasons.contains "raster-refused" && changed.refused.isEmpty &&
    markedState.refused.contains ((17,4),refused.layer)

#guard refusalAcrossMarks == some true

-- A compositor packet may include CPU pixels after each raster. Layout always
-- follows the old final op section; every earlier section keeps its index.
private def packetIndices (cpu : Bool) : Option Bool := do
  let (_,head,sections) ← composite {} 1 "red" cpu
  let ops ← nat? head "compositeSection"
  let scene ← layerScene "red"
  let (text,joined) := WebDocument.withCompositeLayout scene none 96 #[] none false true
    (head.toString,sections)
  let joinedHead ← JSON.parseJson? text
  let layout ← joinedHead.field? "layout"
  return ops + 1 == sections.size && joinedHead.field? "compositeSection" == some (number ops) &&
    nat? layout "section" == some sections.size && nat? layout "strings" == some (sections.size+1) &&
    joined.size == sections.size+2 && (List.range sections.size).all (fun i => joined[i]? == sections[i]?) &&
    (array head "rasters").all (fun r => (r.field? "pixelsSection").isSome == cpu)

#guard packetIndices false == some true
#guard packetIndices true == some true

-- A real HTML anchor remains in the painted reference hit map while an SVG
-- paint target supplies the page layer. Pure HTML transforms still use the
-- existing full layout path; the CPU browser harness retains that control.
private def browserPage :=
  "<style>body{margin:0}</style><a href='next' style='display:block;width:80px;height:20px'>Link</a>" ++
  "<svg xmlns='http://www.w3.org/2000/svg' width='160' height='400'>" ++
  "<g id='moving'><rect x='10' y='20' width='30' height='20' fill='teal'/>" ++
  "<animateTransform attributeName='transform' type='translate' from='0 0' to='40 0' dur='2s' repeatCount='indefinite'/>" ++
  "</g></svg>"

private def browserRequest (layers : Bool) (extra : List (String × JSON.Json) := []) : JSON.Json :=
  let fields := [("op",.string "render"),("url",.string "https://example.test/browser.html"),
    ("checks",.bool false),("shell",object [("scroll",number 10)]),
    ("nativeScroll",.bool true),("nativeLinkFrame",number 0),("nativeAnimation",.bool true),
    ("animationTime",number 500),("layoutSections",.bool true),("stats",.bool true),
    ("compositeShaders",number WebLayers.shaderVersion)] ++
    (if layers then [("compositeLayers",number 1)] else [])
  let names := extra.map (·.1)
  object (extra ++ fields.filter (fun (name,_) => !names.contains name))

private def renderBrowser (engine : WebDocument.Engine) (request : JSON.Json) :
    Option (WebDocument.Engine × JSON.Json × Array ByteArray) := do
  let (engine,answer) := Id.run (WebDocument.answerIn (M := Id) engine true browserPage request 320 180)
  let (text,sections) ← answer.toOption
  return (engine,← JSON.parseJson? text,sections)

private def layoutBytes (head : JSON.Json) (sections : Array ByteArray) : Option (ByteArray × ByteArray) := do
  let layout ← head.field? "layout"
  let numbers ← nat? layout "section"
  let strings ← nat? layout "strings"
  return (← sections[numbers]?,← sections[strings]?)

private def browserMetadataAndHit : Option Bool := do
  let (plain,plainHead,plainSections) ← renderBrowser {} (browserRequest false)
  let (layered,head,sections) ← renderBrowser {} (browserRequest true)
  let reference ← plain.nativeLinks.latest
  let region ← reference.regions.head?
  let x := region.x + region.width/2
  let y := region.y + region.height/2
  let target := Rendering.Links.targetJSON (some region)
  let plainLayout ← layoutBytes plainHead plainSections
  let layerLayout ← layoutBytes head sections
  let (next,nextHead,_) ← renderBrowser layered (browserRequest true
    [("nativeLinkFrame",number 1),("splash",object [("ms",number 5000)])])
  return head.field? "compositeAbi" == some (.string "lean-composite-v1") &&
    head.field? "nativeLinkFrame" == some (number 1) && nextHead.field? "nativeLinkFrame" == some (number 2) &&
    head.field? "webRender" == plainHead.field? "webRender" &&
    layerLayout == plainLayout &&
    (head.field? "scrollPosition").isSome && head.field? "scrollPosition" == plainHead.field? "scrollPosition" &&
    head.field? "nativeAnimation" == some (.bool true) && (head.field? "frameClass").isSome &&
    nextHead.field? "nativeSplash" == some (.bool false) &&
    plain.nativeLinks.hit 1 x y == target && layered.nativeLinks.hit 1 x y == target &&
    next.nativeLinks.hit 1 x y == target && layered.browserLayers.serial == 1 && next.browserLayers.serial == 1

#guard browserMetadataAndHit == some true

-- Resolve a marks frame under its actual browser view before passing the
-- refusal back to WebLayers. Removing the marks must not forget that refusal.
private def browserMarksKeepRefusal : Option Bool := do
  let (first,_,_) ← renderBrowser {} (browserRequest true)
  let refused ← first.layers.held.find? (·.layer != 0)
  let (marked,markedHead,_) ← renderBrowser first (browserRequest true
    [("splash",object [("ms",number 1)]),("compositeRefused",.array [number refused.id])])
  let (retry,retryHead,_) ← renderBrowser marked (browserRequest true)
  return (array markedHead "compositeFallback").contains (.string "marks") &&
    (array markedHead "compositeFallback").contains (.string "raster-refused") &&
    (array retryHead "compositeFallback").contains (.string "raster-refused") &&
    marked.browserLayers.serial == first.browserLayers.serial && retry.browserLayers.serial == first.browserLayers.serial

#guard browserMarksKeepRefusal == some true
