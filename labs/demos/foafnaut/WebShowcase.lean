import WebRoute
import WebXslt
import L4Factoidal.XForms.Model
import L4Factoidal.XML.Parser

/-! The showcase pages, `foafnaut://showcase/NAME` (issue
https://github.com/danbri/factoidal-core/issues/1562). Owner, 2026-12-09, verbatim: "However a new
priority: I need to prepare a portfolio of what it *can* do." and "what else can we show eg
mathml, xforms, svg, xslt4, d3 style visual dashboard of our test tesults?"

The engine holds the pages (`include_str`), so every host (iOS, Android, the desktop hosts) shows
the same pages with no network and no host file list. The host only asks for the page of an
address (engine op `showcasePage`). Two pages are made by the engine when they are asked for:
`books-xslt4` is `pages/books-xslt4.xml` transformed by its XSLT 4.0 stylesheet (`WebXslt`), and
`xforms` is `pages/showcase-xforms.xml` run by the XForms 1.1 model (`L4Factoidal.XForms.Model`).

A relative link of a held page goes to the held page of that name, or to the published copy of
the pages folder (`demoPages`) when the page is not held: a relative link on a `foafnaut:` page
has no base to resolve against (`WebRoute.analyze`). -/
namespace WebShowcase
open L4Factoidal

/-- The published copy of the lab pages folder (the address that `WebShell` gives to the demo
links of the new tab page). -/
def demoPages : String := "https://danbri.github.io/factoidal/web/hub/foafnaut/pages/"

/-- The HTML pages that the engine holds, by name: the page `NAME` is `pages/NAME.html`. Each is
checked on Linux with the engine by `tools/test_showcase_pages.py` (a picture that is not one
colour, no script error). -/
def htmlPages : List (String × String) :=
  [("showcase", include_str "pages/showcase.html"),
   ("showcase-dashboard", include_str "pages/showcase-dashboard.html"),
   ("showcase-dataviz", include_str "pages/showcase-dataviz.html"),
   ("showcase-dataviz-script", include_str "pages/showcase-dataviz-script.html"),
   ("showcase-lettering", include_str "pages/showcase-lettering.html"),
   ("showcase-textpath", include_str "pages/showcase-textpath.html"),
   ("showcase-tables-svg", include_str "pages/showcase-tables-svg.html"),
   ("showcase-scripts", include_str "pages/showcase-scripts.html"),
   ("showcase-emoji", include_str "pages/showcase-emoji.html"),
   ("svg-gallery", include_str "pages/svg-gallery.html"),
   ("svg-affine", include_str "pages/svg-affine.html"),
   ("svg-text-labels", include_str "pages/svg-text-labels.html"),
   ("canvas-chart", include_str "pages/canvas-chart.html"),
   ("foaf-graph", include_str "pages/foaf-graph.html"),
   ("wordmarks", include_str "pages/wordmarks.html"),
   ("spinal-tap-sparql", include_str "pages/spinal-tap-sparql.html")]

/-- The XML page and the XSLT 4.0 stylesheet of `books-xslt4`. -/
def booksSource : String := include_str "pages/books-xslt4.xml"
def booksStyle : String := include_str "pages/books-xslt4.xsl"

/-- The XHTML + XForms 1.1 source of `xforms`. -/
def xformsSource : String := include_str "pages/showcase-xforms.xml"

/-- Every page name of the showcase. -/
def names : List String := htmlPages.map (·.1) ++ ["books-xslt4", "xforms"]

/-- The address of the showcase page `name`. -/
def url (name : String) : String := WebRoute.pageAddress ("showcase/" ++ name)

#guard url "xforms" == "foafnaut://showcase/xforms"
-- Every name is a valid address segment (the rule of app pages) and appears once.
#guard names.all WebRoute.appNameOk && names.eraseDups.length == names.length

/-- The name of the held page that a relative reference names (`NAME.html`, `NAME.xml`), if any. -/
def heldName (ref : String) : Option String :=
  let base := ((ref.splitOn "#").head!.splitOn "?").head!
  let stem := if base.endsWith ".html" then some (base.dropEnd 5).toString
    else if base.endsWith ".xml" then some (base.dropEnd 4).toString else none
  stem.bind fun s => if names.contains s then some s else none

/-- A reference that is not relative: a scheme, a fragment of the same page, or empty. -/
def absoluteRef (ref : String) : Bool :=
  ref.isEmpty || ref.startsWith "#" || ref.startsWith "//" ||
    (ref.splitOn ":").length > 1 && ((ref.splitOn ":").head!.all fun c => c.isAlphanum || c == '+' || c == '-' || c == '.')

/-- Where a reference of a held page goes. -/
def rewriteRef (ref : String) : String :=
  if absoluteRef ref then ref else
  match heldName ref with
  | some name => url name
  | none => demoPages ++ ref

#guard rewriteRef "showcase-dataviz.html" == "foafnaut://showcase/showcase-dataviz"
#guard rewriteRef "books-xslt4.xml" == "foafnaut://showcase/books-xslt4"
#guard rewriteRef "index.html" == demoPages ++ "index.html"
#guard rewriteRef "#top" == "#top" && rewriteRef "https://w3.org/" == "https://w3.org/" &&
  rewriteRef "foafnaut://newtab" == "foafnaut://newtab"

/-- The source with every `ATTR="REF"` rewritten by `rewriteRef`. -/
def rewriteAttr (attr source : String) : String :=
  let marker := attr ++ "=\""
  match source.splitOn marker with
  | [] => source
  | first :: rest => first ++ String.join (rest.map fun part =>
      match part.splitOn "\"" with
      | ref :: after => marker ++ rewriteRef ref ++ "\"" ++ "\"".intercalate after
      | [] => marker ++ part)

/-- The links (`href`) and the files (`src`) of a held page. -/
def rewriteLinks (source : String) : String := rewriteAttr " src" (rewriteAttr " href" source)

#guard rewriteLinks "<a href=\"showcase.html\">S</a> <a href=\"index.html\">I</a> <img src=\"a.png\">" ==
  "<a href=\"foafnaut://showcase/showcase\">S</a> <a href=\"" ++ demoPages ++ "index.html\">I</a> " ++
  "<img src=\"" ++ demoPages ++ "a.png\">"

/-! ## XForms -/

def escape (s : String) : String :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;"

open XForms.Engine in
/-- One table of the view model: each control with its label, value and states. -/
def controlsTable (caption : String) (controls : List Ctl) : String :=
  let row (c : Ctl) : String :=
    let state := (if c.required then ["required"] else []) ++ (if c.valid then [] else ["not valid"]) ++
      (if c.readonly then ["read-only"] else [])
    let alert := if c.valid || c.alert.isEmpty then "" else " <span class=\"bad\">" ++ escape c.alert ++ "</span>"
    "<tr" ++ (if c.valid then "" else " class=\"invalid\"") ++ "><td>" ++ escape c.label ++ "</td><td class=\"v\">" ++
      escape c.value ++ "</td><td>" ++ escape (", ".intercalate state) ++ alert ++ "</td></tr>"
  "<h2>" ++ escape caption ++ "</h2><table><tr><th>Control</th><th>Value</th><th>State</th></tr>" ++
    String.join (controls.map row) ++ "</table>"

open XForms.Engine in
/-- The steps of the page: initialise, then set three controls as a person would. -/
def xformsSteps : List (String × String × String) :=
  [("name", "Ada", "Enter a name"),
   ("qty2", "3", "Change the pens from 1 to 3"),
   ("qty3", "-1", "Enter -1 inks (the constraint says 0 or more)")]

open XForms.Engine in
/-- The XForms page: the view model after initialisation and after each step of `xformsSteps`,
as the XForms 1.1 model of the engine computes it. -/
def xformsPage : Except String String := do
  let doc ← match XML.parseXML xformsSource with
    | .ok d => pure d
    | .error e => throw s!"XForms page: {e.message} at {e.position}"
  let fm := Form.ofNode doc.root
  let (m0, out0) := step (Model.ofForm fm [] "2026-12-09T00:00:00Z" 0) .init
  let v0 ← m0.view
  let mut m := m0
  let mut out := out0
  let mut tables := controlsTable "After initialisation" v0
  for (id, value, caption) in xformsSteps do
    let some c := (← m.view).find? (·.id == id) | throw s!"XForms page: no control {id}"
    let (m', o) := step m (.setValue c.el c.iter value)
    m := m'
    out := out ++ o
    tables := tables ++ controlsTable (caption ++ " (\"" ++ value ++ "\")") (← m.view)
  let unsupported := out.filterMap fun | .unsupported w => some w | _ => none
  let fatal := out.filterMap fun | .fatal n d => some (n ++ ": " ++ d) | _ => none
  let notes := (if unsupported.isEmpty then "" else
      "<p class=\"bad\">Not supported by the engine here: " ++ escape (", ".intercalate unsupported) ++ "</p>") ++
    (if fatal.isEmpty then "" else "<p class=\"bad\">Fatal: " ++ escape ("; ".intercalate fatal) ++ "</p>")
  pure <| "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\"><meta name=\"viewport\" content=\"width=device-width\">" ++
    "<title>XForms order</title><style>body{margin:0;font-family:sans-serif;font-size:14px;line-height:20px;color:#1f2328;background:#f4f6f9}" ++
    "main{max-width:760px;margin:0 auto;padding:14px 16px 28px}h1{margin:0;font-size:24px;line-height:32px;color:#14213d}" ++
    "h2{margin:16px 0 4px;font-size:16px;line-height:22px;color:#184078}p{margin:4px 0}.note{font-size:13px;color:#5a6270}" ++
    "table{border-collapse:collapse;width:100%;background:#fff}td,th{border:1px solid #d5dae2;padding:4px 8px;text-align:left}" ++
    "th{background:#e9edf3}td.v{text-align:right;font-family:monospace}tr.invalid td{background:#fdecee}.bad{color:#a3192e}" ++
    "a{color:#1a4fa0}</style></head><body><main><p class=\"note\"><a href=\"foafnaut://newtab\">New tab</a></p>" ++
    "<h1>XForms order</h1><p class=\"note\">An XForms 1.1 form (instance data, and binds with <code>calculate</code>, " ++
    "<code>constraint</code>, <code>required</code> and <code>type</code>) run by the engine's XForms model " ++
    "(<code>L4Factoidal.XForms.Model</code>) when this page was asked for. The tables are its view model after " ++
    "each step: the line totals, the total and the shipping charge are recalculated in dependency order.</p>" ++
    "<p class=\"note\">The steps are scripted. The page is not an interactive form: the browser has no XForms " ++
    "page path yet, so a person cannot type into these controls " ++
    "(<a href=\"https://github.com/danbri/factoidal-core/issues/1562\">issue 1562</a>).</p>" ++
    notes ++ tables ++ "</main></body></html>"

/-! ## The page of an address -/

/-- The source of the showcase page at `address`, or why there is none. `foafnaut://showcase`
with no name is the showcase index (`showcase`). -/
def pageSource (address : String) : Except String String := do
  let some argument := WebRoute.pageArgument "showcase" address
    | throw "not a showcase address"
  let name := if argument.isEmpty then "showcase" else argument
  if name == "books-xslt4" then
    match WebXslt.transform booksSource booksStyle (url name) (url "books-xslt4.xsl") with
    | .ok (html, _) => pure (rewriteLinks html)
    | .error e => throw s!"books-xslt4: {e}"
  else if name == "xforms" then xformsPage
  else match htmlPages.find? (·.1 == name) with
    | some (_, source) => pure (rewriteLinks source)
    | none => throw s!"the showcase has no page {name}"

end WebShowcase
