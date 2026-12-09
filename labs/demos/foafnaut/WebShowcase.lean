import WebRoute
import WebXslt
import L4Factoidal.XML.Parser

/-! The showcase pages, `foafnaut://showcase/NAME` (issue
https://github.com/danbri/factoidal-core/issues/1562). Owner, 2026-12-09, verbatim: "However a new
priority: I need to prepare a portfolio of what it *can* do." and "what else can we show eg
mathml, xforms, svg, xslt4, d3 style visual dashboard of our test tesults?"

The engine holds the pages (`include_str`), so every host (iOS, Android, the desktop hosts) shows
the same pages with no network and no host file list. The host only asks for the page of an
address (engine op `showcasePage`). One page is made by the engine when it is asked for:
`books-xslt4` is `pages/books-xslt4.xml` transformed by its XSLT 4.0 stylesheet (`WebXslt`).
An XForms page (the XForms 1.1 model run on `pages/showcase-xforms.xml`) is on branch
`wip/1562-xforms`: it adds 529,816 B to the Linux native engine (measured 2026-12-09), and waits
for a decision on the size budget of issue https://github.com/danbri/factoidal-core/issues/551.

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

/-- Every page name of the showcase. -/
def names : List String := htmlPages.map (·.1) ++ ["books-xslt4"]

/-- The address of the showcase page `name`. -/
def url (name : String) : String := WebRoute.pageAddress ("showcase/" ++ name)

#guard url "books-xslt4" == "foafnaut://showcase/books-xslt4"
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
  else match htmlPages.find? (·.1 == name) with
    | some (_, source) => pure (rewriteLinks source)
    | none => throw s!"the showcase has no page {name}"

end WebShowcase
