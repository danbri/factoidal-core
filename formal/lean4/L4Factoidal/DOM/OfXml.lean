/-
L4Factoidal.DOM.OfXml — the DOM arena of a document in the XML syntax of HTML
(HTML §14, "The XML syntax"), as a browser builds it for `application/xhtml+xml`.

The source is read by the namespace-aware XML parser (`XML.parseNamespaceView`:
XML 1.0 well-formedness and Namespaces in XML 1.0 well-formedness). A document
that is not namespace well-formed is refused with the parser's message, as an
XML user agent shows a parse error and no page.

Node 0 is an XML Document (`htmlDoc := false`). Elements keep their namespace
name and local name; attributes keep their namespace name (namespace declarations
are not attributes in the namespace view). A CDATA section becomes a Text node
with its character data: this arena's consumers (style sheets, layout) read the
data of Text nodes, and DOM §4.13 makes CDATASection a kind of Text. The
document type declaration is not kept.

The tree is built with an explicit work list, one loop step per node, never one
stack frame per level of nesting.
-/
import L4Factoidal.DOM.Arena
import L4Factoidal.XML.NamespaceView
import L4Factoidal.HTML.Entities
import Std.Data.HashSet

namespace L4Factoidal.DOM

open L4Factoidal.XML

private def xmlAttr (a : NamespaceAttribute) : Attr :=
  { ns := a.name.namespace_, lname := a.name.localPart, value := a.value }

/-- The DOM node of one namespace-view node, under `parent`. -/
private def xmlNode (parent : NodeId) : NamespaceNode → DOM.Node
  | .element name attrs _ =>
    { type := .element, ns := name.namespace_, lname := name.localPart,
      attrs := (attrs.map xmlAttr).toArray, parent := some parent }
  | .other (.text t) | .other (.cdata t) => { type := .text, data := t, parent := some parent }
  | .other (.comment c) => { type := .comment, data := c, parent := some parent }
  | .other (.pi target data) => { type := .pi, lname := target, data, parent := some parent }
  -- The namespace view gives every element as `.element`.
  | .other (.element ..) => { type := .comment, parent := some parent }

/-- Parse a document in the XML syntax of HTML into a DOM arena; node 0 is the Document.
Every node of the tree comes from at least one character of the source, so the loop
bound `src.length + 2` is never reached by a parsed tree. -/
def parseXmlDocumentWith (resolve : Resolver) (src : String) : Except String Dom := do
  let root ← parseNamespaceViewWith resolve src
  let mut d : Dom := { nodes := #[{ type := .document, htmlDoc := false }] }
  let mut work : List (NodeId × NamespaceNode) := [(0, root)]
  for _ in [0:src.length + 2] do
    match work with
    | [] => return d
    | (parent, node) :: rest =>
      let (d1, id) := d.push (xmlNode parent node)
      d := d1.setNode parent fun p => { p with kids := p.kids.push id }
      work := match node with
        | .element _ _ kids => kids.map (id, ·) ++ rest
        | .other _ => rest
  throw "XHTML: the tree has more nodes than its source has characters"

/-- `parseXmlDocumentWith` reading no external entity. -/
def parseXmlDocument (src : String) : Except String Dom := parseXmlDocumentWith (fun _ => none) src

/-! ## The XHTML DTDs (HTML §14.2, "Parsing XHTML documents")

"If the document has a DOCTYPE with one of the following public identifiers", the XML parser
reads, in place of the external subset the DOCTYPE names, a DTD that declares the named
character references of HTML (§13.5), each as its characters. No external resource is read:
`xhtmlEntityResolver` answers only the system identifier of such a DOCTYPE, with
`xhtmlEntityDtd`, made from the same table as the HTML tokenizer's (`HTML.namedRef?`). The
WAPFORUM XHTML Mobile 1.1 and 1.2 identifiers are in WPT's list as well as 1.0. -/

/-- The public identifiers. -/
def xhtmlPublicIds : List String :=
  ["-//W3C//DTD XHTML 1.0 Transitional//EN", "-//W3C//DTD XHTML 1.1//EN", "-//W3C//DTD XHTML 1.0 Strict//EN",
   "-//W3C//DTD XHTML 1.0 Frameset//EN", "-//W3C//DTD XHTML Basic 1.0//EN",
   "-//W3C//DTD XHTML 1.1 plus MathML 2.0//EN", "-//W3C//DTD XHTML 1.1 plus MathML 2.0 plus SVG 1.1//EN",
   "-//W3C//DTD MathML 2.0//EN", "-//WAPFORUM//DTD XHTML Mobile 1.0//EN",
   "-//WAPFORUM//DTD XHTML Mobile 1.1//EN", "-//WAPFORUM//DTD XHTML Mobile 1.2//EN"]

/-- The part of that DTD a document uses: `<!ENTITY name "&#N;…">` for each distinct name
that `src` writes as `&name;` and that the table has (`HTML.namedRef?`). A declaration the
document does not reference changes nothing, so this reads the same as the whole table, and
its cost follows the document, not the table's 2,125 names. -/
def xhtmlEntityDtd (src : String) : String :=
  let names := ((src.splitOn "&").drop 1).filterMap fun part =>
    match part.splitOn ";" with
    | name :: _ :: _ => if name.isEmpty || name.length > 40 then none else some name
    | _ => none
  let (_, out) := names.foldl (fun (seen, acc) name =>
    -- The five predefined entities are the XML parser's own (XML 1.0 §4.6).
    if seen.contains name || ["amp", "lt", "gt", "quot", "apos"].contains name then (seen, acc) else
    match HTML.namedRef? name with
    | some chars =>
      (seen.insert name, acc ++ "<!ENTITY " ++ name ++ " \"" ++ chars.foldl (fun r c => r ++ "&#" ++ toString c.toNat ++ ";") "" ++ "\">\n")
    | none => (seen.insert name, acc)) (({} : Std.HashSet String), "")
  out

/-- A quoted literal after optional white space: its text and the rest. -/
private def quotedLit? (s : String) : Option (String × String) :=
  let t := s.trimAsciiStart.toString
  match t.front with
  | '"' | '\'' =>
    let q := t.front
    let body := (t.drop 1).toString
    match body.splitOn (String.singleton q) with
    | lit :: _ :: _ => some (lit, (body.drop (lit.length + 1)).toString)
    | _ => none
  | _ => none

/-- The public and system identifiers of the first DOCTYPE of `src`, when it has `PUBLIC`. -/
def doctypeIds? (src : String) : Option (String × String) := do
  let after ← (src.splitOn "<!DOCTYPE")[1]?
  let t := after.trimAsciiStart.toString
  let afterName := (t.dropWhile (fun c => !c.isWhitespace && c != '>' && c != '[')).toString.trimAsciiStart.toString
  if !afterName.startsWith "PUBLIC" then none
  let (pub, rest) ← quotedLit? (afterName.drop 6).toString
  let (sys, _) ← quotedLit? rest
  pure (pub, sys)

/-- The resolver of a document in the XML syntax of HTML: `xhtmlEntityDtd` for the system
identifier of a DOCTYPE with one of `xhtmlPublicIds`, nothing else. -/
def xhtmlEntityResolver (src : String) : Resolver :=
  match doctypeIds? src with
  | some (pub, sys) => if xhtmlPublicIds.contains pub then fun s => if s == sys then some (xhtmlEntityDtd src) else none
                       else fun _ => none
  | none => fun _ => none

#guard doctypeIds? "<!DOCTYPE html PUBLIC \"-//W3C//DTD MathML 2.0//EN\" \"foo\"><html/>" == some ("-//W3C//DTD MathML 2.0//EN", "foo")
#guard doctypeIds? "<!DOCTYPE html><html/>" == none
#guard xhtmlEntityDtd "a &nbsp; &amp; &nbsp; &bogus; &NotEqualTilde; b" == "<!ENTITY nbsp \"&#160;\">\n<!ENTITY NotEqualTilde \"&#8770;&#824;\">\n"

/-- A URL whose path ends in `.xht` or `.xhtml` (any case): the file name extensions
that the `application/xhtml+xml` registration lists (RFC 3236 §2). -/
def isXhtmlPath (url : String) : Bool :=
  let path := ((url.splitOn "#").headD "").splitOn "?" |>.headD ""
  let lower := path.toLower
  lower.endsWith ".xht" || lower.endsWith ".xhtml"

end L4Factoidal.DOM
