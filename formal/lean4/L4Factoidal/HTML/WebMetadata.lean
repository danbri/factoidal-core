import L4Factoidal.HTML.TreeBuilder
import L4Factoidal.RDF.WebMetadata
import L4Factoidal.JSONLD.ToRdf
import L4Factoidal.Syntax.IriResolve

namespace L4Factoidal.HTML.WebMetadata

open L4Factoidal.RDF

private def attr (attrs : List (String × String)) (name : String) : Option String :=
  (attrs.find? (fun entry => entry.1 == name)).map Prod.snd

private def jsonLdMediaType (value : String) : Bool :=
  match value.splitOn ";" with
  | first :: _ => first.trimAscii.toString.toLower == "application/ld+json"
  | [] => false

structure Markup where
  base : Option String := none
  scripts : List String := []
  legacy : List (String × String) := []
  truncated : Bool := false

private def scriptText (children : List HNode) : String :=
  String.join (children.filterMap fun
    | .text text => some text
    | _ => none)

private def scan : Nat → List (List HNode) → Markup → Markup
  | _, [], found => found
  | 0, _ :: _, found => { found with truncated := true }
  | fuel + 1, [] :: rest, found => scan fuel rest found
  | fuel + 1, (node :: siblings) :: rest, found =>
    match node with
    | .element .html "template" _ _ => scan fuel (siblings :: rest) found
    | .element .html "script" attrs children =>
      let next :=
        if (attr attrs "type").any jsonLdMediaType then
          { found with scripts := scriptText children :: found.scripts }
        else found
      scan fuel (siblings :: rest) next
    | .element .html "base" attrs _ =>
      let next := { found with base := found.base.orElse (fun _ => attr attrs "href") }
      scan fuel (siblings :: rest) next
    | .element .html "meta" attrs _ =>
      let next := match attr attrs "name", attr attrs "content", attr attrs "property",
          attr attrs "itemprop" with
        | some name, some content, none, none =>
          let key := name.trimAscii.toString.toLower
          if key.isEmpty then found else { found with legacy := (key, content) :: found.legacy }
        | _, _, _, _ => found
      scan fuel (siblings :: rest) next
    | .element _ _ _ children => scan fuel (children :: siblings :: rest) found
    | _ => scan fuel (siblings :: rest) found

/-- Read the existing HTML tree, with an explicit work budget for its walk.
Partial results are retained even if the limit is reached. -/
def collect (fuel : Nat) (children : List HNode) : Markup :=
  let found := scan fuel [children] {}
  { found with scripts := found.scripts.reverse, legacy := found.legacy.reverse }

theorem collect_no_fuel (children : List HNode) :
    (collect 0 children).scripts = [] ∧ (collect 0 children).legacy = [] := by
  exact ⟨rfl, rfl⟩

private def metadataKey (key : String) : String :=
  key.toUTF8.foldl (fun out byte =>
    let c := Char.ofNat byte.toNat
    if c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '~' then out.push c
    else out ++ "%" ++ String.ofList
      [("0123456789ABCDEF".toList)[byte.toNat / 16]!,
       ("0123456789ABCDEF".toList)[byte.toNat % 16]!]) ""

private def legacyPredicate (key : String) : String :=
  let dcTerms := ["contributor", "coverage", "creator", "date", "description",
    "format", "identifier", "language", "publisher", "relation", "rights",
    "source", "subject", "title", "type"]
  let dcName := (key.drop 3).toString
  if key.startsWith "dc." && dcTerms.contains dcName then
    "http://purl.org/dc/elements/1.1/" ++ dcName
  else if ["og:title", "og:type", "og:image", "og:url",
      "og:description", "og:locale", "og:site_name"].contains key then
    "https://ogp.me/ns#" ++ (key.drop 3).toString
  else "urn:factoidal:html-meta:" ++ metadataKey key

/-- Treat otherwise unclaimed name/content pairs as document annotations.
They are tagged by the caller as legacy HTML metadata, rather than RDFa. -/
def legacyGraph (documentUrl : String) (markup : Markup) : Graph :=
  if documentIri : isIri documentUrl then
    markup.legacy.filterMap fun (name, content) =>
      let predicate := legacyPredicate name
      if predicateIri : isIri predicate then
        some ⟨.iri ⟨documentUrl, documentIri⟩, ⟨predicate, predicateIri⟩,
          .literal (Literal.string content)⟩
      else none
  else []

/-- Only the four approved Schema.org context URLs alias the supplied local
release snapshot. Unrecognised URLs fall through to the caller's loader. -/
def schemaOrgLoader (body : String) (other : L4Factoidal.JSONLD.Loader) :
    L4Factoidal.JSONLD.Loader :=
  fun url =>
    if url == "http://schema.org" || url == "http://schema.org/" ||
       url == "https://schema.org" || url == "https://schema.org/" then
      some body
    else other url

/-- JSON-LD extraction for one input, either a standalone document or the
contents of one script. The source bytes are preserved. -/
def jsonLdResult (loader : L4Factoidal.JSONLD.Loader) (base script : String) :=
  (L4Factoidal.JSONLD.parseJsonLd loader script (some base) none none none).map fun dataset =>
    { dataset with
      default := RDF.WebMetadata.schemaGraph dataset.default
      named := dataset.named.map fun (graph : NamedGraph) =>
        { graph with graph := RDF.WebMetadata.schemaGraph graph.graph } }

/-- One result per script. A parse failure is local to that script.
Blank nodes remain scoped to each result. -/
def jsonLdResults (loader : L4Factoidal.JSONLD.Loader) (documentUrl : String)
    (markup : Markup) :=
  let base := markup.base.map (L4Factoidal.Syntax.resolveIri documentUrl)
  markup.scripts.map (jsonLdResult loader (base.getD documentUrl))

#print axioms collect_no_fuel

end L4Factoidal.HTML.WebMetadata
