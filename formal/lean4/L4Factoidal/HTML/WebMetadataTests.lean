import L4Factoidal.HTML.WebMetadata

namespace L4Factoidal.HTML.WebMetadata

open L4Factoidal.RDF

private def fixture := (parseHtml
  ("<base href='/catalog/'><title>Shop</title>" ++
   "<meta NAME='DC.title' content='Bread &amp; Butter'>" ++
   "<meta name='description' content='One'><meta name='description' content='Two'>" ++
   "<meta name='occupied' property='og:title' content='Handled by RDFa'>" ++
   "<template><meta name='hidden' content='not in the document'></template>" ++
   "<p><b>Broken<p>Recovered<script type='Application/LD+JSON; charset=utf-8'>{bad</script>" ++
   "<script type='application/ld+json'>{\"@context\":\"https://schema.org\"," ++
   "\"@id\":\"bread\",\"name\":\"Bread &amp; Butter\"}</script>")).children

private def found := collect 256 fixture
#guard found.base == some "/catalog/"
#guard found.scripts.length == 2
#guard found.legacy == [("dc.title", "Bread & Butter"), ("description", "One"),
  ("description", "Two")]
#guard !found.truncated
#guard (collect 1 fixture).truncated
#guard (legacyGraph "https://example.org/shop" found).map (·.p.val) ==
  ["http://purl.org/dc/elements/1.1/title", "urn:factoidal:html-meta:description",
   "urn:factoidal:html-meta:description"]

private def snapshot := "{\"@context\":{\"@vocab\":\"http://schema.org/\"}}"
private def loader := schemaOrgLoader snapshot L4Factoidal.JSONLD.Loader.none

#guard loader "http://schema.org" == some snapshot
#guard loader "http://schema.org/" == some snapshot
#guard loader "https://schema.org" == some snapshot
#guard loader "https://schema.org/" == some snapshot
#guard loader "https://schema.org.example/" == none

#guard match jsonLdResults loader "https://example.org/shop" found with
  | [.error _, .ok dataset] =>
    match dataset.default with
    | [⟨.iri subject, predicate, .literal object⟩] =>
      subject.val == "https://example.org/catalog/bread" &&
      predicate.val == "https://schema.org/name" &&
      object.val.lexicalForm == "Bread &amp; Butter"
    | _ => false
  | _ => false

#guard match jsonLdResult loader "https://example.org/"
    "{\"@id\":\"http://schema.org/example\",\"http://schema.org/name\":\"A\",\"https://schema.org/name\":[\"A\",\"B\"]}" with
  | .ok dataset => dataset.default.length == 2 && dataset.default.all fun triple =>
    match triple.s with
    | .iri iri => iri.val == "https://schema.org/example" &&
      triple.p.val == "https://schema.org/name"
    | .bnode _ => false
  | .error _ => false

end L4Factoidal.HTML.WebMetadata
