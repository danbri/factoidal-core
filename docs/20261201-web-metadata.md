# Web metadata extraction

Foafnaut will offer opt-in structured metadata extraction for a committed
page, with a separate opt-in chime and one console summary. The HTML input
is the recovered Lean tree. Standalone JSON-LD uses the same JSON-LD reader.
The parsers return RDF to the caller and work independently of the browser.

## First change

- Discover JSON-LD data blocks and legacy meta name/content pairs in the
  recovered tree. Skip inert template contents. Keep successful blocks even
  when other blocks fail. The tree walk has a fuel limit.
- Allow the four Schema.org context URL spellings to load the pinned local
  release. Preserve unrecognised context failures. This loader takes the
  publisher's bytes from its caller and has no I/O.
- Rewrite Schema.org HTTP IRIs in the emitted triples to HTTPS. This covers
  subjects, predicates, IRI objects, literal datatypes and embedded triple
  terms. The rewrite is an extraction policy. The underlying RDF readers
  preserve the source IRIs. The policy leaves dataset graph names alone.
- Treat legacy name/content pairs as document metadata. Map recognised
  Dublin Core and Open Graph names to their vocabularies. Preserve other
  names as percent-encoded Factoidal predicates. Metadata already carrying
  a property or itemprop is for the corresponding standards extractor.
  Leave http-equiv declarations to the HTML processor.

## Work before browser integration

- Implement the RDFa and Microdata algorithms from the existing
  [design](designissues/2026-10-28-rdfa-and-microdata.md). Share the resolved
  document base where the host language rules permit. Keep RDFa initial
  contexts and the Microdata vocabulary registry local.
- Test RDFa scoped prefixes, vocabulary inheritance, language and relative
  IRIs, and Microdata itemref with missing targets, duplicate IDs, cycles
  and nested items. Run the RDFa and W3C Microdata-to-RDF suites.
- Wire the cache into browser packaging. Exercise size limits on raw input,
  metadata bytes, graph output, and all reference walks. Keep partial
  outcomes visible. Avoid parsing or scanning when extraction is disabled.
- Add settings, console counts per format, and one chime after a non-empty
  result. Retain conflicting values and keep blank nodes scoped to their
  source. Run native tests and the repository merge gates.
