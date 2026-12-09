# Sophia as a differential test oracle

Issue: https://github.com/danbri/factoidal-core/issues/1563 (Sophia as a differential test oracle).
Owner, 2026-12-09, verbatim: "Ok run it as a differential test oracle for any standards
implemented in both Sophia and Factoidal".

This directory is a test tool. No Factoidal artifact links it or calls it (CLAUDE.md,
"Independent Ethereum implementation": another implementation may be a test oracle, never the
run-time path). Its external code is listed in
`docs/designissues/2026-11-27-external-code-exposure.md`, section "Test oracles".

Pins: `sophia` and every `sophia_*` crate at `=0.10.0`; all 132 packages are locked in
`Cargo.lock`. Build with `cargo build --release --locked`.

## Inventory: standards in both, 2026-12-09

| Standard | Sophia 0.10.0 crate | Lean engine | W3C suite on disk | In the join |
| --- | --- | --- | --- | --- |
| N-Triples 1.1 and 1.2 | `sophia_turtle` (`nt`) | yes | `third_party/testing/w3c/rdf/rdf1{1,2}/rdf-n-triples` | yes |
| N-Quads 1.1 and 1.2 | `sophia_turtle` (`nq`) | yes | `.../rdf-n-quads` | yes |
| Turtle 1.1 and 1.2 | `sophia_turtle` (`turtle`) | yes | `.../rdf-turtle` | yes |
| TriG 1.1 and 1.2 | `sophia_turtle` (`trig`) | yes | `.../rdf-trig` | yes |
| RDF/XML 1.1 and 1.2 | `sophia_xml`, which calls `oxrdfxml` 0.2.5 (Oxigraph's parser) | yes | `.../rdf-xml` | yes |
| RDF 1.2 canonical N-Triples and N-Quads | `sophia_turtle` serialisers (no claim of canonical form) | yes | `.../rdf12/rdf-n-{triples,quads}/c14n` | yes |
| RDFC-1.0 | `sophia_c14n` (`rdfc10`) | yes | `third_party/testing/rdf-canon/tests` | yes |
| Graph isomorphism | `sophia_isomorphism` | yes | no suite of its own | used as one of the two graph comparators |
| JSON-LD 1.1 toRdf | `sophia_jsonld`, which calls `json-ld` 0.15.1 | yes | `third_party/testing/json-ld` | not yet |
| SPARQL 1.1 query | `sophia_sparql` 0.10.0 | yes | `third_party/testing/w3c/sparql` | not yet |
| RDF 1.1 / 1.2 Semantics (entailment) | `sophia` feature `reasoner` (not checked) | yes | `.../rdf-mt`, `.../rdf12/rdf-semantics` | no: counted as `lean-only` |
| IRI resolution (RFC 3986/3987) | `sophia_iri` (over `oxiri` 0.2.11) | yes | no W3C suite | no |
| BCP 47 language tags | `sophia_bcp47` | yes | no W3C suite | no |

## Commands

```bash
tools/ensure-test-env.sh            # the W3C fixtures
tools/sophia-differential.py        # build, run Sophia, run Lean, join, gate
```

The join, its classes, the comparators and the expected-failure list
(`expected-lean-failures.json`) are described in `tools/sophia-differential.py` and in
`docs/designissues/2026-12-09-sophia-differential.md`.
