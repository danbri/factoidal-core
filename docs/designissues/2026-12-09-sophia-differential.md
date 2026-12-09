# Sophia as a differential test oracle (2026-12-09)

Issue: https://github.com/danbri/factoidal-core/issues/1563 (Sophia as a differential test oracle).
Owner, 2026-12-09, verbatim: "Ok run it as a differential test oracle for any standards
implemented in both Sophia and Factoidal".

Sophia (https://github.com/pchampin/sophia_rs, Rust, version 0.10.0) is a test oracle only. No
Factoidal artifact links it (CLAUDE.md, "Independent Ethereum implementation", test-oracle rule).
Its crates and versions are in `docs/designissues/2026-11-27-external-code-exposure.md`, section
"Test oracles".

## Command

```bash
tools/sophia-differential.sh     # exit 0: no new "only Factoidal wrong" case
```

It builds `tools/differential/sophia` (`cargo build --release --locked`), runs Sophia on every
test, runs the Lean engine on the same files, joins, classifies, and compares the "only Factoidal
wrong" cases with `tools/differential/sophia/expected-lean-failures.json`. Exit 1 for a new case,
or for a listed case that no longer fails (STALE). Exit 2 for a join or environment error.

## Method

For each test, three outcomes are joined on the same manifest, the same `mf:name` (and its
occurrence number, below) and the same action file:

1. Expected: from the W3C manifest. Negative tests: rejected. Eval and C14N tests: the result file.
   Positive syntax tests: parsed.
2. Lean: `l4factoidal parse --format F --base B --out nquads` on the action file (F is `nt12`,
   `nq12`, `ttl12` or `trig12` for an RDF 1.2 manifest, so the CLI reads in RDF 1.2 mode), or
   `l4factoidal canonicalize` for RDFC-1.0. Beside it, the verdict of `l4w3c` on the same name.
   A difference between the two Lean paths is reported as `lean-paths-disagree`.
3. Sophia: `tools/differential/sophia` reads the manifest with Sophia's Turtle parser and runs the
   Sophia parser (version 1.1 or 1.2 from the manifest path), its RDFC-1.0 writer (C14N tests), or
   `rdfc10::normalize` / `relabel` (RDFC-1.0 tests, SHA-384 where the manifest says so).

Join rules (iron rule 14, differential joins):

- The two manifest readers (Sophia's and `l4w3c`'s) must give the same multiset of names per
  manifest; otherwise the run stops (exit 2).
- Six W3C manifests give two entries the same `mf:name` (listed in each run's output; for example
  `turtle-syntax-bad-num-05` in `rdf11/rdf-turtle`). Both readers list entries in `mf:entries`
  order, so the k-th entry of a name joins the k-th entry on the other side.
- Each engine's output is compared with the expected file by the same comparator, not by the
  engine's own harness.

Graph comparators. Two that share no code: Sophia's isomorphism check (`sophia-oracle iso`), and
string equality of the RDFC-1.0 canonical N-Quads that the Lean CLI writes. RDFC-1.0 has no rule
for triple terms (https://github.com/danbri/factoidal/issues/957), so for pairs with RDF 1.2
terms the second comparator is a small search for a blank node bijection in
`tools/sophia-differential.py` (`python_iso`, over the Lean CLI's N-Quads). The run stops when the
two comparators disagree. They did not disagree on any of the 1,158 comparisons of the run of
2026-12-09 (978 with the RDFC-1.0 form, 180 with `python_iso`; the self-test included).

C14N tests (RDF 1.2 canonical N-Triples and N-Quads): an output passes when it is isomorphic to the
expected file and its sorted lines equal the expected lines after every blank node label is erased.
Line order is not compared. Sophia's answer comes from its RDFC-1.0 writer, because its streaming
writers do not claim the canonical form.

Mutation self-test (every run, before classification): a graph against a different graph, a graph
with one quad removed, a rejection for an eval test, a parse for a negative test, extra white space
in a C14N line, and a wrong RDFC-1.0 label must each be judged wrong. The run stops if one is not.

Classes: agree; only Factoidal wrong; only Sophia wrong; both wrong the same way; both wrong
differently. Tests for which Sophia gives no answer (entailment tests; C14N tests with triple
terms, which its RDFC-1.0 writer refuses) are counted apart as `sophia-no-answer`.

## Results, 2026-12-09

Lean engine: build of core commit `3aa59bc865d6155162b25591d220e653e3ada7d6` (release
`build-3aa59bc865d6-linux-x86_64` of danbri/factoidal-builds, sha256 checked against its
`build-info.json`). Sophia 0.10.0. Fixtures: `third_party/testing/w3c` and
`third_party/testing/rdf-canon` at the submodule commits of core `main` on that day.

Total: 1,398 agree, 1 only Factoidal wrong, 8 only Sophia wrong, 0 both wrong the same way,
0 both wrong differently (out of 1,407 joined); 85 with no Sophia answer (out of 1,492 tests).

| suite | agree | only Factoidal wrong | only Sophia wrong | both same | both different | no Sophia answer | total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| rdf-canon (RDFC-1.0) | 85 | 1 | 0 | 0 | 0 | 0 | 86 |
| rdf11/rdf-mt | 0 | 0 | 0 | 0 | 0 | 48 | 48 |
| rdf11/rdf-n-quads | 87 | 0 | 0 | 0 | 0 | 0 | 87 |
| rdf11/rdf-n-triples | 70 | 0 | 0 | 0 | 0 | 0 | 70 |
| rdf11/rdf-trig | 357 | 0 | 0 | 0 | 0 | 0 | 357 |
| rdf11/rdf-turtle | 313 | 0 | 0 | 0 | 0 | 0 | 313 |
| rdf11/rdf-xml | 164 | 0 | 2 | 0 | 0 | 0 | 166 |
| rdf12/rdf-n-quads/c14n | 35 | 0 | 2 | 0 | 0 | 4 | 41 |
| rdf12/rdf-n-quads/syntax | 27 | 0 | 0 | 0 | 0 | 0 | 27 |
| rdf12/rdf-n-triples/c14n | 35 | 0 | 2 | 0 | 0 | 4 | 41 |
| rdf12/rdf-n-triples/syntax | 29 | 0 | 0 | 0 | 0 | 0 | 29 |
| rdf12/rdf-semantics | 0 | 0 | 0 | 0 | 0 | 29 | 29 |
| rdf12/rdf-trig/eval | 26 | 0 | 0 | 0 | 0 | 0 | 26 |
| rdf12/rdf-trig/syntax | 35 | 0 | 0 | 0 | 0 | 0 | 35 |
| rdf12/rdf-turtle/eval | 32 | 0 | 0 | 0 | 0 | 0 | 32 |
| rdf12/rdf-turtle/syntax | 74 | 0 | 0 | 0 | 0 | 0 | 74 |
| rdf12/rdf-xml/eval | 29 | 0 | 2 | 0 | 0 | 0 | 31 |

For comparison, `l4w3c` alone on the same build: RDF 1.1 manifest 1,041 pass, 0 fail (out of
1,041); RDF 1.2 manifest 1,358 pass, 0 fail (out of 1,358, which includes the RDF 1.1 syntax
manifests again); rdf-canon 86 pass, 0 fail (out of 86).

### Only Factoidal wrong (1)

`rdf-canon` `test074c`, "poison - Clique Graph (negative test)". `l4w3c` passes it with its own
budget of 1,000 Hash N-Degree Quads calls (`Harness/Run.lean`, `negativeBudget`). The shipped path
(`l4factoidal canonicalize`, the wasm op, npm) uses `defaultHndqBudget` = 1,000,000; it runs 25 s
and writes 101 quads. Sophia refuses at once ("Too many permutations (9 nodes, limit set to 6)").
Issue: https://github.com/danbri/factoidal-core/issues/1565 (the shipped canonicaliser does not
stop on the poison graph). Expected failure: `tools/differential/sophia/expected-lean-failures.json`.
This is also the one `lean-paths-disagree` case: the W3C score measured a harness setting, not the
product. Only the join of the CLI outcome with the expected outcome made it visible.

Fixed the same day. Owner, 2026-12-09, on issue 1565: "Low default limit". The shipped surfaces
now stop after `Canonical.shippedHndqLimit` = 1,000 calls (CLI, wasm ops `canonicalizeToNQuads`,
`datasetCanonicalize`, `datasetCanonicalHash`, npm `canonicalize`, `canonicalHash`,
`canonicalizeNQuads`), with an error that names the limit; the npm option `maxHndqCalls`, the CLI
option `--max-hndq-calls N` and an optional last op argument raise it. The W3C harness reads the
same constant. Why 1,000: the largest count among the 708 N-Quads and N-Triples files with a
blank node under `third_party/testing` is 468 (rdf-canon `test044` to `test046`); a 6-node clique
needs more than 1,000. Measured with a build of the fix: the CLI refuses `test074` in 0.28 s
(before: 25 s and an answer); rdf-canon in `l4w3c` 86 pass, 0 fail (out of 86) before and after;
the differential 1,399 agree, 0 only Factoidal wrong, 8 only Sophia wrong (out of 1,407 joined).
The expected-failure entry is removed. Until danbri/factoidal-builds publishes a release built
from the fix, a run against the fetched release reports this test as a NEW case; run with
`SOPHIA_DIFF_LEAN_BIN=formal/lean4/.lake/build/bin` after a local build.

### Only Sophia wrong (8): third-party defects, recorded here, not reported upstream

CLAUDE.md, "Never report upstream" (owner, 2026-11-25). The owner decides whether any goes further.

1. `oxrdfxml` 0.2.5 (the RDF/XML parser that `sophia_xml` 0.10.0 calls), 4 tests: `xml-canon-test001`,
   `xml-canon-test002` (RDF 1.1) and `rdf12-xml-an-13`, `rdf12-xml-an-14` (RDF 1.2). In an
   `rdf:parseType="Literal"` value it copies every in-scope namespace declaration onto the element,
   used or not. Expected `"<br></br>"^^rdf:XMLLiteral`; Sophia gives
   `"<br xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" xmlns:eg=\"http://example.org/\"></br>"`.
   The expected values are the exclusive XML canonical form, which does not output namespace
   declarations that the element does not use.
2. `sophia_c14n` 0.10.0, RDFC-1.0 writer, 4 tests: `C14N literal_needing_uchar_escaping-01` and
   `-02`, in N-Triples and in N-Quads. It writes U+FFFE and U+FFFF as raw characters; the RDF 1.2
   canonical form in these tests escapes them as `￾` and `￿`. The tests are
   `rdft:Proposed`, not approved, and the writer may follow the RDF 1.1 canonical form; the record
   is a difference in RDF 1.2 canonical form, not a claim that RDFC-1.0 output is wrong.
3. From the first check of the issue (not a test result): `sophia_api` 0.10.0 `src/serializer.rs`
   calls `std::str::from_utf8_unchecked` in a default method of a trait that is not `unsafe`; the
   soundness depends on each implementer writing UTF-8.

### No Sophia answer (85)

48 RDF 1.1 entailment tests (`rdf-mt`) and 29 RDF 1.2 Semantics tests: Sophia's `reasoner` feature
is not built and has no W3C entailment runner here. 8 C14N tests with triple terms
(`triple-term-01` to `-04`, N-Triples and N-Quads; `triple-term-03` is listed twice in the N-Quads
manifest): Sophia's RDFC-1.0 writer refuses triple terms, as RDFC-1.0 does not define them. The
Lean side of those 8 still runs and is checked against `l4w3c`.

## Notes on the Lean CLI found on the way

- `l4factoidal parse --format nquads` reads RDF 1.1 N-Quads: a triple term gives "invalid character
  in IRIREF". The RDF 1.2 reader is the format name `nq12` (likewise `nt12`, `ttl12`, `trig12`;
  `Wasm/Ops/Parse.lean`, `resolveModeAndTag`). The CLI help does not list these names.
- `l4factoidal canonicalize --format nq12` refuses a dataset with an RDF 1.2 term with the message
  of https://github.com/danbri/factoidal/issues/957, as intended.

## Not yet in the join

Order, not scope (`skills/scope-and-sequencing`):

- JSON-LD 1.1 toRdf: `sophia_jsonld` 0.10.0 (over `json-ld` 0.15.1) against `l4factoidal parse
  --format jsonld`; needs the per-test options of the JSON-LD manifests (base, processingMode,
  `rdfDirection`, `produceGeneralizedRdf`) and the offline context loader.
- SPARQL 1.1 query: `sophia_sparql` 0.10.0 exists; its coverage of the W3C suite is not measured.
- IRI resolution and BCP 47: no W3C suite on disk; a differential over generated inputs would be
  new work.
