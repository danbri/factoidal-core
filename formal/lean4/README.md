# L4Factoidal — the Factoidal RDF/SPARQL core, in Lean 4

A Lean 4 formalisation of the RDF 1.1/1.2 data model and the SPARQL
1.1 algebra core, ported from this repository's F\* development
(`formal/fstar/`). The design goal, in one line: **readable by the
people who wrote the specs**. Every definition cites the W3C
document and section it implements, files read top-to-bottom as
concept walks, and the proofs are ordinary tactic scripts a reviewer
can step through — no SMT solver in the loop.

`factoidal-core` is Factoidal's new home. Lean 4 is also the implementation
target, not only a reviewable specification. Shardborough's block formats,
paged dictionaries and native disk lifecycle targets are integrated here.
See the [runtime record](../../docs/20261010-shardborough-native-runtime.md)
for validation, source provenance and remaining work.
Suite counts below record earlier runs, not a fresh run of this checkout.

## Reading the specifications

Use [L4Factoidal.Spec](L4Factoidal/Spec.lean) for the independent
definitions, or [L4Factoidal.OWL.Spec](L4Factoidal/OWL/Spec.lean) for
OWL alone. The [review guide](../../docs/20261213-specification-boundary.md)
lists the covered clauses, implementation boundaries and refinement
theorems. The whole library also includes parsers, evaluators and tests.

For OWL 2 RDF-Based Semantics, start with the
[interpretation and entailment definitions](L4Factoidal/OWL/RdfBased/Rdf2004.lean)
and the [semantic tables](L4Factoidal/OWL/RdfBased/SemanticTables.lean).
Graphs here are predicates on RDF 2004 triples. The
[informative comprehension conditions](../../docs/20261222-owl-comprehension-scope.md)
are separate hypotheses. The [cardinality examples](../../docs/20261223-owl-unit-models.md)
trace one law through a concrete interpretation, a finite checker and
its soundness proof. The [compatibility review](../../docs/20261222-owl-compatibility.md)
reports the catalogue results for each semantics and input path.

For [OWL 2 Direct Semantics](../../docs/20261214-owl-direct-semantics.md),
start with [OWL.DirectSemantics](L4Factoidal/OWL/DirectSemantics.lean)
and the namespace `L4Factoidal.OWL.DS`. The smaller `Direct` namespace
is the named object fragment used by the certificate checker.
`OWL.StructuralCheck` is a separate implementation with soundness proofs.
See [key semantics by edition](../../docs/20261222-owl-key-editions.md)
for consistency equivalence and entailment counterexamples. For a
[checked witness](../../docs/20261222-owl-direct-witnesses.md), start
with `DS.AssignmentCover` and `DS.not_entails_of_cover`. The implementation
`Mapping.Resolve.Verified.check` combines family checks with bounded
search. It is separate from the definition of entailment and the public
atomic API.
For [OWL 2 datatype semantics](../../docs/20261214-owl-datatype-semantics.md),
start with `DS.Numeric`, `DS.Strings` and `DS.Primitive`.
`OWL.NumericReader` and `OWL.DatatypeCheck` are separate clients.
For [float and double](../../docs/20261214-owl-floating-semantics.md),
start with `DS.Floating` for XSD value spaces, identity, facets and
rounding options. `OWL.FloatingReader` supplies a separate budgeted reader.
For [time instants](../../docs/20261214-owl-time-semantics.md),
`DS.Time` separates identity from timeline comparisons and defines
minimum and full support. `OWL.TimeCheck` is a client.
See the [OWL 2 structural results](../../docs/20261214-owl-structural-results.md)
for pattern semantics, evidence assumptions and the two separate OWL
test populations. `DS.Pattern` specifies languages. `OWL.PatternReader`
and `OWL.PatternCheck` implement a finite fragment.
For [OWL 2 DL structural conditions](../../docs/20261214-owl-dl-conditions.md),
start with `Struct.DL.Family.Conditions` in
[OWL.DLImports](L4Factoidal/OWL/DLImports.lean). The RDF classifier
in `OWL.SyntaxDL` has separate implementation and mapping obligations.
For the [OWL 2 RDF mapping](../../docs/20261214-owl-rdf-mapping.md),
start with `Mapping.Maps` in
[OWL.MappingSpec](L4Factoidal/OWL/MappingSpec.lean).
[OWL.MappingFamily](L4Factoidal/OWL/MappingFamily.lean) defines the
declaration scope over resolved RDF documents, including cycles.
[OWL.MappingFamilySemantics](L4Factoidal/OWL/MappingFamilySemantics.lean)
relates a mapped family to DL and profile conditions and a shared model.
[OWL.MappingConformance](L4Factoidal/OWL/MappingConformance.lean) relates
those conditions to the input class of each OWL 2 entailment checker.
The executable client takes an [RDF.FiniteGraph](L4Factoidal/RDF/FiniteGraph.lean).
`Mapping.Checked.read_congr` proves invariance under changes of enumeration
and `Mapping.Checked.readGraph_sound` establishes the graph-to-ontology
link on success. `Mapping.Document.read` returns diagnostic candidates.
For [imported RDF documents](../../docs/20261214-owl-imports.md),
`Mapping.Resolve.read` takes an explicit resolver and parsed finite graphs.
It checks reachable documents, includes, declaration sets and separation.
`OWL.DirectConsequences` gives the model theory for subsumption,
property inclusion and instances. `OWL.MappingInheritanceCheck`
implements a sufficient test for named links.
`Harness/OwlMappingReview.lean` reports standalone and family results
separately from the atomic API.
For [OWL 2 profile membership](../../docs/20261214-owl-profile-semantics.md),
start with `Profiles.Profile.Conditions` for an ontology and
`Profiles.Identification.Accurate` for a test with several normative
documents. `OWL.ProfileRefinement` connects the finite checks to those
structural restrictions. `Harness.OwlProbe` measures the readers and
their treatment of the catalogue.
The [Direct model for case 909](../../docs/20261214-owl-direct-909.md)
separates ontology consistency from satisfiability of a class.

## Reading order (for RDF/SPARQL reviewers)

1. [RDF terms](L4Factoidal/RDF/Terms.lean) give the shared carrier
   for IRIs, blank nodes, literals and RDF 1.2 triple terms. Each
   edition imposes further restrictions. [Core](L4Factoidal/RDF/Core.lean)
   adds hashing, join keys, comparisons and proofs relating executable
   term equality to identity.
2. [Graph denotation](L4Factoidal/RDF/GraphDenotation.lean) defines
   a set of triples by membership in a shared blank-node scope.
   [Graph](L4Factoidal/RDF/Graph.lean) contains finite enumerations,
   datasets and blank-node renaming operations. [Graph refinement](L4Factoidal/RDF/GraphRefinement.lean)
   connects finite operations to the set semantics.
3. [BagSpec](L4Factoidal/SPARQL/BagSpec.lean) and
   [BgpSemantics](L4Factoidal/SPARQL/BgpSemantics.lean) state the
   partial-function, multiset and basic graph pattern clauses. The
   list presentations in [AlgebraSpec](L4Factoidal/SPARQL/AlgebraSpec.lean)
   and [BgpSpec](L4Factoidal/SPARQL/BgpSpec.lean) support proofs about
   [the evaluator](L4Factoidal/SPARQL/Algebra.lean).
   [BagComposition](L4Factoidal/SPARQL/BagComposition.lean) proves
   agreement on witness multiplicities and joins.
4. [`L4Factoidal/SPARQL/Invariants.lean`](L4Factoidal/SPARQL/Invariants.lean)
   — what is PROVED: the empty-pattern laws, the observational
   meaning of merge, filter/minus safety, and BGP monotonicity
   (growing the graph never loses answers). `lake build` re-checks
   every proof; the axiom audit in the build log shows only Lean's
   standard foundations.
5. [`L4Factoidal/Tests.lean`](L4Factoidal/Tests.lean) — executable
   `#guard` examples, checked during the build: correlated BGPs, the
   MINUS domain-disjointness surprise, OPTIONAL keeping unmatched
   rows, RDF 1.2 triple-term matching, the language-tag and
   XMLLiteral equality edge cases.

6. [`L4Factoidal/SPARQL/Expr.lean`](L4Factoidal/SPARQL/Expr.lean) — the §17 expression language: effective boolean value (§17.2.2), scaled-decimal numerics, the three-valued logic table, the builtins; every host dependency (NOW, EXISTS, extension functions, SERVICE) is an explicit `EvalEnv` parameter, not an assumption.
7. [`L4Factoidal/SPARQL/Query.lean`](L4Factoidal/SPARQL/Query.lean) + [`PropertyPath.lean`](L4Factoidal/SPARQL/PropertyPath.lean) — the query layer: GRAPH, BIND, VALUES, sub-SELECT, LATERAL, SERVICE, property paths (§18.4), solution modifiers, aggregates (§18.5.1), SELECT/ASK/CONSTRUCT; [`QueryTheorems.lean`](L4Factoidal/SPARQL/QueryTheorems.lean) proves ORDER BY is a permutation and the DISTINCT laws.
7a. [`L4Factoidal/SPARQL/Parser.lean`](L4Factoidal/SPARQL/Parser.lean) + [`Tokenizer.lean`](L4Factoidal/SPARQL/Tokenizer.lean) — the SPARQL 1.1 query grammar (§19) as a fuelled recursive-descent parser with the 17 well-formedness rejections; `lake exe l4sparql-probe` (from the repo root): 403 of 403 manifest-listed sparql11 query files parse/reject as the manifests say.
7b. [`L4Factoidal/Regex/`](L4Factoidal/Regex/) — the XPath/XSD regular-expression engine behind REGEX, REPLACE and the XSD `pattern` facet: Brzozowski derivatives with the F\* correctness lemmas re-proved (`RegexTheorems.lean`, 54 theorems, 183 guards). With it, every sparql11 query-type entry passes.
7c. [`L4Factoidal/SPARQL/Update.lean`](L4Factoidal/SPARQL/Update.lean) + [`UpdateParser.lean`](L4Factoidal/SPARQL/UpdateParser.lean) — SPARQL 1.1 Update (§3 per operation; deletes before inserts; SILENT as an error channel, stricter than the F\*), with the identity / round-trip / CLEAR ALL theorems in [`UpdateTheorems.lean`](L4Factoidal/SPARQL/UpdateTheorems.lean). All 149 UPDATE entries of sparql11 pass.
7d. [`L4Factoidal/SPARQL/Protocol.lean`](L4Factoidal/SPARQL/Protocol.lean), [`GraphStore.lean`](L4Factoidal/SPARQL/GraphStore.lean), [`ServiceDescription.lean`](L4Factoidal/SPARQL/ServiceDescription.lean) — SPARQL 1.1 Protocol request decoding (percent-decoding proved to invert encoding on ASCII), the Graph Store HTTP Protocol state machine, and the service description graph; sparql11 protocol 34 of 34, http-rdf-update 19 of 19, service-description 3 of 3.
8. [`L4Factoidal/SPARQL/Results.lean`](L4Factoidal/SPARQL/Results.lean) and siblings — the four results formats (XML/JSON/CSV/TSV), with the SRJ N-row shape theorem.
9. [`L4Factoidal/RDFS/RdfsCore.lean`](L4Factoidal/RDFS/RdfsCore.lean) — the six-rule core-RDFS fragment as a derivation relation (the spec), [`Closure.lean`](L4Factoidal/RDFS/Closure.lean) (the engine), [`ClosureTheorems.lean`](L4Factoidal/RDFS/ClosureTheorems.lean) (extensive, sound, complete at saturation).
9a. [`L4Factoidal/OWL/RLRules.lean`](L4Factoidal/OWL/RLRules.lean) — OWL 2 RL (Profiles §4.3) as a 55-constructor derivation relation over 50 rule rows + 13 clash rows; [`RLClosure.lean`](L4Factoidal/OWL/RLClosure.lean) the saturating engine; [`RLTheorems.lean`](L4Factoidal/OWL/RLTheorems.lean) 47 of 47 per-row soundness lemmas, clash soundness, completeness at saturation. Two F\* specification errors were found by these proofs (module header). [`RLClosureIndexed.lean`](L4Factoidal/OWL/RLClosureIndexed.lean) is the hash-indexed engine with the theorem `indexedClosure g fuel = closure g fuel` (list equality, every fuel), so every theorem about the spec engine transfers; it runs the 931-case W3C OWL corpus in ~11 s with no cap hits (`lake exe l4owl-probe` from `formal/lean4`: 1060 pass, 354 fail, 41 unsupported out of 1457 units — the fails are named scoped-out rule rows and tableau-only DL cases).
9b. [`L4Factoidal/RDFS/FullClosure.lean`](L4Factoidal/RDFS/FullClosure.lean), [`RDF/Datatypes.lean`](L4Factoidal/RDF/Datatypes.lean), [`RDF/Entailment.lean`](L4Factoidal/RDF/Entailment.lean) — RDF 1.1 Semantics: the full RDFS rule set (rdfs1–13, rdfD2, the axiomatic triples) over rdfs-core (theorem: every rdfs-core derivation is a full-RDFS derivation), the datatype map, simple entailment as an instance search with a checked certificate, and the simple/D/RDF/RDFS regimes. rdf-mt: 39 of 39; sparql11 entailment: 40 of 40 regime-supported entries (30 OWL/RIF entries named unsupported).
9c. [`L4Factoidal/SHACL/Shapes.lean`](L4Factoidal/SHACL/Shapes.lean), [`SHACL/Validation.lean`](L4Factoidal/SHACL/Validation.lean), [`SHACL/Report.lean`](L4Factoidal/SHACL/Report.lean) — SHACL Core: shapes-graph decoding into a typed `Shape` (targets, paths, the Core components), `Spec.Conforms` (§3.4 as a relation) beside `validate` (the engine), the report as a graph; [`ShaclTheorems.lean`](L4Factoidal/SHACL/ShaclTheorems.lean) proves `validate` conforms iff `Spec.GraphConforms`, component by component. Then SHACL Part 2 in [`SHACL/Sparql.lean`](L4Factoidal/SHACL/Sparql.lean) — `sh:sparql` constraints (§5.1), the SPARQL-based constraint components (§6), pre-binding of `$this` / `$value` / `$currentShape` / `$shapesGraph` / `$PATH` (§5.3) by substitution into the parsed query AST, and the §5.3.2 restrictions that make a query ill-formed (the suite's `sht:Failure`); [`SparqlTheorems.lean`](L4Factoidal/SHACL/SparqlTheorems.lean) relates each judgment to its specification and states what it does not cover. `lake exe l4shacl` on the W3C data-shapes suite: core 98 pass, 0 fail (out of 98); sparql 22 pass, 0 fail (out of 22).
10. [`L4Factoidal/Syntax/`](L4Factoidal/Syntax/) — N-Triples, N-Quads, Turtle, TriG, RDF/XML ([`RdfXml.lean`](L4Factoidal/Syntax/RdfXml.lean): blank-node label spaces disjoint by construction, proved), RFC 3986 IRI resolution, and the RDF 1.2 additions (triple terms `<<( s p o )>>`, reifiers `<< >>` / `~`, annotation blocks `{| |}`, the `VERSION` directive, base direction `@en--ltr`, canonical N-Triples/N-Quads, and RDF/XML's `rdf:version` / `its:dir` / `rdf:parseType="Triple"` / `rdf:annotation`); the parsing layers and their proofs are recorded in [`docs/designissues/2026-09-03-rdf-parsing-strategy.md`](../../docs/designissues/2026-09-03-rdf-parsing-strategy.md); [`Harness/`](Harness/) runs the real W3C manifests (`lake exe l4w3c <manifest.ttl>...`): the seven RDF 1.1 suites (turtle, n-triples, n-quads, trig, xml, mt, canon) score 1117 pass, 0 fail (out of 1117); the RDF 1.2 suites (n-triples/syntax, n-quads/syntax, turtle/syntax, turtle/eval, trig/syntax, trig/eval, xml/eval, n-triples/c14n, n-quads/c14n) score 324 pass, 0 fail (out of 324), matching the F* runner suite by suite — the tenth rdf12 manifest, rdf-semantics, loads since 2026-08-25 through the lenient-with-report manifest parse (its upstream undeclared `test:` prefix is recovered with a printed `MANIFEST-RECOVERY` warning — [issue 602](https://github.com/danbri/factoidal/issues/602)) and scores 19 pass, 11 fail, 0 skip, 17 unsupported (out of 47) on first reading (the 17 are xsd:float/xsd:double/rdf:JSON value models this tree does not carry; 2 of the 11 fails are the upstream suite's own tension between `malformed-literal` `mf:result false` and the two NegativeEntailmentTests sharing its D-inconsistent premise); sparql11 `manifest-all.ttl` scores 631 pass, 0 fail (out of 631; re-measured 2026-08-25) — the F* runner's denominators throughout.
11. [`L4Factoidal/RDF/Isomorphism.lean`](L4Factoidal/RDF/Isomorphism.lean) and [`RDF/Canonical.lean`](L4Factoidal/RDF/Canonical.lean) — blank-node isomorphism (witness-returning, soundness proved) and RDFC-1.0 (hash-algorithm-agile; 86 of 86 on the W3C suite) over [`Crypto/SHA2.lean`](L4Factoidal/Crypto/SHA2.lean).
11a. [`L4Factoidal/VC/DataIntegrity.lean`](L4Factoidal/VC/DataIntegrity.lean), [`VC/Multibase.lean`](L4Factoidal/VC/Multibase.lean), [`VC/DidKey.lean`](L4Factoidal/VC/DidKey.lean), [`VC/Context.lean`](L4Factoidal/VC/Context.lean) — Verifiable Credentials Data Integrity, cryptosuite `eddsa-rdfc-2022`: RDFC-1.0 transform, SHA-256 hash data, Ed25519 proof creation and verification over canonical forms, datasets, and JSON-LD documents (signing/verifying primitives are parameters); base58btc/multibase with the decode-of-encode theorem the F\* declines to state, and did:key resolution both ways. The Ed25519 primitive is [`Crypto/Ed25519.lean`](L4Factoidal/Crypto/Ed25519.lean) — HACL\* C linked by Lake (`lakefile.lean` `extern_lib`, `ffi/hacl_ed25519.c`), with its trust statement in the module header. `lake exe l4vc-probe`: RFC 8032 vectors through the extern 22 of 22, did:key 8 of 8 (the F\* runner's 8), the `vc_runner --crypto` roundtrip 8 of 8, and the W3C vc-di-eddsa specification test vectors end to end 20 of 20.
12. [`L4Factoidal/XML/`](L4Factoidal/XML/) and [`JSON/`](L4Factoidal/JSON/) — the generic parsers the RDF syntaxes and results formats build on.
12a. [`L4Factoidal/JSONLD/`](L4Factoidal/JSONLD/) — JSON-LD 1.1, now the whole API surface the W3C json-ld-api suite tests. Context processing, expansion and toRdf ([`Context.lean`](L4Factoidal/JSONLD/Context.lean), [`Expand.lean`](L4Factoidal/JSONLD/Expand.lean), [`ToRdf.lean`](L4Factoidal/JSONLD/ToRdf.lean)); then Compaction §6 with Inverse Context Creation, IRI Compaction, Term Selection and Value Compaction ([`Compact.lean`](L4Factoidal/JSONLD/Compact.lean)), Flattening §7 with Node Map Generation and the §7.2 blank-node issuer ([`Flatten.lean`](L4Factoidal/JSONLD/Flatten.lean)), Serialize RDF as JSON-LD §8.5-8.7 including `useNativeTypes` / `useRdfType` / both `rdfDirection` modes and the RDF-collection-to-`@list` conversion ([`FromRdf.lean`](L4Factoidal/JSONLD/FromRdf.lean)), and the HTML Content Algorithms' script extraction ([`Html.lean`](L4Factoidal/JSONLD/Html.lean)). The remote document loader is an explicit parameter throughout and the no-empty-context-fallback rule is a theorem; JSON-LD 1.1 Framing is [`Frame.lean`](L4Factoidal/JSONLD/Frame.lean), measured by `l4jsonld-frame` on the W3C framing manifest: 91 pass, 1 fail (out of 92), the failure a json-ld-1.0 version dispute described in `PORT_NOTES.md`. Two probes, both run from the REPO ROOT: `lake exe l4jsonld-probe` scores toRdf 467 pass, 0 fail, 0 skip (out of 467), and `lake exe l4jsonld-api` scores expand 385 pass, 0 fail (out of 385), compact 245 pass, 0 fail, 1 local-override (out of 246), flatten 58 pass, 0 fail (out of 58), fromRdf 53 pass, 0 fail, 1 local-override (out of 54), html 50 pass, 0 fail (out of 50) — TOTAL 791 pass, 0 fail, 2 local-override (out of 793), matching the F\* runners manifest for manifest, including which two fixtures are local-overrides.
13. [`Wasm/`](Wasm/) — the C ABI and build for the WebAssembly export; skill `lean4-wasm-export` has the pipeline.
13a. [`L4Factoidal/Testing/Gen.lean`](L4Factoidal/Testing/Gen.lean) + [`Props.lean`](L4Factoidal/Testing/Props.lean) and [`Harness/Differential.lean`](Harness/Differential.lean) / [`Harness/PropProbe.lean`](Harness/PropProbe.lean) — tests that exercise the implementation beyond the W3C files: pure seeded generators (graphs, BGPs, a small query grammar) with 18 invariants checked by `lake exe l4prop` (500 cases, 0 failures), and the differential harness `l4diff` that runs the same (data, query) pairs through `bin/<platform>/factoidal` and the Lean evaluator (sparql11 query tests: 215 agree, 15 disagree, 6 fstar-error, 0 lean-error, 395 skipped, out of 631; 500 generated: 497 agree, 3 disagree) — every disagreement attributed in `docs/designissues/2026-08-22-lean4-w3c-harness.md`.

`PORT_NOTES.md` records the F\* correspondence, the translation
decisions, and the assumption report against the originals.

## Building

Wasm builds compile Lean's C for 32-bit targets, which Lean does not support: see
[upstream items and our workarounds](../../docs/designissues/2026-11-09-lean-upstream-wasm32.md).

```
elan default stable          # or let lean-toolchain pin it
cd formal/lean4
lake build                   # library + proofs + #guard tests
```

No Lean dependencies beyond the pinned toolchain — no mathlib or batteries.
Native targets need a system C compiler. Lake builds the restored HACL\*
Ed25519/SHA-256 sources under `third_party/hacl/` (Apache-2.0) and the POSIX
range/durable-control-file adapter under `ffi/`. Crypto agreement with the
pure Lean specification is tested, not universally proved. Disk I/O is a
host trust boundary; it is not available in browser/WASM targets.

Build and exercise the native disk route from the repository root:

```bash
(cd formal/lean4 && lake build l4native-crypto-smoke l4native-range-smoke l4block-shard-pack \
  l4block-shard-activate l4block-id-v3-query l4block-snapshot-session l4block-id-v3-merkle-scan \
  l4block-delta-log l4block-shard-compact l4block-quad-query l4block-quad-dump)
formal/lean4/.lake/build/bin/l4native-crypto-smoke
formal/lean4/.lake/build/bin/l4native-range-smoke
tools/blockengine-ibk3-persistent-smoke.sh
tools/blockengine-ibk3-compact-smoke.sh
tools/blockengine-ibk3-direct-select-smoke.sh
tools/blockengine-ibk4-quad-smoke.sh
tools/blockengine-ibk5-quad-smoke.sh
python3 tools/blockengine-results-json-smoke.py
python3 tools/blockengine-core-baseline.py
```

The baseline uses the checked-in 368-triple binding-site fixture and fresh
native processes. It does not evict the OS page cache, establish large-data
scaling, or compare QLever/Virtuoso. The standalone `Bench/lakefile.lean`
remains available for pure Lean benchmarks without the extern libraries.

Both native query tools accept `COLLECTION --json --query QUERY` for complete
SELECT/ASK results on stdout, with physical diagnostics on stderr. The triple
tool also accepts `--json --repeat N --query QUERY` and emits one JSON document
per iteration. Each iteration still performs fresh admission; this is not a
persistent shared-cache session. See
[`docs/20261010-shardborough-results-json.md`](../../docs/20261010-shardborough-results-json.md)
for the exact serializer refinement and validation boundaries.

`l4block-snapshot-session COLLECTION` pins one admitted IBK3 generation and
its replayed default-graph delta. It builds the in-memory index once, emits
a readiness JSON record, then accepts one JSON string containing SELECT/ASK
per stdin line and flushes one complete result or error per request. A new
session is needed to see later updates. The full graph and indexes stay in
RAM. Run `python3 tools/blockengine-snapshot-session-test.py --report /tmp/session.json`
to check native answers, admission failures and snapshot isolation. See
[`docs/20261011-shardborough-snapshot-sessions.md`](../../docs/20261011-shardborough-snapshot-sessions.md)
for proofs, measured startup/memory costs and remaining parity work.

SELECT-star JSON headers now use statically in-scope variables, including
empty results and never-bound columns. Native warm comparisons with pinned
QLever/Virtuoso are recorded in
[`docs/20261011-shardborough-projection-and-competitor-sessions.md`](../../docs/20261011-shardborough-projection-and-competitor-sessions.md).
Those measurements exposed substantial ordered-slice and ASK gaps. The next
Lean operator changes add proved early-exit indexed ASK and exact ordered
prefixes for finite SELECT slices. On the 300,000-triple fixture, paired
medians improve from 21.60 to 0.042 ms for present-ASK and 852 to 318 ms for
ordered slicing. Full matching still precedes the slice; industry parity
remains open. See
[`docs/20261011-shardborough-exists-and-ordered-prefix.md`](../../docs/20261011-shardborough-exists-and-ordered-prefix.md)
for contracts, tests, competitor reruns and remaining gaps.

Read snapshots now also prepare stable subject-ordered predicate arrays.
Eligible single-pattern `ORDER BY ?subject OFFSET ... LIMIT ...` queries slice
those arrays before constructing bindings. The universal wrapper refinement
preserves exact answers and tie order. Paired latency on the same fixture
falls from 321 to 0.089 ms; opening rises from 1.78 to 6.24 seconds and RSS
after readiness from 182 to 193 MiB. See
[`docs/20261011-shardborough-ordered-subject-access.md`](../../docs/20261011-shardborough-ordered-subject-access.md)
for scope, proof/test evidence and competitor reruns. These in-memory arrays
do not yet provide persisted ordered access, ordered joins or industry parity.

## Relation to the F\* development

The F\* tree remains the production engine (extracted to
OCaml/JS/wasm/C, measured against the W3C suites). This Lean port is
the specification made maximally reviewable, and the platform for the
proof program where tactic-driven structural induction is the right
tool. The two share vocabulary and test scenarios on purpose; where
they must not be confused (engine equality vs term equality; spec
evaluator vs indexed engine), both trees say so at the definition
site.
