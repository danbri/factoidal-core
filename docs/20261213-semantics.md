# From graph sets to observable answers, 13 December 2026

For the independent Lean imports see the [specification review guide](20261213-specification-boundary.md).
See also the [OWL catalogue and implementation report](20261213-owl-compatibility.md).

This continues the [graph review](20261212-graph-semantics.md) from
`ca6998ab`. A graph is a set of triples within a blank-node scope.
Lists are still useful for enumerating finite graphs. They also occur
in the mathematics when order matters, as in a sequence of path steps.
The equality that callers may rely on depends on the object.

| Object | Observable result | Regression that distinguishes it |
|---|---|---|
| RDF graph | Membership in a set of triples | Repeating an edge cannot add a reachable node |
| SPARQL solution mapping | A partial function from variables to terms | Reordering two bindings preserves a mapping |
| SPARQL multiset | A natural-number count for each mapping | Three different pairs contribute 11 copies of a single join result |
| OWL collection | A sequence witnessed by one chain of edges | A cell with a first value and a missing tail gives no complete reading |
| SHACL property path | A binary relation on RDF nodes | A 50-step path follows a single self-loop even if that edge is stored once |

The [import check](../formal/lean4/L4Factoidal/SemanticsImports.lean)
inspects transitive dependencies. It keeps the independent specifications
separate from the list-backed graph, search, closure, path traversal and
query evaluators. It cannot establish that a specification matches the W3C
text. Review the types and hypotheses of the individual theorems.

## RDF and RDFS

Use [Edition.entails? and Edition.inconsistent?](../formal/lean4/L4Factoidal/RDF/Edition.lean).
They take an explicit edition and a list of additional datatype IRIs.
For RDF and RDFS they add the mandatory names. RDF 1.1 returns `none`
for inputs with triple terms or directional language strings. The lower
level `regimeEntails` still expects the caller to supply its effective
datatype list and premise. Direct callers of `.simple` now get term
identity regardless of that list. Use `.d` to request datatype recognition.
The harness makes this choice explicitly for a manifest asking for a
simple interpretation that recognises datatypes.

* [RDF 1.1 Semantics](https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/).
  The 1.1 engine selects its own axioms before inference. An empty graph
  no longer entails `rdf:reifies rdf:type rdf:Property`. Using that IRI
  as a predicate does entail its propertyhood. The [countermodel](../formal/lean4/L4Factoidal/RDF/EditionTests.lean)
  separates the two cases. [EditionTheorems](../formal/lean4/L4Factoidal/RDF/EditionTheorems.lean)
  proves soundness of the finite RDF and RDFS closures under the stated
  syntax and datatype hypotheses. The full 1.1 pipeline with generalisation,
  clash detection and value matching still needs a single composed theorem.
* [RDF 1.2 Semantics, 10 December 2026 draft](https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/).
  [Spec12.Model](../formal/lean4/L4Factoidal/RDF/Spec12.lean) distinguishes
  resources and properties on a common carrier, allows partial literal
  denotation and uses an injective triple interpretation. One assignment
  serves the entire graph, including nested triple terms. Denoting a
  proposition does not assert its triple. [Interpolation](../formal/lean4/L4Factoidal/RDF/Spec12Interpolation.lean)
  applies to arbitrary graph sets. [Spec12Refinement](../formal/lean4/L4Factoidal/RDF/Spec12Refinement.lean)
  proves **both directions** for the finite simple-entailment decision
  and agreement on the 1.1 fragment.
* [Spec12Regimes](../formal/lean4/L4Factoidal/RDF/Spec12Regimes.lean)
  fixes a datatype map across interpretations. Its supplier is responsible
  for the specified lexical maps and value spaces. For §9 the definition
  follows the prose identifying the extension of `rdfs:Proposition` with
  the image of the triple interpretation. [Spec12Examples](../formal/lean4/L4Factoidal/RDF/Spec12Examples.lean)
  constructs a model with the three mandatory datatypes, satisfies a
  graph containing a reified proposition and refutes the claim that
  `rdf:nil` must be a proposition.
* [Spec12Entailment](../formal/lean4/L4Factoidal/RDF/Spec12Entailment.lean)
  proves **soundness of positive answers** to both public operations
  for 1.2 RDF and RDFS with no additional datatypes. The result quantifies
  over every interpretation of that fixed map. It composes resource typings
  for IRIs in the conclusion, one joint assignment for generated witnesses,
  closure, the two applicable inconsistency checks and the final match
  certificate. The proofs do not assume saturation. Negative answers can
  miss consequences. Additional datatypes, RDFS-Plus and arbitrary external
  datatype implementations need separate proofs.

[EditionStrings](../formal/lean4/L4Factoidal/RDF/EditionStrings.lean) checks
an easily missed distinction. For `xsd:string`, RDF 1.1 uses XML 1.0
Char and the 1.2 draft uses XML 1.1 Char. U+0000 fails both. U+0001
belongs only to the latter. The theorem `stringOnly_iff` characterises
satisfiability exactly for D-entailment recognising just `xsd:string` in
1.2. An ill-typed literal can make a containing triple false at any depth.
A range constraint requires an asserted property edge.

The [RDFS operations](../formal/lean4/Wasm/Ops/ReasonSemantics.lean)
use the RDF 1.2 mandatory datatype list, including `rdf:dirLangString`.
The closure stream theorem assumes a set dataset and a successful syntax
round trip. The query theorem concerns closing the default graph and
preserving the named graphs. Guards check closure output, ASK and explanation
responses. End-to-end JSON transport and compiled WebAssembly are outside
these proof statements.

## SPARQL, OWL and SHACL

[SPARQL 1.1 §18.5](https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#defn_algJoin)
defines JOIN cardinality as a sum of products. [BagSpec](../formal/lean4/L4Factoidal/SPARQL/BagSpec.lean)
uses finite partial mappings and finite-support multisets.
[BagRefinement](../formal/lean4/L4Factoidal/SPARQL/BagRefinement.lean)
proves existence, uniqueness, commutativity, union by addition, and
agreement of scan and hash joins. The executable join requires distinct
keys in the left rows. A checked counterexample shows why. In
[BagTests](../formal/lean4/L4Factoidal/SPARQL/BagTests.lean) the three
contributions are `2 × 3 + 2 × 1 + 1 × 3 = 11`.
[BagComposition](../formal/lean4/L4Factoidal/SPARQL/BagComposition.lean)
connects decoded patterns and ordinary lowered BGP joins to this result.
The backend theorem assumes corresponding graphs and named graphs,
unique graph names and no full-text extensions. Active graph selection
and the remaining algebra still have separate obligations.

[OWL 2 Profiles §4.3](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules)
uses complete LIST witnesses. [Collection](../formal/lean4/L4Factoidal/OWL/RLCollection.lean)
allows branching. The four intersection and union rules `cls-int2`,
`cls-uni`, `scm-int` and `scm-uni` now require membership in a complete
reading. The change covers the scanner, index, Horn interpretation and
SPARQL-RL rules. [listSeqs_iff_collection](../formal/lean4/L4Factoidal/OWL/RLTheorems.lean)
characterises readings shorter than the traversal budget when `rdf:nil`
has no `rdf:first`. A cycle with an exit admits arbitrarily long readings.
Some clash rules, including all-disjoint-classes, still rely on reachability.
They need a common, complete list witness.

[SHACL §2.3.1](https://www.w3.org/TR/2017/REC-shacl-20170720/#property-paths)
has seven path forms. [PathSpec](../formal/lean4/L4Factoidal/SHACL/PathSpec.lean)
defines them without a recursion budget. [PathTheorems](../formal/lean4/L4Factoidal/SHACL/PathTheorems.lean)
proves exact value-node membership for scans and coherent indices. The
old budget of graph length plus 50 could make a path succeed only after
duplicating an edge. The new bound includes the syntax of the path.
The proofs extend to Core property counts and selected report comparisons.
Repeated triples no longer duplicate `sh:equals` or `sh:closed` violations.
RDF decoding and termination of recursive shape validation remain separate.

## Reproduce the checks

Use the pinned Lean 4.33.1 toolchain. Initialise the test fixtures from the
repository root.

```sh
git submodule update --init third_party/testing/w3c third_party/testing/shacl
```

From `formal/lean4`, run the [semantics checks](../tools/check-w3c-semantics.sh).

```sh
bash ../../tools/check-w3c-semantics.sh
```

The build completed 1,073 jobs including the core and full dispatch checks.
The fixture revisions were `ec2ba15e` for W3C and `08adb377` for SHACL.
The OWL catalogue is tracked in this repository.

| Suite | Passed | Coverage |
|---|---:|---|
| RDF 1.1 semantics | 48/48 | 2014 edition |
| RDF 1.2 semantics | 29/29 | Active local entries, RDF 1.1 inclusion run separately |
| SPARQL 1.1 Query | 353/353 twice | Reference and shipped selection |
| SPARQL 1.1 Update | 157/157 | Update manifest |
| OWL 2 RL | 126/126 | Closure scoring units across 91 cases |
| SHACL 2017 | 98/98 and 22/22 | Core and SPARQL |
| SHACL 1.2 | 138/138 and 25/25 | Core and SPARQL |

There were no failures, skips or unsupported results. Counting the Query
manifest once gives 870 manifest cases plus the separate OWL catalogue.
Of the 237 SELECT and ASK queries routed through shipped selection, 234
used the backend and three used the reference fallback. These counts
measure the pinned fixtures. They do not establish W3C conformance.

A separate build selected all 405 reachable Lean modules under RDF, RDFS,
OWL, SHACL, SPARQL, SPARQLRL and Unified. It passed 691 jobs. The hygiene
audit read 2,002 axiom reports in the semantics build and found no new
exceptions. The registry audit located 50 of 52 OWL rule names. The [subsequent OWL check](20261213-owl-compatibility.md)
added `cls-maxqc3` and `cls-maxqc4`, bringing that count to 52 of 52. The repository-wide
`tools/lean-unbuilt-modules.py --gate` still fails on the same 30 modules
as `7e814731`. All new modules are reachable. No full repository build or
compiled distribution was tested here.

## Next checks

1. Compose the 1.1 proof through joint witnesses and the matcher, then
   extend the 1.2 proof to specific additional datatype maps.
2. For each rule with multiple collection members, require a single
   reading witnessing them together. Exercise cyclic and branching lists.
3. Extend the multiset proofs through OPTIONAL and MINUS, including
   expression errors, unbound variables and disjoint domains.
