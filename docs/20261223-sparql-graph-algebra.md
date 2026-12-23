# RDF graphs and SPARQL answers, 23 December 2026

A graph is a set of triples. A basic graph pattern (BGP) is a set of
triple patterns. The result of matching can still contain multiple
copies of a single solution mapping.

For example, let the graph contain these triples.

```turtle
<urn:a> <urn:p> <urn:o> .
<urn:b> <urn:p> <urn:o> .
```

| Pattern | Distinct visible solutions | Multiplicity of each |
|---|---:|---:|
| `_:x <urn:p> ?x` | 1 | 2 |
| `?s <urn:p> ?x` | 2 | 1 |

The first pattern has two assignments to its blank label. The visible
variable has the value `<urn:o>` under both. The label and variable
share a spelling but have separate domains. In the second pattern
the two subjects are visible, giving distinct solutions. Repeating the
first triple or the first pattern changes neither result.
[BgpMultiplicityTests](../formal/lean4/L4Factoidal/SPARQL/BgpMultiplicityTests.lean)
proves these counts without a query engine.

## Two ways to account for the hidden assignments

[SPARQL 1.1 §18.3.1](https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparql)
counts distinct RDF instance mappings. The [22 December 2026 SPARQL 1.2
draft](https://www.w3.org/TR/2026/WD-sparql12-query-20261222/#replaceBlankNodes)
first replaces blank nodes by fresh variables. Its [matching
rule](https://www.w3.org/TR/2026/WD-sparql12-query-20261222/#BGPsparql)
is for a blank-free BGP. Each **extended** mapping has multiplicity
zero or one. Removing the fresh variables can expose duplicates.

* [BgpRange](../formal/lean4/L4Factoidal/SPARQL/BgpRange.lean)
  traces bindings to positions in graph triples and proves the
  zero-or-one rule for a blank-free BGP.
* [BgpExistence](../formal/lean4/L4Factoidal/SPARQL/BgpExistence.lean)
  proves that finite pattern and graph sets have a finite answer bag.
  Only finite bounds are necessary. Repeated or irrelevant entries in
  a bound do not change the result.
* [BgpReplacement](../formal/lean4/L4Factoidal/SPARQL/BgpReplacement.lean)
  and [BgpExtension](../formal/lean4/L4Factoidal/SPARQL/BgpExtension.lean)
  relate witnesses to extended mappings. A repeated blank label receives
  the same variable at every occurrence. Different labels receive
  different variables.
* [BgpProjection](../formal/lean4/L4Factoidal/SPARQL/BgpProjection.lean)
  proves the equality of multiplicities after hiding the fresh variables
  for one BGP. It also proves existence of a fresh choice for a finite
  bound on all source variables. The caller must include names outside
  the BGP, including names used only by expressions or projection.

This is a comparison on a common term alphabet and a single supplied
scoping graph. It proves a local projection law. A query translator still
has to choose the names once and project at the correct stage. The result
gives no permission to move projection through arbitrary modifiers.

## Graph identity and scope

[GraphDen](../formal/lean4/L4Factoidal/RDF/GraphDenotation.lean)
uses membership to determine equality within a scope. In contrast,
[GraphRenaming](../formal/lean4/L4Factoidal/RDF/GraphRenaming.lean)
requires an injective renaming of the occurring blank nodes whose image
is the entire target graph. This relation is reflexive, symmetric and
transitive. A renaming also descends into nested triple terms.
[RenamingSemantics](../formal/lean4/L4Factoidal/RDF/RenamingSemantics.lean)
proves invariance of truth and entailment in the separate
[RDF 1.1](https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/) and
[RDF 1.2](https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/)
models. The results include the RDF and RDFS conditions at each fixed
datatype map. No requirement of total literal denotation is added.

[ScopingGraph](../formal/lean4/L4Factoidal/SPARQL/ScopingGraph.lean)
fixes the active graph and the blank nodes of the dataset, including
those outside the active graph. An isomorphic copy disjoint from those
nodes is used throughout the expression. The [2013 text](https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparqlBNodes)
also requires disjointness from the BGP. The draft replaces its labels
before matching. [FreshScope](../formal/lean4/L4Factoidal/RDF/FreshScope.lean)
gives existence of a fresh renaming for a finite bound on reserved
identifiers. One choice can satisfy both sets of conditions.

For a single finite graph and admissible expression, `Answer.exists_single`
gives a scope and a result. `Answer.unique` compares answers within a
fixed scope. `Answer.fresh` proves that even a blank buried in a returned
triple term is fresh for the dataset. Across scopes the spelling of a
returned blank may change. Arbitrary supplied conditions may observe a
spelling, so the proof does not compare answers across different choices
of scope.

## Algebra and implementation boundary

[GraphAlgebra](../formal/lean4/L4Factoidal/SPARQL/GraphAlgebra.lean)
composes BGP matching, Join, Union, Filter, Minus and
[LeftJoin](20261223-sparql-leftjoin.md). `Eval` is the relation on
supplied algebra trees and graphs. `Admissible` records side conditions,
including separate label scopes, the RDF 1.1 term restriction for 2013
and blank-free algebra inputs for the draft. `Answer` requires both
admissibility and a valid scoping graph. Each expression condition
supplies its EBV or error in the fixed query context.

Lean proves existence for finite inputs, uniqueness, and that every
binding comes from a graph triple. The latter theorem relies on the
fragment lacking operators such as BIND or VALUES which can introduce
new terms. The two algebra formulas agree on the same inputs when
all OPTIONAL conditions are defined. FILTER can still raise errors.
The two source editions can translate a query differently.

The specification does not import the parser, algebra evaluator, storage
layer or a blank-node encoding. Property paths, graph selection, query
modifiers and other entailment regimes are outside this fragment.

## Checks

Run the following from `formal/lean4`.

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.SPARQL.BgpMultiplicityTests \
  L4Factoidal.SPARQL.GraphAlgebraTests L4Factoidal.SPARQL.ScopingGraphTests \
  L4Factoidal.SPARQL.LeftJoinTests L4Factoidal.SPARQL.MinusTests
```

A separate reference replay used the project's manifest loading,
evaluation and result comparison with the shipped and lenient modes
omitted. The 599 cases below matched with zero skips or budget hits.
The runner compared 1,743 solution rows and 1,376 triples. These are
implementation measurements, independent of the specification proofs.

| Pinned W3C manifests | Matches |
|---|---:|
| RDF 1.1 semantics | 48/48 |
| RDF 1.2 semantics | 29/29 |
| SPARQL 1.0 optional and optional-filter | 12/12 |
| SPARQL 1.1 Query | 353/353 |
| SPARQL 1.1 Update | 157/157 |

The [project gate](../tools/check-w3c-semantics.sh) runs these selections
through the regular harness and also checks the shipped Query backend
separately. The reference replay gives no result for that backend.
