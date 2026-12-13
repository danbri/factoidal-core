# RDF graphs as sets in Lean 4

> Historical review through 12 December. See [the 13 December update](20261213-semantics.md)
> for the current RDF editions, SPARQL joins, OWL lists and SHACL paths.

Follow-up to the [W3C semantics review](20261212-w3c-semantics.md) at
`b1538690`. See [RDF 1.1 Concepts §3](https://www.w3.org/TR/2014/REC-rdf11-concepts-20140225/#section-rdf-graph)
and [RDF 1.1 Semantics §§4–5](https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/#simpleentailment).

## What can be observed

| Object | Criterion for the same result | Lean representation |
|---|---|---|
| Graph in a shared blank-node scope | Same triples | [`GraphDen`](../formal/lean4/L4Factoidal/RDF/GraphDenotation.lean), a predicate on triples with extensional equality |
| RDF 1.1 graph | Same triples, every object in the RDF 1.1 syntax | [`Spec11.Graph11`](../formal/lean4/L4Factoidal/RDF/Spec11.lean), a subtype of `GraphDen` |
| Dataset | Same graph names, including empty graphs, and the same triples in each graph | [`DatasetDen`](../formal/lean4/L4Factoidal/RDF/DatasetDenotation.lean) |
| Basic graph pattern | Same triple patterns | [`PatternSet`](../formal/lean4/L4Factoidal/SPARQL/BgpSpec.lean) |
| BGP answer | Same count for every solution mapping | `Answers` and `mult` on finite presentations |
| Ordered solution sequence | Same mapping at each position | [Projection theorems](../formal/lean4/L4Factoidal/SPARQL/ProjectionTheorems.lean) |

The parser and engine still use `RDF.Graph := List Triple`. This is a finite
enumeration. Even two duplicate-free lists can encode one graph while
comparing unequal. Use `GraphDen.ofList` to cross the boundary. Lean proves
that two enumerations yield equal graphs **if and only if** they agree
on membership. The semantic type requires no ordering, decidable membership
or finite bound. The [RDF 1.1 adapter](../formal/lean4/L4Factoidal/RDF/Spec11Finite.lean)
also proves that the executable syntax check recognises the subtype.

Set equality uses the repository's canonical RDF terms. Different lexical
forms can denote the same value and still be different RDF terms. Graph
isomorphism allows a blank-node bijection. Set union uses one common scope.
For a merge of separately scoped documents the blank nodes must first be
standardised apart. RDF collections retain the order given by `rdf:first`
and `rdf:rest` edges.

## What the proofs cover

* [Interpolation](../formal/lean4/L4Factoidal/RDF/Interpolation.lean)
  proves both directions of §5.3 for arbitrary sets without triple terms.
  [Instance](../formal/lean4/L4Factoidal/RDF/Instance.lean) constructs the
  intermediate instance subgraph itself. The [finite refinement](../formal/lean4/L4Factoidal/RDF/GraphRefinement.lean)
  proves that `simpleEntails` decides model-theoretic simple entailment on
  RDF 1.1 inputs. Reordering or repeating triples on either side cannot
  change its answer. It also relates deduplication, union and dataset lookup
  to the corresponding sets. Consult `DatasetDen.names` for graph existence.
* [Graph laws](../formal/lean4/L4Factoidal/RDF/GraphLaws.lean) show that
  satisfaction of a union requires one assignment for both graphs. A
  two-element interpretation satisfies each of two singletons separately
  and falsifies their union because the shared blank node would have to
  denote two different resources. The RDF interpretation conditions entail
  the whole unbounded family `rdf:_n rdf:type rdf:Property` in one graph.
* [SPARQL 1.1 §18.3.1](https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparql)
  counts distinct instance mappings. [BgpAnswers](../formal/lean4/L4Factoidal/SPARQL/BgpAnswers.lean)
  proves the exact multiplicity of every visible solution for corresponding
  syntax (`SamePattern`). `evalBgp_answers` applies to the reference scan
  with blank-node rewriting, hiding the synthetic variables afterwards.
  It assumes a duplicate-free input, discharged for a successful N-Quads
  default graph and for stored named graphs of a `Dataset.IsSet`.
  `evalGraph` first normalises arbitrary rows. `evalGraph_congr` permits
  repetitions and permutations of both rows and patterns. Active graph
  selection, general JOIN, SELECT and the storage backend need separate proofs.
* [AtomicGraph](../formal/lean4/L4Factoidal/OWL/AtomicGraphSemantics.lean)
  gives model, satisfiability and entailment predicates on sets for the
  admitted OWL Direct fragment. [ReasonDl](../formal/lean4/Wasm/Ops/ReasonDl.lean)
  relates each definite JSON field to those predicates. Two definite
  judgements on the same graphs agree. Admission, search budgets and
  `unknown` outcomes can still affect whether a judgement is returned.
  The mapping reuses the atomic fragment's vocabulary and axiom semantics.
* [SHACL instance tests](../formal/lean4/L4Factoidal/SHACL/ShaclTheorems.lean)
  prove invariance of the scan and indexed class checks under graph equality.
  Value nodes are distinct, and a two-edge chain survives the stopping
  test for a one-or-more predicate path. General nested path completeness
  remains open.

## Examples that distinguish the representations

| Regression | Earlier behaviour | Expected behaviour |
|---|---|---|
| [BGP](../formal/lean4/L4Factoidal/SPARQL/BgpSpecTests.lean) with two distinct hidden witnesses and both triples repeated | A raw list scan gives four rows. Removing duplicate answers would give one. | Two copies of the visible solution. Repeating the pattern also gives two. |
| [OWL reader](../formal/lean4/L4Factoidal/OWL/AtomicGraphSemantics.lean) with repeated `owl:onProperty` or `owl:annotatedSource` | Both inputs were rejected. | Accept repetition and reject two distinct competing values. |
| [SHACL](../formal/lean4/L4Factoidal/SHACL/ShaclTests.lean) with two copies of `a → b` and one `b → c` | Both `p+` and `p*` could lose `c`. The first list `[b,b]` had the same length as `[b,c]`. | Count distinct frontier nodes before testing for growth. The two reachable values satisfy `sh:minCount 2`. |

The [import check](../formal/lean4/L4Factoidal/SemanticsImports.lean)
rejects a transitive dependency on the list-backed graph module from
the RDF 1.1 model, interpolation, BGP or SHACL instance specifications.
A deliberate import in a temporary copy failed this check. New specifications
should identify the mathematical object and its equality first, then relate
each executable representation to it. The guard cannot detect a fresh
hand-written list encoding. Review the actual types and equivalence theorems.

## Remaining boundaries

The legacy RDFS rule relations, other OWL profiles and parts of SHACL
validation still consume enumerations. The algebra also presents solution
mappings and bags as lists. Their observable equality is pointwise lookup
and multiplicity. The next proofs should show that each operator respects
those equalities, including ill-formed input and bounded-search outcomes
where applicable. A successful test run alone cannot establish that.

Run the [same test script](../tools/check-w3c-semantics.sh) and see the
[results and limits](20261212-w3c-semantics.md#reproduce-the-checks).
