# W3C semantics in Lean 4, 12 December 2026

> Historical review through 12 December. See [the 13 December update](20261213-semantics.md)
> for the current RDF editions, SPARQL joins, OWL lists and SHACL paths.

The starting point was [7e814731](https://github.com/danbri/factoidal-core/commit/7e814731cd8b4588322f1d1a0fb59ee5a2d82a11).
The changes through `a85a064d` repair the audit examples and establish several
links between independent definitions and public answers. The main compatibility
change is that **OWL Direct entailment can now return unknown for inputs that
previously received a positive answer**. An application must handle all three
outcomes.

The [graph semantics follow-up](20261212-graph-semantics.md) separates
sets of triples from finite enumerations in the RDF, RDFS, OWL Direct,
SPARQL BGP and SHACL instance work. It documents the changes since
`b1538690`, including the admission and path regressions.

## Reproduce the checks

Use Lean 4.33.1 as pinned in the project. From the repository root initialise
the two fixture repositories.

```sh
git submodule update --init third_party/testing/w3c third_party/testing/shacl
```

With `formal/lean4` as the working directory, run the
[check script](../tools/check-w3c-semantics.sh).

```sh
bash ../../tools/check-w3c-semantics.sh > /tmp/factoidal-w3c.log 2>&1
```

The script builds the affected modules, checks their proofs and guards, and
runs the following suites. It checks the counts against the pinned fixtures
and fails on missing manifests, unscored cases, budget overruns and unexpected
scores. Use the exit status as well as the individual totals. The fixture
revisions were `ec2ba15e` for rdf-tests and `08adb377` for data-shapes.
The OWL catalogue is tracked in this repository.

| Suite | Passed / scored | What ran |
|---|---:|---|
| RDF 1.1 semantics | 48 / 48 | rdf-mt |
| RDF 1.2 semantics | 29 / 29 | rdf-semantics |
| SPARQL 1.1 Query | 353 / 353 | Reference evaluator |
| SPARQL 1.1 Query, second run | 353 / 353 | Shipped evaluator selection |
| SPARQL 1.1 Update | 157 / 157 | Update manifest |
| OWL 2 RL | 126 / 126 | Closure only, 91 cases scored by test type |
| SHACL 2017 Core and SPARQL | 98 / 98 and 22 / 22 | Full report comparison |
| SHACL 1.2 Core and SPARQL | 138 / 138 and 25 / 25 | Full report comparison |

All these runs reported zero failures, skips and unsupported outcomes. The
two Query runs cover the same tests. Of 237 SELECT and ASK queries routed
through the shipped evaluator, 234 used the backend and three used its
reference fallback. The OWL count includes 102 / 102 approved RL units,
eight proposed units and 16 others. No closure hit the cap. This catalogue
measures the RL engine. The Direct operation has separate source checks.

The expanded Lake build completed 540 jobs. From the repository root,
these additional checks inspect the source, the captured axiom reports and
the registry.

```sh
python3 tools/lean-hygiene-audit.py --build-log /tmp/factoidal-w3c.log
python3 tools/lean-registry-audit.py
python3 tools/lean-unbuilt-modules.py --gate
```

The hygiene audit passed on 2,519 Lean sources and 1,402 axiom reports
including replays. The partial definition count stayed at the baseline of
146. The registry found theorem names for 50 of 52 RL rule IDs. The two
recorded gaps remain `cls-maxqc3` and `cls-maxqc4`. The final command
exits 1 for 30 unrelated modules unreachable from Lake roots. Comparing
the list with the starting commit gave the same 30 names. All 26 added
modules are reachable. This was a targeted build. The whole project,
Wasm dispatch and a rebuilt npm package have yet to be tested together.

## Where to review the claims

[SemanticsImports](../formal/lean4/L4Factoidal/SemanticsImports.lean)
checks Lean's resolved transitive imports of the new RDF, BGP and SHACL
instance specifications against a short list. Experimental imports of
the RDF entailment engine and the list-backed graph module failed that
check. This guard helps reviewers spot new dependencies. It cannot compare a definition to the W3C text.

### RDF and RDFS

* [Spec11](../formal/lean4/L4Factoidal/RDF/Spec11.lean) gives truth and
  entailment for the RDF 1.1 syntax fragment under a fixed datatype map,
  following [RDF 1.1 Semantics §§7–9](https://www.w3.org/TR/2014/REC-rdf11-mt-20140225/).
  Values share one carrier. Type membership for a recognised datatype is
  equivalent to value-space membership. An ill-typed literal makes its
  triple false. [Examples](../formal/lean4/L4Factoidal/RDF/Spec11Examples.lean)
  include a model, a non-consequence and an invalid XML character in a string.
* [Refinement](../formal/lean4/L4Factoidal/RDF/Spec11Refinement.lean)
  proves `rdfD1` with one shared witness and proves sound boolean value
  substitution. Recognition now controls value comparison for booleans,
  floats, doubles and JSON. Simple entailment still distinguishes
  `"1"^^xsd:boolean` and `"true"^^xsd:boolean`.
* The former range rule rejected integer 25 in a decimal range because the
  datatype IRIs differed. [RdfsNumericWitness](../formal/lean4/L4Factoidal/Unified/RdfsNumericWitness.lean)
  proves consistency of that example under the existing selected conditions.
  [Spec11Range](../formal/lean4/L4Factoidal/RDF/Spec11Range.lean) proves
  detected clashes impossible in models when the family classifier respects
  overlap. [The concrete detector theorem](../formal/lean4/L4Factoidal/RDF/Spec11RangeExamples.lean)
  discharges the hypotheses for strings, language strings and booleans.
  It is one-way. In particular the executable detector still misses the
  XML character restriction on strings. The numeric witness uses the older
  theory. A complete numeric datatype map for Spec11 remains open.
* Full closedness now ranges over predicates on triples. `proper_closed_set`
  gives a non-trivial witness. The recogniser rejects `rdf:_0`, `rdf:_01`
  and `rdf:_foo`. [RDFS.goal_seed_iff](../formal/lean4/L4Factoidal/RDFS/ContainerSlice.lean)
  covers the selection of axioms for each goal triple.
  Sufficiency of the finite slice for arbitrary RDFS derivations is open.
  A separate RDF 1.2 interpretation with the draft's triple-term conditions
  is also open.

### OWL

* [AtomicEntailment](../formal/lean4/L4Factoidal/OWL/AtomicEntailment.lean)
  and [ReasonDl](../formal/lean4/Wasm/Ops/ReasonDl.lean) require admission
  of both default graphs. `owlEntailsJson_sound` covers positive structural
  derivations, checked premise contradictions and checked countermodels.
  The text theorem assumes successful parsing. Admission and search are
  incomplete. The annotation-domain probe formerly gave `false`, then
  `true` after adding an unsupported object-property assertion. It now
  gives `false`, then `null`. A subclass chain still gives `true`.
* [The RDF-Based conditions](../formal/lean4/L4Factoidal/OWL/RdfBased/Spec.lean)
  now include both directions of [Table 5.9](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#table-semcond-eqdis).
  The bundle has a model. Equating Thing and Nothing is unsatisfiable.
  These are selected conditions from the Recommendation.
* [RL cls-oo](../formal/lean4/L4Factoidal/OWL/RLRules.lean) requires one
  complete list ending in rdf:nil. The scanner and indexed evaluator have
  controls for complete, dangling and cyclic lists. Further work includes
  other member-based rules and the separate Unified Horn and SPARQL-RL
  encodings, which still accept reachable prefixes.

### SPARQL

* [BgpSpec](../formal/lean4/L4Factoidal/SPARQL/BgpSpec.lean) defines exact
  domains and counts distinct blank-node assignments before rewriting
  ([§18.3.1](https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#BGPsparql)).
  [witness_iff_returned](../formal/lean4/L4Factoidal/SPARQL/BgpLowering.lean)
  proves pointwise agreement with returned bindings for corresponding
  patterns. The reserved tag contains a colon outside VARNAME. Direct AST
  callers must respect this separation. The v1 attestation policy retains
  its earlier refusal for potential collisions.
* [The two-witness example](../formal/lean4/L4Factoidal/SPARQL/BgpSpecTests.lean)
  checks both answers for `_:x <urn:p> ?_bnode_x` and rules out dropping
  one copy. [BgpAnswers](../formal/lean4/L4Factoidal/SPARQL/BgpAnswers.lean)
  proves exact multiplicities for the reference BGP scan under the
  stated correspondence and input conditions. General JOIN remains open.
  [Projection](../formal/lean4/L4Factoidal/SPARQL/ProjectionTheorems.lean)
  preserves each input position and the resulting multiplicities. It rejects
  changing `[a,a,b]` to `[a,b,b]` and rejects reversing two distinct rows.
  This result takes the sequence from the preceding ordering stage.
* The harness selects the effective boolean value rules by edition. With
  `EvalEnv.ebvVersion := .v11`, negating a malformed boolean succeeds.
  The default remains `.v12`, where the operand raises an error. Conjuncts
  reading the edition use an environment-aware evaluator. This can reduce
  use of the storage fast path. The edition option concerns EBV alone.
  The expanded build also checks that the two storage permutation proofs
  in `PackSpecInputTheorems` and `Dataflow.Instances` preserve the edition
  when replacing the dataset in an evaluation environment.

### SHACL

[InstanceSpec](../formal/lean4/L4Factoidal/SHACL/InstanceSpec.lean) follows
[SHACL subclass paths](https://www.w3.org/TR/2017/REC-shacl-20170720/#dfn-shacl-subclass)
through RDF nodes. The regression `:a a _:k . _:k rdfs:subClassOf :C .`
now succeeds. [Theorems](../formal/lean4/L4Factoidal/SHACL/ShaclTheorems.lean)
cover both scan and index lookup and the class path bound. Repeated
first edges no longer hide a second hop in `p+` and `p*`. Exclusive choice
and qualified counts are expressed independently of report collection.
General shape conformance still has a nesting budget and shares some
decoding, lexical and path helpers. A sufficient bound for every acyclic
shape remains open.
