# OWL 2 successors, answer tuples and missing headers, 22 December 2026

The [subsequent Direct DL review](20261222-owl-interpretations.md) updates the results and linked baseline below.

**The strict checks still fail.** The [pinned catalogue](../third_party/testing/owl/all.rdf)
has 711 reasoning tasks. The Direct DL selection has 411, of which 350
are Approved. The verified RDF/XML route gained 18 matches, including
14 Approved, since the [syntax comparison](20261222-owl-syntax-alignment.md).
The [per-task table](test-results/owl-direct-witness-baseline.tsv) records
all 411 tasks. No expected answers, source ontologies or labels changed.

| Direct DL selection or procedure | Matches | Unknown | Disagree | Approved matches |
|---|---:|---:|---:|---:|
| RDF/XML standalone | 176/411 | 235 | 0 | 150/350 |
| RDF/XML with family checks | 185/411 | 226 | 0 | 159/350 |
| RDF/XML with additional verified evidence | 257/411 | 153 | 1 | 228/350 |
| Same procedure, RDF/XML normative | 257/385 | 127 | 1 | 228/329 |
| Functional-Style Syntax normative | 103/103 | 0 | 0 | 78/78 |
| At least one normative form | 291/411 | 119 | 1 | 252/350 |
| Every normative form | 283/411 | 127 | 1 | 249/350 |
| Task and normative form pairs | 360/488 | 127 | 1 | 306/407 |

All rows have zero errors. Of the 257 matches, 237 hold for arbitrary
datatype maps, 14 require the numeric laws, three the string laws and
one each the disjointness, floating-point and time laws. Of the 103
Functional-Style Syntax matches, 73 hold for arbitrary maps. Scope,
appropriate shared vocabulary and faithful reading of the serialisations
are premises. The [comparison of the 77 paired documents](test-results/owl-direct-alignment.tsv)
is unchanged. No result transfers from one form to another merely because
they share a test identifier.

The new results concern the review clients. The [broader compatibility
run](20261222-owl-compatibility.md) measured 45/411 for the public checked
route and 410/411 for the experimental DL procedure. No new scores are
claimed here for those procedures, RDF-Based reasoning, 2004 OWL or
the full 2009 language. Profile labels overlap. In the new RDF/XML run
102/114 EL-labelled tasks, 76/81 QL-labelled tasks and 105/120 RL-labelled
tasks match. These are Direct DL results on labelled inputs.

## What the 18 new matches establish

[OWL.Spec](../formal/lean4/L4Factoidal/OWL/Spec.lean) imports the model
theory. Search bounds, row order, candidate construction, response policy
and test selection belong to clients. The following arguments use the
[2012 Direct Semantics](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/).
The test identifiers below describe observations and are absent from
the decision procedures.

| Newly answered tasks | Reason |
|---|---|
| I4.5-002, maxCardinality-001 | Two contradictions, one from an inverse edge and one from three provably distinct successors |
| I5.2-004 and -006 entailments, Restriction-005-direct, description-logic-207 entailment, equivalentClass-004 | Five pointwise entailments |
| I5.2-005 and -006 consistency, description-logic-207 consistency | Three verified one-object interpretations |
| Restriction-003 and -004 | Two interpretations with empty ordinary extensions |
| I5.8-002 and -004 consistency, I5.8-005 and -007 non-entailment | Two integer models and two countermodels |
| I5.21-002 | Pairwise disjointness from unequal string values and a shared upper bound |
| someValuesFrom-003 | An anonymous path with a single assignment for the entire conclusion |

Two already answered tasks, Consistent-but-all-unsat and
owl2-rl-invalid-unionof, now receive empty-extension evidence at an
earlier stage. All earlier matches were retained without adding a map
assumption to any arbitrary-map result.

* [DirectBooleanClasses](../formal/lean4/L4Factoidal/OWL/DirectBooleanClasses.lean)
  proves that a universal restriction holds vacuously without successors.
  When the filler is empty everywhere in that interpretation, the converse
  holds. The local class called Nothing in I5.2 is ordinary. Its emptiness
  follows from incompatible bounds on the same property. The client
  proves that fact before rewriting the universal. Its bounds are eight
  expression levels, 128 axioms, 128 atom occurrences and eleven distinct
  atoms, up to 2,048 truth assignments. The singleton search can propose
  extensions by evaluating compound descriptions and must recheck all
  axioms, including those whose truth may have changed.
* [DirectDistinctSuccessors](../formal/lean4/L4Factoidal/OWL/DirectDistinctSuccessors.lean)
  counts objects only with evidence of distinct denotations. The client
  checks groups and pairwise inequalities, with an incomplete search for
  sufficient subsets. [DirectSuccessorPath](../formal/lean4/L4Factoidal/OWL/DirectSuccessorPath.lean)
  allows repeated objects in a sequence. Its client checks that one
  assignment of levels witnesses all the requested edges. It does not
  infer a cycle from the possibility that some objects coincide.
* [NumericEnumeration](../formal/lean4/L4Factoidal/OWL/NumericEnumeration.lean)
  relates an injection of integers to distinct data values over an
  arbitrary data domain. The client tries five placements of a finite
  block and can omit a specified value. Bounds are checked by convexity,
  without materialising all the integers. [DirectDataUniqueness](../formal/lean4/L4Factoidal/OWL/DirectDataUniqueness.lean)
  characterises a maximum of one by equality of qualifying data values.
  The disjointness client checks every pair and recognises untagged
  plain literals with the same value as a string.

## Input failures and the disagreement

Of 153 unknowns, 26 lack a normative RDF/XML input, 20 lack a required
mapping and 107 are open after mapping. The [header review](../formal/lean4/Harness/OwlHeaderReview.lean)
reads 385 required document roles. This count happens to equal the
number of tasks with normative RDF/XML. Roles and tasks are counted
separately. One document failed RDF/XML parsing. For six other documents
affecting seven tasks, [MappingHeaderFailure](../formal/lean4/L4Factoidal/OWL/MappingHeaderFailure.lean)
excludes a derivation under the stated retrieval conditions.

* I5.5-005 lacks an ontology type in both inputs. The conclusion of
  description-logic-663 also lacks one.
* miscellaneous-001 has no unique Table 4 match.
* For miscellaneous-002 and -011 a required import blocks the family.

[Mapping §§3.1.1–2](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/)
permits an imported graph without a header to be included. Where inclusion
could change the candidates, the checker cannot infer failure solely from
ambiguity before inclusion. The executable checks work on finite graph
sets. Their theorems concern parsed graphs. Other reader refusals remain
inconclusive. None of these findings supplies an answer to a reasoning task.

The [909 review](20261214-owl-direct-909.md) again verified the singleton
model on 38 distinct structural axioms. The Extracredit label calls the
ontology inconsistent. The audit continues to record the disagreement.

## Editions and queries

[ToolConformance](../formal/lean4/L4Factoidal/OWL/ToolConformance.lean)
models the publication obligation and query recommendations shared by
[2009](https://www.w3.org/TR/2009/REC-owl2-conformance-20091027/) and
[2012](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/).
The first edition's §2.3 made features absent from XSD 1.0 optional until
XSD 1.1 Part 2 became a Recommendation on 5 April 2012. Its references
then switched to XSD 1.1. The second edition has only the new reference.
This does not grant datatype support to any particular implementation.
The [key clauses](20261222-owl-key-editions.md) remain edition-specific.

[DirectQueryAnswers](../formal/lean4/L4Factoidal/OWL/DirectQueryAnswers.lean)
gives a scoped set of named-individual and literal tuples for all-free
class, object and data assertion queries. Substitution preserves scope
and yields a finite set of axioms. One tuple must work across all premise
models, with one anonymous assignment for the whole goal in each model.
Co-denoting terms can be exchanged without identifying their syntax.
[DirectModelTests](../formal/lean4/L4Factoidal/OWL/DirectModelTests.lean)
shows that every model can have a class member while no individual name
is a guaranteed answer.

Checking only selected tuples requires a coverage argument for completeness.
The proof separates this from the checker returning Unknown or Error. The
warning recommendation applies when Unknown is possible. The RL/RDF
completeness recommendation depends on use of the rules, both documents
being RL and the PR1 conditions. This work does not implement a general
query evaluator or a SPARQL entailment regime.

## Reproduction

Run the following from `formal/lean4`. The full repository script also
covers many unrelated targets.

```sh
lake build L4Factoidal.SemanticsImports Harness.OwlCatalogue Harness.OwlProbe \
  L4Factoidal.OWL.NominalWitnessTests L4Factoidal.OWL.AxiomAlignment \
  L4Factoidal.OWL.MappingHeaderFailureTests L4Factoidal.OWL.DirectModelTests \
  L4Factoidal.OWL.ToolConformanceTests L4Factoidal.OWL.FiniteVerificationTests \
  L4Factoidal.OWL.VerifiedDirectTests L4Factoidal.OWL.VerifiedNominalTests \
  L4Factoidal.OWL.EdgeClashTests L4Factoidal.OWL.ObjectBoundClashTests \
  L4Factoidal.OWL.SuccessorPathCheckTests L4Factoidal.OWL.StringDisjointCheckTests \
  L4Factoidal.OWL.BooleanClassCheckTests L4Factoidal.OWL.IntegerRangeWitnessTests \
  L4Factoidal.OWL.ProfileRefinement L4Factoidal.OWL.StructureFromRdf \
  L4Factoidal.OWL.MappingDocument L4Factoidal.OWL.FunctionalSyntax \
  L4Factoidal.OWL.ReadingComparison L4Factoidal.JSON.Serialize
lake env lean Harness/OwlHeaderReview.lean
lake env lean Harness/OwlDirectModelReview.lean
lake env lean Harness/OwlDirectExamples.lean > /tmp/owl-structural.log
lake env lean Harness/OwlMappingReview.lean > /tmp/owl-mapping.log
python3 ../../tools/owl-witness-audit.py --log /tmp/owl-mapping.log \
  --min-correct 257 --min-approved 228 \
  --preserve ../../docs/test-results/owl-direct-witness-baseline.tsv
cat /tmp/owl-structural.log /tmp/owl-mapping.log |
  python3 ../../tools/owl-syntax-audit.py --log - --tsv |
  diff -u ../../docs/test-results/owl-direct-alignment.tsv -
```

Both `owl-witness-audit.py --strict` and `owl-syntax-audit.py --strict`
return nonzero on those logs. The regression checks preserve previously
matched tasks while the strict checks require every answer to match.
