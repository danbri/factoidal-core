# Where OWL RDF-Based rule results transfer

The [older bundle](../formal/lean4/L4Factoidal/OWL/RdfBased/Spec.lean)
and the [OWL 2 RDF-Based definitions](../formal/lean4/L4Factoidal/OWL/RdfBased/Rdf2004.lean)
use different judgements. Previously the header of the older module
claimed that every `RbEntails` result implied Definition 4.5. There
are three separate issues.

1. Truth of triples with totalised denotations does not imply coverage
   of a conclusion's vocabulary.
2. The rule assumptions require the typing of `owl:onProperties`
   unconditionally. The Recommendation makes support optional.
3. Eight fields of the rule assumptions use particular datatype
   properties or the value of an implementation's total literal map.
   A parameterised model has to justify them separately.

## A counterexample

In the old relation the empty graph entails

```turtle
<http://www.w3.org/TR/> rdf:type owl:Thing .
```

[`Legacy.assertion_iff`](../formal/lean4/L4Factoidal/OWL/RdfBased/LegacyLimits.lean)
shows precisely when the statement holds in an OWL 2 interpretation.
The subject IRI must be in its vocabulary. Every *resource* belongs to
`owl:Thing`, but there is no requirement for that particular *name*
to be available. The same module checks the syntax, constructs the
old entailment and refutes the new one in the [example model](20261222-owl-rdf-infinite-model.md).
This works under both RDF readings and either tuple setting.

A second counterexample concerns only the abstract parameters. The
substitute datatype map gives `xsd:boolean` and `xsd:integer` a common
value. The old rules assume disjointness for this pair. The example
shows why a theorem for arbitrary parameters needs an extra hypothesis.
Actual XSD boolean and integer value spaces are disjoint.

## What can be reused

The specification has no new dependency on executable rules. The proofs
below belong to clients.

| Module | Result |
|---|---|
| [LegacyVocabulary](../formal/lean4/L4Factoidal/OWL/RdfBased/LegacyVocabulary.lean) | Derives the old tables of classes, inclusions and properties. The `rdf:List` class proof needs the RDFS domain axiom for `rdf:first`. The property table uses the tuple option. |
| [LegacyConditions](../formal/lean4/L4Factoidal/OWL/RdfBased/LegacyConditions.lean) | Derives resource conditions from the tables. Lists the eight remaining datatype laws and proves sufficient conditions for three of them. |
| [LegacyScope](../formal/lean4/L4Factoidal/OWL/RdfBased/LegacyScope.lean) | Checks names against the premise and required vocabulary, including every `rdf:_n` with a positive decimal suffix. |
| [ResourceOrder](../formal/lean4/L4Factoidal/OWL/RdfBased/ResourceOrder.lean) | For resource triples, equal sets give equal ordered inputs to the rule procedure. The representation preserves blank-node identifiers. |
| [LegacyTransfer](../formal/lean4/L4Factoidal/OWL/RdfBased/LegacyTransfer.lean) | General transfer under explicit assumptions, plus unconditional soundness of the restricted checker for every supplied map with the tuple option enabled. |
| [EnumerationCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/EnumerationCheck.lean) | Refutes finite enumerations of a universal class for every map and either tuple setting. |

The restricted checker admits only IRIs and blank nodes in object
position. It runs a bounded number of rounds of the RDF-Based rule
generator. It keeps the premise and excludes new subproperty triples.
The `emptySubProp` rule can otherwise rely on datatype disjointness
even with no literal in sight. The soundness proof uses one blank-node
assignment throughout all rounds and all triples in a conclusion.
The checker is invariant under duplication and reordering of both
inputs. It does not assume that a failed search refutes entailment.

The enumeration checker uses the [infinity theorem](../formal/lean4/L4Factoidal/OWL/RdfBased/NegativeInfinity.lean).
Starting at `rdf:nil`, it works backwards through rest links with an
available first element. A fixed point is reached after at most the
number of eligible links. Lean proves equivalence to the existence of
a finite collection reading, including on cyclic and branching graphs.
A cycle with no exit to `rdf:nil` supplies no such reading. A second
rest link can supply one. The check accepts any finite length, repeated
elements and also the empty list.

## Catalogue replay

[OwlRdfRulesReview](../formal/lean4/Harness/OwlRdfRulesReview.lean)
visits every RDF-Based reasoning task in the pinned
[OWL catalogue](../third_party/testing/owl/all.rdf). The
[task table](test-results/owl-rdf-rule-transfer.tsv) includes every
test IRI and task type, status, answer category and reason. The graph
checkers do not receive labels or identifiers.

| Task | All | Parsed in this review | Resource graphs | Matches | Approved matches |
|---|---:|---:|---:|---:|---:|
| Consistency | 347 | 330 | 231 | 0 | 0 |
| Inconsistency | 128 | 114 | 53 | 1 | 0 |
| Positive entailment | 201 | 194 | 147 | 24 | 12 |
| Negative entailment | 23 | 22 | 11 | 0 | 0 |
| **Total** | **699** | **660** | **442** | **25** | **12** |

The 25 matches comprise 23 applications of the restricted rules,
`WebOnt-equivalentProperty-005` by the [shared restriction proof](20261222-owl-rdf-based-tables.md)
and `WebOnt-Thing-005` by the enumeration proof. No definite answer
disagreed with a label. All 25 answers survived reversal and duplication
of the presentations. The accepted proof routes start at parsed graphs.
The XML reader, catalogue extraction, base IRI and blank-node handling
and execution of the checks remain trusted.

The replay selects normative RDF/XML with no imported document context.
The checker tries two rounds, with all accepted positive answers
justified under the tuple-enabled interpretation. The shared restriction
and enumeration proofs hold also with that option disabled. Identifying
an IRI named `owl:imports` as the subject of a domain or range statement
does not itself require import resolution.

**674 tasks remain open in this replay.** In particular, the procedure
constructs no models for consistency or negative entailment. It does not
run the RL saturation engine or balanced refutation. The
[legacy probe scores](20261222-owl-compatibility.md) and the
[Direct DL scores](20261222-owl-direct-coverage.md) have different
hypotheses and may overlap these cases. They cannot be added together.

## Reproduction

From `formal/lean4` run

```sh
lake build L4Factoidal.SemanticsImports Harness.OwlCatalogue Harness.OwlProbe \
  L4Factoidal.OWL.RdfBased.Tests L4Factoidal.OWL.RdfBased.BalancedTests \
  L4Factoidal.OWL.RdfBased.LegacyTransferTests \
  L4Factoidal.OWL.RdfBased.EnumerationCheckTests
lake env lean Harness/OwlRdfRulesReview.lean > /tmp/owl-rdf-rules.log
grep $'^ROW\t' /tmp/owl-rdf-rules.log | cut -f2- | \
  diff -u ../../docs/test-results/owl-rdf-rule-transfer.tsv -
```

The combined regression build passed 664 Lake jobs. The 33 warnings
came from unchanged modules. The foundation gate and all 17 tests
passed with 203 independent modules and the previous 59 exceptions.
The reachability check still lists the same 30 unrelated modules.
All new modules are reachable.

The hygiene audit passed with 1,925 axiom reports. Two runs identified
the same 25 tasks. Of the 674 unknowns, 417 lack a derivation, 218
have a non-resource term, 26 lack normative RDF/XML, 12 involve imports
and one failed premise parsing. The TSV has 699 distinct pairs of test
IRI and task type.

Separately, the existing RL closure probe matched all 126 units in
`profile-RL.rdf`, including 102 Approved. Of those 102, it credited
60 consistency or negative answers without requiring a model. These
are regression results for the implementation.
