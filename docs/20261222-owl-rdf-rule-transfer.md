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
| [LegacyVocabulary](../formal/lean4/L4Factoidal/OWL/RdfBased/LegacyVocabulary.lean) | Derives the old tables of classes, inclusions and properties. The `rdf:List` class proof needs the RDFS domain axiom for `rdf:first`. The original property table includes the optional row. The proof also supplies the mandatory subset independently. |
| [LegacyConditions](../formal/lean4/L4Factoidal/OWL/RdfBased/LegacyConditions.lean) | Derives resource conditions from the tables. Lists the eight remaining datatype laws and proves sufficient conditions for three of them. |
| [LegacyScope](../formal/lean4/L4Factoidal/OWL/RdfBased/LegacyScope.lean) | Checks names against the premise and required vocabulary, including every `rdf:_n` with a positive decimal suffix. |
| [ResourceOrder](../formal/lean4/L4Factoidal/OWL/RdfBased/ResourceOrder.lean) | For resource triples, equal sets give equal ordered inputs to the rule procedure. The representation preserves blank-node identifiers. |
| [LegacyTransfer](../formal/lean4/L4Factoidal/OWL/RdfBased/LegacyTransfer.lean) | General transfer under explicit assumptions, plus soundness of the restricted checker for every supplied map and either tuple setting. |
| [EnumerationCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/EnumerationCheck.lean) | Refutes finite enumerations of a universal class for every map and either tuple setting. |

The restricted checker admits only IRIs and blank nodes in object
position. It runs a bounded number of rounds of the RDF-Based rule
generator. It keeps the premise and excludes new subproperty triples.
The `emptySubProp` rule can otherwise rely on datatype disjointness
even with no literal in sight. It also declines new assertions with
`owl:onProperties` as subject. The optional typing cannot enter through
an intermediate round. An explicit premise about this name remains
available. The soundness proof uses one blank-node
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

## Evidence independent of the tuple setting

The [combined client](../formal/lean4/L4Factoidal/OWL/RdfBased/ResourceEvidence.lean)
exports two theorems. `positive` gives Definition 4.5 entailment and
`inconsistent` refutes Definition 4.4 consistency. Both are quantified
over the parameterised datatype specification and the tuple setting.
The specification imports none of the rule generators, matchers or
catalogue machinery. Importing the client does not import the harness.
The client also proves that **the exact evidence route** is unchanged
by any presentation of the same triple sets, for both kinds of answer.
This property does not cover renaming blank nodes.

[ResourceLaw](../formal/lean4/L4Factoidal/OWL/RdfBased/ResourceLaw.lean)
describes implications between triples whose variables range over the
resource domain. Each law carries a proof for every interpretation
satisfying the tables and every valuation. Different names and different
variables can denote the same resource. The law sets comprise

* 83 [relation laws](../formal/lean4/L4Factoidal/OWL/RdfBased/RelationLaws.lean)
  including identity, extensional equivalence, disjointness, inclusion,
  domain and range. Equivalent properties have equal extensions.
  Substitution in an arbitrary position requires identity.
* 53 [property and class expression laws](../formal/lean4/L4Factoidal/OWL/RdfBased/PropertyLaws.lean)
  including inverse, symmetric, functional and transitive properties,
  complements and restriction comparisons. If P is a subproperty of Q,
  an existential restriction on P implies the corresponding restriction
  on Q. A universal restriction on Q implies the corresponding one on P.
* 15 [impossible combinations](../formal/lean4/L4Factoidal/OWL/RdfBased/ImpossibleBodies.lean).
  For example, `owl:someValuesFrom owl:Nothing` needs a corresponding
  `owl:onProperty` assertion and a member of that restriction to give
  this contradiction. A symmetric and asymmetric property can be empty.
  An edge supplies a contradiction.

[LawSearch](../formal/lean4/L4Factoidal/OWL/RdfBased/LawSearch.lean)
matches a requested triple against a law's conclusion, then looks for
every antecedent in the premise. It backtracks on a failed binding and
permits reuse of the same premise triple. Its proof turns a successful
match into a resource valuation extending the syntactic bindings.
Each goal triple needs at most one law in this procedure. Failure gives
no information about longer proofs. The shared blank-node assignment
comes from the satisfaction of the entire premise graph.

[ResourceClash](../formal/lean4/L4Factoidal/OWL/RdfBased/ResourceClash.lean)
uses 13 cases of the existing RL contradiction detector. The proofs
establish contradictions directly in RDF-Based interpretations. Four
other cases require a literal and are unreachable on this input class.
The checker does not assume RL closure. It distinguishes two positions
of a sequence from two possible first elements at a single position.
The controls are in [ResourceClashTests](../formal/lean4/L4Factoidal/OWL/RdfBased/ResourceClashTests.lean)
and [ResourceLawTests](../formal/lean4/L4Factoidal/OWL/RdfBased/ResourceLawTests.lean).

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
| Inconsistency | 128 | 114 | 53 | 30 | 29 |
| Positive entailment | 201 | 194 | 147 | 91 | 68 |
| Negative entailment | 23 | 22 | 11 | 0 | 0 |
| **Total** | **699** | **660** | **442** | **121** | **97** |

All 25 matches from the [initial transfer](https://github.com/danbri/factoidal-core/commit/9f9046495fac0c0b3c5586f661e205e28482473c)
retain their evidence routes. The two new searches and the RL
contradiction detector settle 94 more tasks. The vocabulary checker
adds two further entailments. The counts below assign
each task to its first successful route.

| Evidence | Matches |
|---|---:|
| Restricted legacy rules | 23 |
| [Shared restriction](20261222-owl-rdf-based-tables.md), `WebOnt-equivalentProperty-005` | 1 |
| Implication | 65 |
| Universal enumeration, `WebOnt-Thing-005` | 1 |
| RL clash | 19 |
| Impossible body | 10 |
| Vocabulary and empty expressions | 2 |

[VocabularyCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/VocabularyCheck.lean)
checks mandatory vocabulary facts and supplies a shared anonymous
witness for empty expressions. In `WebOnt-Nothing-002`, an empty
enumeration has the existing head `rdf:nil` and can use `owl:Nothing`
as its class. In `WebOnt-I5.8-011`, the ontology header has a witness
in the premise. The two datatype declarations follow from Table 3.3.

No definite answer disagreed with a label. The 121 matches include
97 Approved and 24 Proposed tasks. All 121 answers survived reversal
and duplication of the presentations. The proof routes start at parsed graphs.
The XML reader, catalogue extraction, base IRI and blank-node handling
and execution of the checks remain trusted.

The replay selects normative RDF/XML with no imported document context.
The restricted legacy checker tries two rounds. All accepted answers
are justified with the tuple option either enabled or disabled. Identifying
an IRI named `owl:imports` as the subject of a domain or range statement
does not itself require import resolution.

**578 tasks remain open in this replay.** In particular, the procedure
constructs no models for consistency or negative entailment. It does not
run the RL saturation engine or balanced refutation. The
[legacy probe scores](20261222-owl-compatibility.md) and the
[Direct DL scores](20261222-owl-direct-coverage.md) have different
hypotheses and may overlap these cases. They cannot be added together.

A [separate review of list existence](20261222-owl-rdf-name-models.md)
checks paired expectations on the same input graphs. A conflict between
two expectations gives no answer to either individual task. The
example model report has its own table and a substitute datatype map.

## Reproduction

From `formal/lean4` run

```sh
lake build L4Factoidal.SemanticsImports Harness.OwlRdfReplay Harness.OwlProbe \
  L4Factoidal.OWL.RdfBased.Tests L4Factoidal.OWL.RdfBased.BalancedTests \
  L4Factoidal.OWL.RdfBased.LegacyTransferTests \
  L4Factoidal.OWL.RdfBased.EnumerationCheckTests \
  L4Factoidal.OWL.RdfBased.ResourceClashTests \
  L4Factoidal.OWL.RdfBased.ResourceLawTests
lake env lean Harness/OwlRdfRulesReview.lean > /tmp/owl-rdf-rules.log
grep $'^ROW\t' /tmp/owl-rdf-rules.log | cut -f2- | \
  diff -u ../../docs/test-results/owl-rdf-rule-transfer.tsv -
python3 ../../tools/owl-catalogue-audit.py \
  --rdf-rule-table ../../docs/test-results/owl-rdf-rule-transfer.tsv
python3 ../../tools/test-owl-catalogue-audit.py RdfRuleCatalogue -v
lake env lean --run Harness/OwlProbe.lean profile-RL.rdf
```

The earlier regression build passed 435 Lake jobs. The 33 warnings
came from unchanged modules. The foundation gate and all 17 tests
passed with 203 independent modules and the previous 59 exceptions.
The reachability check still lists the same 30 unrelated modules.
All new modules are reachable.

The earlier hygiene audit passed with 1,382 axiom reports. The
[current review](20261222-owl-rdf-literals.md) retains all 119
previous matches. Of the 578 unknowns, 321 lack a derivation, 218
have a non-resource term, 26 lack normative RDF/XML, 12 involve imports
and one failed premise parsing. The TSV has 699 distinct pairs of test
IRI and task type. The independent catalogue audit checks those pairs,
the identifiers and statuses, the availability of normative RDF/XML
and whether each kind of evidence can establish the reported answer.
The audit tests exercise reordering, omissions, duplicate rows,
incorrect metadata and evidence for the wrong kind of task.

Separately, the existing RL closure probe matched all 126 units in
`profile-RL.rdf`, including 102 Approved. Of those 102, it credited
60 consistency or negative answers without requiring a model. These
are regression results for the implementation.
