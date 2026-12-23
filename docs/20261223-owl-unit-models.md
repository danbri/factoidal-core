# Counting one successor in OWL, 23 December 2026

[Compatibility review](20261222-owl-compatibility.md) ·
[Earlier exact counts](20261223-owl-exact-cardinality.md) ·
[Independent specifications](20261222-specification-imports.md)

## A count and a resource are different claims

In `WebOnt-cardinality-002` the two superclass restrictions require at
least one and at most one value of a property. Together these imply an
exact count of one. The [Direct Semantics proof](../formal/lean4/L4Factoidal/OWL/DirectExactBounds.lean)
establishes the correspondence in both editions. The Direct test passes.

The RDF/XML conclusion additionally requires a resource with both an
`owl:onProperty` edge and an `owl:cardinality` edge. In the
[2012 RDF-Based Semantics](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/),
Table 5.6 constrains the extension of a restriction when the edges
exist. Table 5.3 permits an empty extension for `owl:cardinality`.
The [general graph theorem](../formal/lean4/L4Factoidal/OWL/RdfBased/ExactBounds.lean)
isolates the missing existence assertion. Section 9 discusses the
change in the status of comprehension since OWL 1.

[IdentityBounds](../formal/lean4/L4Factoidal/OWL/RdfBased/IdentityBounds.lean)
applies to every interpretation satisfying the tables. Each resource
has one identity successor, itself. Under an `owl:onClass` qualifier
the count is one inside the class and zero outside it. The proof
compares these counts with an arbitrary bound for minimum, maximum
and exact restrictions. This also explains the contradiction from
[two rows of informative Table 8.4](20261222-owl-comprehension-scope.md#table-84-alone).
No such extra assumption is used for catalogue credit.

## The model and its checker

[UnitExistence](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/UnitExistence.lean)
uses the [joint datatype map](20261222-owl-rdf-expanded-model.md#quantifiers-and-assumptions)
with its external parameters and `XmlPair`. It interprets the fresh
property by identity. RDF-Based Semantics permits distinct names to
denote the same resource. The two bound nodes can both denote
`owl:Thing`. Only that class carries the `owl:onProperty` link.
The model assigns the value one there and assigns other nonnegative
integers to a class without that link. This keeps the interpretation
of the cardinality predicate inverse functional without making it
functional.

| RDF-Based case | Premise model | Conclusion |
|---|---|---|
| `WebOnt-cardinality-002`, Approved | Both bounds hold on identity | The required exact-count edge is absent |
| `WebOnt-cardinality-006`, Proposed | The two bounds form a two-cell intersection | The singleton intersection needs an exact-count edge |
| `WebOnt-equivalentClass-005`, Approved | Two subclasses of an exact-one restriction can be universal and empty | They need not be equivalent. A separate model satisfies the proposed equivalence |

The first two cases are disagreements with the positive labels under
the stated interpretation conditions. The third is a negative match.
The [checker](../formal/lean4/L4Factoidal/OWL/RdfBased/UnitModelCheck.lean)
tries assignments and proves invariance under changes preserving
triple membership. The [soundness proofs](../formal/lean4/L4Factoidal/OWL/RdfBased/UnitModel.lean)
quantify over all compatible RDF 2004 graph readings, both tuple settings
and both RDF readings. The [kernel tests](../formal/lean4/L4Factoidal/OWL/RdfBased/UnitModelProofTests.lean)
use the full triple sets. Separate [parser controls](../formal/lean4/L4Factoidal/OWL/RdfBased/UnitModelCheckTests.lean)
exercise relative IRIs and collection syntax. The parser remains part
of the implementation.

## Plain literals

In `WebOnt-I5.1-001` the two blank nodes have the same inverse-functional
state code, `"KS"`. They must denote the same resource. The population
and state bird can therefore be asserted together. The
[premise witness](../formal/lean4/L4Factoidal/OWL/RdfBased/BlankKeyModel.lean)
assigns the blank nodes the shared value. Consistency holds for every
compatible projection preimage. The [entailment check](../formal/lean4/L4Factoidal/OWL/RdfBased/PlainXmlCheck.lean)
uses the original RDF/XML literal spellings. As in the
[previous three cases](20261223-owl-exact-cardinality.md#plain-literals),
an alternative typed reading gives the same projection and can fail
to entail the decoded target. The implementation can miss a witness
when the conclusion uses a different blank-node label.

## Results

| OWL 2 RDF-Based scope | Matches | Disagreements | Unknown |
|---|---:|---:|---:|
| Graph projections | 494/699 | 30 | 175 |
| Approved graph projections | 370/500 | 19 | 111 |
| Including exact RDF/XML evidence | 498/699 | 30 | 171 |
| Approved including exact RDF/XML evidence | 371/500 | 19 | 110 |

The [rule](test-results/owl-rdf-rule-transfer.tsv) and
[joint](test-results/owl-rdf-joint-models.tsv) reviews supply 170 and
324 distinct matches. All 130 positive matches have a premise model.
All eleven negative matches have a model of the non-conclusion.
The remaining graph tasks include 96 with non-resource terms outside
the supported proofs, 40 with no evidence, 26 without normative
RDF/XML, 12 needing import context and one premise parse failure.
The [document review](test-results/owl-rdf-plain.tsv) adds four
positive matches, all previously unknown on projections.

## Verification

`tools/check-w3c-semantics.sh` includes the Lean targets and checks the
replayed ledgers. From the repository root the following commands
check the saved evidence. The strict checks return 1 while obligations
remain outstanding.

```sh
python3 -I tools/test-owl-catalogue-audit.py
python3 -I tools/test-owl-plain-audit.py
python3 -I tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv --strict-rdf
python3 -I tools/owl-plain-audit.py --strict-documents
```
