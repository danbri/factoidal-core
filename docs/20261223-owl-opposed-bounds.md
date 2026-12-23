# OWL 2 restrictions, complements and the missing list, 23 December 2026

[Compatibility review](20261222-owl-compatibility.md) ·
[Independent specifications](20261222-specification-imports.md) ·
[Direct input checks](20261223-owl-checked-mapping.md) ·
[Previous RDF-Based results](20261223-owl-rational-lists.md)

The six Approved WebOnt-I5.2 cases have six consistency questions and
three entailment questions. The [catalogue](../third_party/testing/owl/all.rdf#L13750)
supplies RDF/XML and specifies both Direct and RDF-Based Semantics.
All nine have matching [OWL 2 DL Direct results](test-results/owl-checked-mapping.tsv)
under both readings of Mapping Table 5. The mention of OWL Lite in the
test descriptions refers to the construction, never to a score for
the 2004 specification.

| WebOnt-I5.2 | RDF-Based consistency | RDF-Based conclusion |
| --- | --- | --- |
| 001 and 002 | Both have models | 002 entails `:Nothing owl:equivalentClass owl:Nothing` |
| 003 and 004 | Both have models | 004 entails `:notA owl:complementOf :A` |
| 005 and 006 | Both have models | 006 has a countermodel to `:AorB owl:unionOf (:A :B)` |

The first two entailments include the class declarations and anonymous
ontology headers in the supplied conclusions. The third is a disagreement
with the positive label. The distinguishing question is whether a list
of the **original** two classes exists.

## Independent specification

[OpposedLaws](../formal/lean4/L4Factoidal/OWL/RdfBased/OpposedLaws.lean)
uses the [2012 RDF-Based Semantics](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/),
especially Tables 5.4, 5.6, 5.8 and 5.9.

1. Every member of the local class `:Nothing` would need at least one
   and at most zero `:p` successors. The extension is empty. The two
   class IRIs may still denote distinct resources. The general proof
   also covers an excessive lower bound on a subproperty and exact
   cardinalities on either side.
2. Membership in `:A` requires a `:q` successor in `owl:Thing`.
   Membership in `:notA` requires every `:q` successor to belong to
   the empty class. These conditions are complementary. The same
   reasoning applies to the other two pairs with properties `:r`
   and `:s`.
3. The premises describe `:notAorB` as the intersection of `:notA`
   and `:notB`. Thus in every premise model, for every resource,
   membership in `:AorB` is equivalent to membership in `:A` or `:B`.

[OpposedUnion.source_iff](../formal/lean4/L4Factoidal/OWL/RdfBased/OpposedUnion.lean)
starts from statements in an RDF 2004 graph and the numeric meanings of
the two bounds. The original list witnesses the intersection of the
complements. For the nine statements of the conclusion to hold in this
model it is necessary and sufficient that **some** resource represent
the ordered sequence of the denotations of `:A` and `:B`. The premise
already supplies the vocabulary and an ontology witness. The three
conclusion blank nodes have their own assignment.

The extra sequence condition in informative Table 8.1 would suffice.
`with_sequences` makes that assumption explicit. The ordinary
entailment check uses Definitions 4.2–4.5 without that condition.

This distinction changed between editions of OWL. The
[Working Group's account in §9](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Appendix:_Changes_from_OWL_1_.28Informative.29)
explains why the OWL 1 comprehension principles ceased to be normative.
It reports that imposing the complete set of comprehension conditions
together with the OWL 2 semantic conditions leads to inconsistency
([Issue 119](https://www.w3.org/2007/OWL/tracker/issues/119)).
The conditional proof uses only sequence existence. It makes no claim
that the complete set is consistent or that the 2004 OWL results have
been reproduced.

## Model and executable checks

[OpposedUnionInput.entails_iff](../formal/lean4/L4Factoidal/OWL/RdfBased/OpposedUnionInput.lean)
checks the numeral meanings at the joint datatype map and lifts the
criterion to entailment. Every premise model must have a sequence.
The choice of sequence can depend on the model.

The [witness](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/OpposedCarrier.lean)
interprets all four user properties by the empty relation, and the
existential classes by the empty class. The universal restrictions
denote the universal class. Two consecutive entries denoting that
class supply the list of complements. The interpretation permits two
different restrictions on the same property, so `owl:onProperty` is
not inverse functional here. Its changed extension is checked against
the property tables as well as the restriction, class and datatype
conditions.

In this interpretation the [list invariant](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/OpposedClassTail.lean)
says that if one entry denotes the empty class and a next entry
exists, that entry denotes the class of properties. The two requested
operands both denote the empty class. Hence no assignment to the
conclusion blank nodes can work. This is a fact about the witness.
RDF collections in general may repeat an entry.

* [OpposedModel.positive](../formal/lean4/L4Factoidal/OWL/RdfBased/OpposedModel.lean)
  pairs a premise model with the
  [entailment check](../formal/lean4/L4Factoidal/OWL/RdfBased/OpposedConclusion.lean)
  at the same settings, as required by
  [Conformance §3.1.2.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/).
* [OpposedTailCheck.checkGraphs_sound](../formal/lean4/L4Factoidal/OWL/RdfBased/OpposedTail.lean)
  gives both consistency and non-entailment. It quantifies over all
  RDF 2004 preimages of the accepted pair of graph projections. Both
  supported RDF 2004 readings and both choices of multiple-property
  support are covered, subject to the
  [joint datatype assumptions](20261222-owl-rdf-expanded-model.md#quantifiers-and-assumptions),
  including two distinct admissible canonical XML forms.
* [FiniteGraph.lift₂](../formal/lean4/L4Factoidal/RDF/FiniteGraph.lean)
  requires an invariance proof for each argument. Changing the order
  or repeating statements in either input leaves these results unchanged.
  A collection's order is encoded by `rdf:first` and `rdf:rest` edges.

The [replay](../formal/lean4/Harness/OwlRdfJointReview.lean) uses the
same graph checks on every applicable input. The RDF/XML reader, IRI
resolution and projection remain implementation dependencies. The
[catalogue tests](../tools/test-owl-catalogue-audit.py) independently
inspect the XML, labels and Direct evidence. No source documents or
expected answers have changed.

## Results

Nine of the 699 [joint rows](test-results/owl-rdf-joint-models.tsv)
changed. Eight Approved tasks now match and one has a countermodel.
The joint checks supply 339 matches and
[rule transfer](test-results/owl-rdf-rule-transfer.tsv) supplies 170.

| RDF-Based evidence | Matches | Disagreements | Unresolved |
| --- | ---: | ---: | ---: |
| Graph projections | 509 | 34 | 156 |
| Approved projections | 383 | 23 | 94 |
| Including exact RDF/XML results | 513 | 34 | 152 |
| Also following reachable supplied imports | 521 | 34 | 144 |
| Also using tolerant Functional Syntax for the 26 single-form tasks | 526 | 34 | 139 |
| Approved with all three additions | 391 | 23 | 86 |

The projection matches comprise 251 consistency, 111 inconsistency,
132 positive and 15 negative entailment tasks. All matching entailments
have the required model evidence. There are 96 unresolved consistency
tasks, 14 unresolved inconsistencies without normative RDF/XML, 38
unresolved positive entailments and eight unresolved negative entailments.

## Reproduction

From `formal/lean4` with the pinned toolchain, run
`bash ../../tools/check-w3c-semantics.sh` for the full suite. To run
the relevant checks alone, use

```sh
lake build L4Factoidal.SemanticsImports Harness.OwlRdfReplay \
  L4Factoidal.OWL.RdfBased.OpposedCheckTests \
  L4Factoidal.OWL.RdfBased.OpposedConclusionTests \
  L4Factoidal.OWL.RdfBased.OpposedTailTests \
  L4Factoidal.OWL.RdfBased.OpposedUnionInput
lake env lean Harness/OwlRdfJointReview.lean
```

From the repository root, the strict graph audit fails while any
disagreement or unresolved task remains. At this checkpoint there
are 190 outstanding tasks, including 117 Approved.

```sh
python3 -I tools/owl-catalogue-audit.py --strict-rdf \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv
```

## Verification at this checkpoint

The final targeted build checked 410 targets across RDF, RDFS, OWL,
the two Direct DL interfaces, the selected SPARQL checks and their
dependencies. All 5,776 axiom reports used only standard Lean axioms.
The 44 new OWL guards cover models, positive results and missing-list
countermodels, including duplicate and reordered presentations.
The 699-row replay changed only the nine rows above. The separate
rational-number replay passed for both original cases and both
controls. All 239 OWL audit tests and 17 foundation tests passed.

The strict Direct and RDF-Based compatibility audits still fail.
The tail recursion audit reports the same 102 declarations as at the
preceding checkpoint.
The [RDF and SPARQL review](20261223-rdf-merge.md) describes the
related proof and import changes. The complete W3C script, including
storage backend composition and the non-OWL replays, was not run to
completion.
