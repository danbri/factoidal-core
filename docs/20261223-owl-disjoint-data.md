# Three readings of a disjoint data property group

23 December 2026

The [W3C test](../third_party/testing/owl/all.rdf#L3623)
`New-Feature-DisjointDataProperties-002` uses the same text, “Peter
Griffin”, with three data properties. The properties are pairwise
disjoint. If Peter and Petre denoted the same individual, the pair
consisting of that individual and the text value would belong to both
`hasName` and `hasZip`. This contradicts disjointness. The argument
works for each of the three pairs of subjects.

| Interpretation | Must the subjects be distinct? | What about the conclusion? |
| --- | --- | --- |
| OWL 2 Direct, 2009 and 2012 | Yes | The structural axiom `DifferentIndividuals` follows. |
| OWL 2 RDF-Based, 2012 interpretation tables | Yes, with all three `owl:differentFrom` statements | A model of the premise can lack the list required by the RDF conclusion. |
| RDF-Based with sequence comprehension | Yes | The ordered sequence exists and the complete group graph follows. |
| OWL 2 RL/RDF rules, Tables 3–9 | Yes, and `owl:sameAs` between any pair is impossible | Even one explicit `owl:differentFrom` statement can be absent. The group graph can be false too. |

These statements are about the formalised conditions. A disagreement
with an Approved test calls for review of the formalisation and of the
applicable W3C text. The expected answer and its status are unchanged.

## Direct Semantics

[DirectDisjointData](../formal/lean4/L4Factoidal/OWL/DirectDisjointData.lean)
proves the result for a group of arbitrary length using
[Direct Semantics Tables 7 and 10](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/).
It uses the common mapped **value**. The literals need not have identical
lexical forms. One assignment interprets all anonymous individuals in
the assertions. No unique name assumption is used.

[The structural test](../formal/lean4/L4Factoidal/OWL/DirectDisjointDataTests.lean)
transcribes the seven premise axioms and one conclusion axiom,
checks scope with the string laws, and proves consistency and entailment
in both editions. Its control keeps only the two adjacent disjointness
pairs. An interpretation can then identify Peter and Petre.
The test assumes these structural inputs. The checked Direct API reports
Unknown on **both** tasks because their syntax falls outside its fragment.
The separate catalogue run still reports 45 correct, zero wrong and
366 unknown of 411 tasks. A structural proof by hand does not certify
the parser or enlarge the public implementation's accepted language.

## RDF-Based Semantics

The [criterion](../formal/lean4/L4Factoidal/OWL/RdfBased/DataGroupEntailment.lean)
and [transcription](../formal/lean4/L4Factoidal/OWL/RdfBased/DataGroupEntailmentTests.lean)
use the fifteen premise statements and the nine conclusion statements.
The actual RDF 2004 object is an untagged plain literal. A blank node
assignment is shared throughout one graph and scoped separately in each
graph. In the premise the list contains **properties**. In the
conclusion it contains **subjects** in a specified order.

The [model](../formal/lean4/L4Factoidal/OWL/RdfBased/DataGroupModel.lean)
uses three properties, each with a different single source and every
literal value as a target. It has a property list, and no resource
has an `rdf:first` edge to the denotation of Peter. This fact about
the whole interpretation refutes every assignment to the first
conclusion cell. The [sequence comprehension condition](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Comprehension_Conditions)
in informative §8 suffices for the positive answer in the stronger
theory. No existence condition has been silently added to the tables.

The [generator](../tools/gen-owl-model.py) proposes 69 representatives
for an infinite interpretation. Points 64 and 65 name two new data
properties, and 66–68 represent the variable assertion links. The new
lists share the existing final cell. The last two properties cannot
compose because the second ends at a literal value and the last starts
only at the denotation of `rdf:nil`, outside the literal values in this
interpretation. The last property is inverse functional. These choices
also satisfy the chain and key conditions on the additional lists.

The [executable proposal](../formal/lean4/L4Factoidal/OWL/RdfBased/DataGroupModelCheck.lean)
is a client. Its soundness proofs cover all RDF 2004 preimages under the
[joint datatype assumptions](20261222-owl-rdf-expanded-model.md),
including the supplied external meanings, syntax and XML witnesses.
It checks one assignment against all statements. Duplicate triples and
input order cannot affect acceptance. Failure to find an assignment
leaves the answer open.

## RL/RDF rules

[Rules.disjoint_sources](../formal/lean4/L4Factoidal/OWL/RLConsequence.lean)
uses equality replacement and `prp-adp` in
[Profiles §4.3](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules).
The clash rules out identification. There is no rule deriving the
ground difference statement from this clash.

[The first-order model](../formal/lean4/L4Factoidal/OWL/RLDataGroupModel.lean)
interprets the difference predicate only on unequal data values.
Its list positions have decreasing indices, so every pair of properties
in a reading has different sources. The [fixture proof](../formal/lean4/L4Factoidal/OWL/RLDataGroupTests.lean)
shows that a difference triple between Peter and Petre can be absent
even though the rules exclude equality. It refutes the full goal in
the same interpretation, with and without the optional RDF axiomatic
triples. This result concerns the rule theory. The native closure engine
uses additional assumptions, including comprehension.

## Results

| RDF-Based comparison | Matched | Disagreed | Unknown |
| --- | ---: | ---: | ---: |
| Graph projections, 699 tasks | 500 | 32 | 167 |
| Approved projections, 500 tasks | 374 | 21 | 105 |
| Also use four original RDF/XML results | 504 | 32 | 163 |
| Also follow reachable supplied imports | 512 | 32 | 155 |
| Approved with both additions | 377 | 21 | 102 |

The [joint replay](test-results/owl-rdf-joint-models.tsv) changes two
unknown rows to one consistency match and one positive disagreement.
The graph total includes 244 consistency, 111 inconsistency, 130 positive
and 15 negative matches. All positive matches have a premise model and
all negative matches have a non-conclusion model. Strict graph coverage
still fails on 199 tasks.

For the [RL-labelled comparison](20261223-owl-rl-first-order.md)
the single-document readers give 103 matches out of 122 applicable
tasks. The Approved consistency and negative answers have independent
models in 57 of 58 cases. Following supplied imports gives 105 matches
and covers all 58 model obligations. This is a narrower result than
complete agreement. Seven disagreements and ten unknowns remain under
the latter selection. The audit validates the import evidence before
taking the RL slice and keeps the original reader exclusions visible.

## Reproduction

From `formal/lean4` build the proof clients and run the joint review.

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.DirectDisjointDataTests \
  L4Factoidal.OWL.RLDataGroupTests L4Factoidal.OWL.RdfBased.DataGroupModelTests \
  Harness.OwlRdfReplay
lake env lean Harness/OwlRdfJointReview.lean
```

From the repository root, compare the reviewed evidence. The
[W3C gate](../tools/check-w3c-semantics.sh) builds all review dependencies
and compares the individual rows with the stored evidence.

```sh
python3 -I tools/gen-owl-model.py | diff - formal/lean4/L4Factoidal/OWL/RdfBased/Model/Matrix.lean
python3 -I tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv
python3 -I tools/owl-import-audit.py
python3 -I tools/owl-rl-evidence-audit.py
python3 -I tools/owl-rl-evidence-audit.py --import-mode selected
```
