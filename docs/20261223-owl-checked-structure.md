# Checking OWL 2 Direct answers on structural inputs

23 December 2026

The new Lean interface returns a definite answer only after checking
the selected OWL 2 DL family and obtaining evidence in the **same**
Direct Semantics vocabulary. It checks consistency or entailment.
It takes no test identifier, expected polarity or profile label.

On the [pinned export](../third_party/testing/owl/all.rdf), **336 of
411 tasks** match on every required form with strict prefixes and no
extra XML or pattern grammar laws. This includes **298 of 350 Approved**
tasks. One Extracredit case disagrees. The remaining 74 tasks lack a
complete answer under these settings.

The [public graph API](../formal/lean4/Harness/OwlChecked.lean)
continues to return 45 correct answers, zero wrong and 366 unknowns.
Its proof requires an accepted atomic graph. The structural interface
starts at a selected ontology with its imports resolved. A caller
with an arbitrary RDF graph still needs a justified mapping.

The [checked RDF/XML mapping](20261223-owl-checked-mapping.md) now
supplies this link from finite graphs and distinguishes positive
obstructions from incomplete searches. Its replay compares both
interpretations of Mapping Table 5 on the original documents.
The [Functional Syntax review](20261223-owl-functional-inputs.md)
separately identifies header, typing and XML literal errors across
the 103 tasks supplied in that form. Neither review changes the
[structural answers](test-results/owl-checked-structural.tsv).

## Specification

[DirectTestForms](../formal/lean4/L4Factoidal/OWL/DirectTestForms.lean)
extends [DirectTestInputs](../formal/lean4/L4Factoidal/OWL/DirectTestInputs.lean)
for [Conformance §§3.1.2 and 3.2.1–3](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/).
The relation from input documents to theories is a parameter. Each
required role has to come from a supplied document in the selected
normative form. No other syntax can fill a gap. The definition allows
RDF/XML, Functional Syntax and OWL/XML. The catalogue has only the
first two on these tasks.

Logical equivalence on all the required roles preserves the test's
validity. With a reading for every form and proofs of equivalence to
one form, the semantic question reduces to that one. Conversely, if
two readings give opposite semantic verdicts at a fixed vocabulary,
at least one required role has inequivalent theories. An unavailable
reading gives no such evidence. See the [premise separation in
Keys-007](20261222-owl-syntax-alignment.md).

These definitions concern the meaning of the test on the chosen
readings. They leave the mandatory RDF/XML tool interface in §2
separate. Neither finite coverage nor agreement on a particular
query establishes general conformance or equivalence of documents.

## Lean interface

Import `L4Factoidal.OWL.CheckedSelection` to use the client. For example,
given a structural ontology without imports, the following expression
returns `none` on an unresolved source or a search without an answer.

```lean
import L4Factoidal.OWL.CheckedSelection
open L4Factoidal.OWL CheckedStructure

def standaloneConsistency (doc : Struct.Ontology) : Option Bool :=
  (Source.standalone doc).bind (Config.consistency {})
```

* [CheckedSource](../formal/lean4/L4Factoidal/OWL/CheckedSource.lean)
  retains a proof that the structural reading represents a family.
  Use `Source.resolved` with the resolver's result for imports.
  The logical axiom set is the import closure. The original source
  documents still determine annotation, header and global conditions.
* [CheckedStructure](../formal/lean4/L4Factoidal/OWL/CheckedStructure.lean)
  exposes `Config.consistency` and `Config.entailment`. Both return
  `Option Bool`. A negative answer requires a refutation of consistency
  or a proof of non-entailment respectively. The two family theorems
  give the modelled DL conditions and the exact semantic polarity for
  each definite answer. The separate `response` function gives a
  reported failure priority over any answer, as required by §2.2.1.
* [CheckedReading](../formal/lean4/L4Factoidal/OWL/CheckedReading.lean)
  computes the extra consistency obligation from the returned answer.
  Entailment requires a premise model to exclude vacuous success.
  Non-entailment already gives a premise model, but the non-conclusion
  must have a model too. `Review.judge` compares the label only after
  computing these answers.
* [CheckedSelection](../formal/lean4/L4Factoidal/OWL/CheckedSelection.lean)
  proves the relation between the verdict and semantic validity,
  including disagreements. `Config.all_forms` combines such judgements
  on a selection. The hypotheses require a connection between each
  supplied reading and its actual theory.

All proofs use the [joint datatype interpretation](20261222-owl-rdf-expanded-model.md).
`Policy.universal` is the default. It works at every choice of external
parameters **of this interpretation**. `Policy.fragments` additionally
assumes [JointFragments.Laws](../formal/lean4/L4Factoidal/OWL/JointGrammarMap.lean)
for XML canonical content and the pattern fragment. Lean proves the
extra laws preserve each definite answer at fixed search limits.
The catalogue comparison uses a maximum of 512 axioms and 16,384
proposal terms for the finite search, matching the existing family
review. These bounds do not restrict the interpretations quantified
over in the semantics.

## Catalogue results

There are 385 required RDF/XML readings and 103 Functional Syntax
readings. A task can have two readings, and its documents can be used
by more than one task. The headline requires **every** normative form.
The at-least-one column diagnoses differences in coverage.

| Grammar policy | Prefix policy | Every form / 411 | At least one / 411 | Disagreements | Unknown | Approved every form / 350 |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Universal | Strict | 336 | 362 | 1 | 74 | 298 |
| Universal | Tolerant | 381 | 387 | 1 | 29 | 332 |
| Fragments | Strict | 339 | 365 | 1 | 71 | 301 |
| Fragments | Tolerant | 385 | 391 | 1 | 25 | 335 |

No matching entailment answer lacks its side model. No Approved task
disagrees. On [WebOnt-description-logic-909](20261214-owl-direct-909.md)
the selected reading has a model despite the inconsistency label.
The result remains a disagreement in every column.

* Strict prefix checks admit 50 of the 103 Functional Syntax readings.
  The tolerant mode admits 52 more with coherent repeated declarations.
  [FS2RDF-no-builtin-prefixes-ar](../third_party/testing/owl/all.rdf#L2383)
  conflicts with built-in bindings. Both modes reject it. This accounts
  for the difference from the earlier 386-task review without a prefix
  gate. The premise and target are checked separately. In
  `New-Feature-DataQCR-001` only the target requires tolerance.
* With the extra grammar laws the XML cases
  `WebOnt-miscellaneous-202`, `203` and `204` receive definite answers.
  The fourth additional answer concerns `Inconsistent String Pattern
  with Disjoint Dataproperties` and needs tolerant prefixes.
* In the fragments comparison with tolerant prefixes, 459 of the 488
  readings have a definite answer. Comparing the other 29 with
  [family membership](test-results/owl-direct-membership.tsv) gives
  20 with an unavailable mapping, eight with an excluded DL input and
  one with conflicting prefixes. They affect 25 distinct tasks.
* Lean proves the [five forward mapping examples](20261223-owl-forward-data.md)
  inconsistent on their structural Direct readings too. The
  integer-zero control has a model. The floating-zero proof evaluates
  the new interface in the kernel. The other proofs use underlying
  certificates or the semantic conditions directly. Separate
  executable checks cover all six interface answers. See the
  [datatype controls](../formal/lean4/L4Factoidal/OWL/CheckedDataTests.lean)
  and [role and failure controls](../formal/lean4/L4Factoidal/OWL/CheckedSelectionTests.lean).

The [catalogue adapter](../formal/lean4/Harness/OwlStructuralInputs.lean)
proves invariance under reordering and repetition of parsed triples.
It ties successful sources to their graph mapping, import resolution
or Functional Syntax reader result. Correct parsing of the original
bytes, including XML and the entire Functional Syntax grammar, remains
an assumption. A missing reading is an unknown in this evidence
review. The TSV does not classify tool errors on the original bytes.

## Reproduction

In `formal/lean4` run

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.CheckedSelectionTests \
  L4Factoidal.OWL.CheckedDataTests Harness.OwlStructuralInputs
lake env lean Harness/OwlStructuralReview.lean
```

The [regression script](../tools/check-w3c-semantics.sh) compares the
488 rows against the [stored replay](test-results/owl-checked-structural.tsv).
Two catalogue runs gave byte-identical tables. The selected OWL
and import targets built in 1,422 jobs. All 227 Python tests in the
twelve OWL audit suites passed.
At the repository root run

```sh
python3 -I tools/owl-structural-audit.py
python3 -I tools/test-owl-structural-audit.py
python3 -I tools/owl-structural-audit.py --policy universal --prefix-mode strict --strict
```

The last command requires a complete match. It still exits with
status 1. The [audit](../tools/owl-structural-audit.py) validates case
identities, labels, tasks and required forms against the vendored
catalogue before scoring. Changing the prefix or grammar policy
does not alter the denominator.
