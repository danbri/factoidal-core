# OWL 2 data conflicts from Functional Syntax

23 December 2026

This note records the first five proofs. The
[extended mapping](20261223-owl-forward-enumerations.md) adds four
enumeration proofs. The earlier scores below refer to the original run.

Of the 699 RDF-Based reasoning tasks in the [W3C catalogue](../third_party/testing/owl/all.rdf),
26 have Functional Syntax as their sole normative syntax. Five Approved
premises in this group have a contradiction in every RDF graph obtained
from the structural reading below. All five repeat the reserved `xsd:`
prefix. Their results depend on a tolerant reading of the original
documents. **The strict prefix check gains zero matches.**

## One example, two different questions

In [inconsistent_datatypes](../third_party/testing/owl/all.rdf#L3114),
an instance of class A must have a property value in the integers.
Every value of that property must be a string. Under OWL 2 RDF-Based
Semantics the existential restriction supplies a witness. The universal
restriction applies to that very witness. No value in the joint
datatype map belongs to both spaces.

The published RL/RDF rules allow a different answer. The premise
asserts membership of the restriction. Rule `cls-svf1` goes from
an existing edge and a type to restriction membership. It does not
generate an edge in the other direction. The [first-order model](../formal/lean4/L4Factoidal/OWL/RLForwardModel.lean)
has no edges for this property. It satisfies the graph and Tables 3–9
even with the optional RDF axiomatic triples. Consequently the rule
theory does not entail the graph `:a :dp _:w`. The catalogue explicitly
excludes this example from RL.

| Approved premise | Reason for RDF-Based inconsistency | Published RL/RDF rules on the translated graph |
| --- | --- | --- |
| [functionality-clash](../third_party/testing/owl/all.rdf#L2855) | The two has-value restrictions require the same functional property to give 18 and 19 for one subject. | Inconsistent |
| [Plus and Minus Zero are Distinct](../third_party/testing/owl/all.rdf#L6652) | The two asserted float zeros have different identities. | Inconsistent |
| [string-integer-clash](../third_party/testing/owl/all.rdf#L12017) | A string is outside the integer range of the property. | Inconsistent |
| [inconsistent-integer-filler](../third_party/testing/owl/all.rdf#L3074) | A has-value subclass axiom gives class membership while the subject belongs to the complement. | Inconsistent |
| [inconsistent_datatypes](../third_party/testing/owl/all.rdf#L3114) | A required integer filler must also be a string. | Consistent |

The first three carry a positive RL label. The last two have negative
RL labels. In the [profile review](test-results/owl-profile-families.tsv)
the structural RL check accepts the fourth premise and excludes the
fifth. Including strict prefix checks excludes all five. The catalogue
labels are preserved in the audit.

The [rule proofs](../formal/lean4/L4Factoidal/OWL/RLForwardData.lean)
use `cls-hv1` for has-value membership, `prp-fp` with `dt-diff` and
`eq-diff1` for functionality, and `prp-rng` with `dt-not-type` for
ranges. The fourth uses `cls-hv2`, `cax-sco` and `cls-com`. These are
[Profiles §4.3](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/#Reasoning_in_OWL_2_RL_and_RDF_Graphs_using_Rules)
proofs. The [rule applications](../formal/lean4/L4Factoidal/OWL/RLForwardDataTests.lean)
require valid graphs for the literal side conditions. They use the same
datatype meanings as the RDF-Based proofs.

## What is specified

[Conformance §2.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Tool_Conformance)
allows structural input to be translated to RDF for RDF-Based reasoning.
The [2009 edition](https://www.w3.org/TR/2009/REC-owl2-conformance-20091027/#Tool_Conformance)
also allows that route. The results here use the 2012 mapping, semantic
tables and [joint datatype map](20261222-owl-rdf-expanded-model.md).
The alternative serialisation does not discharge a tool's RDF/XML
obligations.

[MappingForwardData](../formal/lean4/L4Factoidal/OWL/MappingForwardData.lean)
states a fragment of [Table 1](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/).
It relates a **set of written structural axioms** to a **set of RDF 2004
statements**. The ontology is anonymous and has no imports, version or
annotations. Individuals are named. Supported expressions include
has-value assertions and selected subclasses, complements and unary
some-values and all-values restrictions on named datatypes. A typed
`xsd:string` remains typed. Language tags and the special
`rdf:PlainLiteral` conversion are outside the fragment.

Each occurrence requiring a blank node receives a fresh one, distinct
from the ontology header. Two uses of the same expression in different
axioms need separate nodes. For example, in the fourth premise a
has-value class assertion and a has-value subclass axiom refer to the
same property and literal. The [proof](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardConsequences.lean)
uses the property edge to transfer membership between those restrictions.
It never identifies their blank nodes.

[ForwardConflict](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardConflict.lean)
proves inconsistency of every translation under the formalised
[RDF-Based Semantics](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
for either tuple option. [JointValueClash](../formal/lean4/L4Factoidal/OWL/RdfBased/JointValueClash.lean)
compares denoted values. The numerical controls include different decimal and rational spellings
of one value, integer aliases and the distinction between integer and
floating signed zero.
External datatype, XML and syntax assumptions remain explicit.

## What is checked by clients

* [MappingForwardCheck](../formal/lean4/L4Factoidal/OWL/MappingForwardCheck.lean)
  constructs a fresh allocation, so every accepted input actually has
  a translation. Comparing row sets preserves the whole family of graphs.
* [ForwardCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardCheck.lean)
  proves that a positive conflict check is sound and does not depend
  on the enumeration of the input axioms. Unsupported syntax blocks the
  entire translation. An unsuccessful search establishes no answer.
* [ForwardDocument](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardDocument.lean)
  ties the check to the reader result, prefix mode and validity of
  every mapped graph, conditional on the external IRI judgement for
  the checked names. It leaves correctness of the full parser open.
* [PrefixLaws](../formal/lean4/L4Factoidal/OWL/PrefixLaws.lean) proves
  that removing an identical Table 2 binding preserves IRI expansion.
  The [lookup proof](../formal/lean4/L4Factoidal/OWL/PrefixRedundancy.lean)
  covers the reader's first-match lookup under coherent declarations.
  [Syntax §3.7](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Functional-Style_Syntax)
  still forbids the declaration on the original input.
* The [catalogue replay](../formal/lean4/Harness/OwlRdfForwardReview.lean)
  compares the parsed rows with the [transcriptions](../formal/lean4/L4Factoidal/OWL/MappingForwardInputs.lean)
  after finding evidence. It also checks the input with the redundant
  line removed, requiring the same rows and a strict answer. This is
  a regression control. The original documents and labels are unchanged.

## Counts

| Cumulative RDF-Based review | Matches | Disagreements | Unknown | Approved matches |
| --- | ---: | ---: | ---: | ---: |
| Graph projections | 500 | 32 | 167 | 374/500 |
| With exact RDF/XML | 504 | 32 | 163 | 375/500 |
| Also following supplied imports | 512 | 32 | 155 | 377/500 |
| Also using tolerant Functional Syntax | 517 | 32 | 150 | 382/500 |

The [26 rows](test-results/owl-rdf-forward.tsv) include 21 Approved
tasks. Nine of the fourteen Functional Syntax only inconsistency tasks
are still unknown. The remaining 12 tasks in this file ask other
questions. A negative result from the prefix checker is distinct from
a semantic contradiction.

The [RL-labelled review](20261223-owl-rl-first-order.md) with selected
imports and strict prefixes gives 105 matches, seven disagreements and
ten unknowns out of 122 applicable tasks. With tolerant prefixes 108
match, seven disagree and seven remain unknown. Among the 98 Approved
tasks, 91 match and seven disagree. The three new matches are counted
once each, even though there are also separate RL/RDF derivations.

In a fresh [checked Direct comparison](20261222-owl-compatibility.md)
the public API gave 45 correct answers, zero wrong and 366 unknowns
out of 411. All five premises were outside its supported fragment.
The native RL closure matched all 126 fixtures, including 58 answers
by absence. These matches add no independent evidence.

The selected OWL and import targets built in 1,414 jobs. Lean hygiene
checked 5,151 axiom reports and the six Python audit suites passed
115 tests. A wider build also picked up a non-tail call in the
[annotation test input generator](../formal/lean4/L4Factoidal/OWL/MappingAnnotationTests.lean).
With the accumulator and an order check in place, the recursion gate
still reports the same 102 declarations as the preceding checkpoint.

## Reproduction

In `formal/lean4` run

```sh
lake build L4Factoidal.SemanticsImports Harness.OwlRdfReplay \
  L4Factoidal.OWL.PrefixRedundancyTests L4Factoidal.OWL.RdfBased.JointValueClashTests \
  L4Factoidal.OWL.RdfBased.ForwardCheckTests L4Factoidal.OWL.RdfBased.ForwardDocumentTests \
  L4Factoidal.OWL.RLForwardDataTests L4Factoidal.OWL.RLForwardModel
lake env lean Harness/OwlRdfForwardReview.lean
```

At the repository root run

```sh
python3 -I tools/owl-forward-audit.py
python3 -I tools/owl-forward-audit.py --prefix-mode tolerant
python3 -I tools/owl-rl-evidence-audit.py --forward --import-mode selected --prefix-mode tolerant
python3 -I tools/test-owl-forward-audit.py
python3 -I tools/test-owl-rl-evidence-audit.py
```

The [regression script](../tools/check-w3c-semantics.sh) compares the
replayed rows with the stored table. Both audits require strict prefixes
by default. On either audit `--strict` requires
complete agreement across all applicable tasks. It still fails.
