# Which OWL 2 Functional Syntax inputs fail the DL requirements?

23 December 2026

The [Direct DL comparison](20261223-owl-checked-mapping.md) can now
classify all 411 tasks when the XML and XSD fragment assumptions are
available. It still misses 24 tasks even under the broadest options.
The match counts are unchanged. The new evidence explains why an
answer in a different syntax cannot fill the gap.

| Policy for all required forms | Matches | Input errors | Disagreements | Unknown |
| --- | ---: | ---: | ---: | ---: |
| IRI or blank, strict prefixes, universal | 336 | 71 | 1 | 3 |
| IRI or blank, strict prefixes, grammar fragments | 339 | 71 | 1 | 0 |
| Any object, tolerant prefixes, grammar fragments | 387 | 23 | 1 | 0 |

The first row is the baseline. The broader Table 5 interpretation is
a reading of the RDF mapping. Prefix tolerance is a reader option.
The fragment proofs use additional laws on the external XML and XSD
predicates. Each choice has its own column in the
[full comparison](20261223-owl-checked-mapping.md#all-required-forms).

## Document requirements

[OWL 2 Conformance §§2.1.1, 2.2.1 and 3](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/)
distinguishes the input language, reasoning interface and test criteria.
Our all-form score requires evidence for each normative form supplied
by the catalogue. A conforming reasoner need not expose every one of
these serialisations as a native interface.

Three additions to the independent specification make the role of a
document precise.

* [DirectDocument](../formal/lean4/L4Factoidal/OWL/DirectDocument.lean)
  relates each input to a proposed theory. The candidate family must
  meet the syntax and DL conditions on the designated source. Its
  whole axiom closure supplies the theory, scoped in the same Direct
  vocabulary. For an exclusion we quantify over **all** candidate
  families. If several documents can supply the same role in one
  form, all those alternatives must fail to rule out a selection.
* [StandaloneIdentity](../formal/lean4/L4Factoidal/OWL/StandaloneIdentity.lean)
  proves that a root without imports contributes the entire closure.
  Any structurally equal root therefore has the same set of axiom
  identities and the same mandatory typing judgement. This result
  allows reordering and repeated occurrences. The separate arity
  result requires a witness with valid written chain productions.
* [DirectRdfDocument](../formal/lean4/L4Factoidal/OWL/DirectRdfDocument.lean)
  proves that the common document relation gives exactly the existing
  RDF/XML input relation when instantiated with the mapping candidates.
  The equivalence holds separately for every required role, including
  choices of different roots, under either reading of Table 5.

The relations make no assumption about the performance of a reader.
They do not import test data, the Functional Syntax parser or a finite
search. Excluding a required document also rules out a positive
identification in EL, QL or RL for a test under the stated candidate
relation. We have made no new profile score claim.

## Positive evidence for input errors

The [new replay](test-results/owl-checked-functional.tsv) records
103 tasks on 83 cases. It retains the premise and the task's own
conclusion or non-conclusion separately. The two policies examine
the same supplied texts. `open` means the diagnostic found no
obstruction. `n/a` marks an unused role.

| Functional Syntax policy | Matches | Input errors | Unknown |
| --- | ---: | ---: | ---: |
| Strict, either grammar policy | 49 | 54 | 0 |
| Tolerant, universal | 97 | 5 | 1 |
| Tolerant, fragments | 97 | 6 | 0 |

**Prefix occurrences.** [Structural Specification §3.7](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Functional-Style_Syntax)
forbids repeating prefix names and explicitly declaring any of the
four implicit names in Table 2. Strict mode detects 55 offending
task roles across 53 tasks. The [name proofs](../formal/lean4/L4Factoidal/OWL/FunctionalNames.lean)
separate this requirement from IRI spelling. The optional policy
allows repetition exactly when each bound prefix determines a unique
namespace, including all implicit bindings. It still rejects
[`FS2RDF-no-builtin-prefixes-ar`](../third_party/testing/owl/all.rdf#L2383).
All four bindings in that premise point to `http://example.org/`.
A first-match lookup can produce a structure from this input. That
behaviour carries no authority to change the W3C bindings.

**Entity typing.** Section 5.8.1 is mandatory. The optional §5.8.2
declaration check cannot supply a refusal. The
[`New-Feature-Keys-007` non-conclusion](../third_party/testing/owl/all.rdf#L4526)
asserts `ClassAssertion(:Man :Peter)` and does not declare `:Man`.
The non-conclusion has no imports. Neither declarations in the premise
nor the RDF/XML target can provide a missing class declaration here.
The [kernel-checked reading](../formal/lean4/L4Factoidal/OWL/FunctionalCheckTests.lean)
connects the exact unescaped text to the
[typing proof](../formal/lean4/L4Factoidal/OWL/TypingKeyExample.lean).
Adding a class declaration would preserve the logical question and
change the structural input. The separate consistency task on the
premise still passes. Three more premises reach the typing failure in
tolerant mode. Their strict failure is already visible at the header.

**XML literal.** In [`FS2RDF-literals-ar`](../third_party/testing/owl/all.rdf#L2056)
the typed string contains a line feed immediately after an XML
element name. The initial separator violates the necessary condition
on exclusive canonical XML. [FunctionalXml](../formal/lean4/L4Factoidal/OWL/FunctionalXml.lean)
shows why the lexical obstruction in a data property assertion survives
a change of structural representative. [FunctionalReview](../formal/lean4/L4Factoidal/OWL/FunctionalReview.lean)
uses it only with the fragment law. The tolerant universal comparison
retains Unknown for this form. Its RDF/XML counterpart already fails
the separate RDF/XML property syntax check.

Six errors in Functional Syntax and 21 in RDF/XML overlap in four
tasks under the broadest options. Their union has 23 tasks. The one
disagreement remains [case 909](20261214-owl-direct-909.md).

## What remains conditional

The [reader link](../formal/lean4/L4Factoidal/OWL/FunctionalCheck.lean)
requires the extracted header to represent the declarations on the
original document. To reject a typed structure the link must also
establish that all candidate roots have its structural identity.
The kernel proof on the Keys example verifies that particular reader
output. It does not prove general parser correctness or uniqueness of
all readings. The catalogue and XML unescaping are external inputs.
The [audit](../tools/owl-checked-mapping-audit.py) independently checks
the header inventory, typing table, rejected XML evidence and role
coverage before combining these findings with the structural answers.
The earlier structural and RDF/XML tables remain unchanged.

The [finite graph client](../formal/lean4/L4Factoidal/OWL/FunctionalGraph.lean)
exposes `parseFiniteGraph`. Its value is a set of emitted triples in
one blank-node scope. The list-returning adapter remains available for
existing callers. [Graph tests](../formal/lean4/L4Factoidal/OWL/FunctionalSyntaxTests.lean)
count distinct triples and distinguish a missing parse from a count of
zero. This proves a representation property of the proposed mapping.
General correspondence to the W3C forward mapping remains open.

## Verification

The [replay commands](20261223-owl-checked-mapping.md#reproduction)
reproduced all 103 Functional Syntax rows and all 488 structural rows
byte for byte. I used the previous RDF/XML results for the combined
comparison. All 245 OWL audit tests and 17 foundation tests passed.
The import gate passed with the same 59 pre-existing exceptions.

The targeted build covered 413 Lean targets in 1,570 jobs. Hygiene
passed with 5,783 axiom reports. This was a targeted build, with
no whole-repository build or merge. Two checks remain red. The
strict OWL comparison needs every required form to match. The
repository tail recursion check still reports the same 102 declarations
as before the document changes.
