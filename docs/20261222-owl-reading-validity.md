# OWL 2 test labels, answers and case 909

[OWL 2 Conformance, Second Edition §3.1.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Semantic_Tests)
places a condition on the test itself. Both ontologies of a positive
or negative entailment test are consistent. A checker can return the
expected Boolean on a pair that fails this condition. For example, an
inconsistent premise entails every goal. Conversely a consistent premise
never entails an inconsistent goal. The [controls](../formal/lean4/L4Factoidal/OWL/VerifiedReadingTests.lean)
prove these failures on a class assertion about `owl:Nothing` and
the empty ontology.

## Specification

[DirectTestInputs](../formal/lean4/L4Factoidal/OWL/DirectTestInputs.lean)
proves two equivalences from [Direct Semantics §2.5](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Inference_Problems).
For each reading use one vocabulary, one datatype map and the axiom
sets of the two resolved imports closures. Each model may use its own
assignment to anonymous individuals as specified by §2.4.

| Label | Required consequence | Independent consistency obligation | How the other model follows |
|---|---|---|---|
| Positive entailment | P entails Q | P has a model | That model also models Q |
| Negative entailment | P does not entail Q | Q has a model | A countermodel already models P |

These are properties of the ontologies. They mention no file formats,
proof procedures, search bounds, expected fixture outcomes or software
failures. Test applicability, language membership and checker obligations
remain separate predicates. In particular, an unknown response supplies
neither a proof of invalidity nor a proof of validity.

## Evidence for a particular reading

[VerifiedDirect](../formal/lean4/L4Factoidal/OWL/VerifiedDirect.lean)
proves what a definite answer means for written axioms and that no
unresolved import list was ignored. [VerifiedReading](../formal/lean4/L4Factoidal/OWL/VerifiedReading.lean)
uses equality with the axiom set of the resolved family, or a standalone
mapping witness, and requires logical scope for the inputs. The two
proofs of label validity take all the law hypotheses for **both** checks
at the same map. They also handle a negative result from the consistency
check. A definite result from the smaller Functional-Style Syntax client
is preserved by the extended checker.

[VerifiedJoint](../formal/lean4/L4Factoidal/OWL/VerifiedJoint.lean)
proves simultaneous availability of the required datatype evidence at
the joint reference map. Of the existing evidence constructors only the
pattern clash requires a further hypothesis on the pattern parameter.
The joint map already supplies XML value injectivity. This leaves the
legality of the supplied XML lexical forms as a separate question.
[VerifiedConditions](../formal/lean4/L4Factoidal/OWL/VerifiedConditions.lean)
derives logical scope from DL conditions on a resolved family. It also
derives the coverage needed to relate a profile check on all sources
and their logical projection to the corresponding profile restrictions.
In particular, a logical projection alone could drop annotations on
imported documents.

[JointScope](../formal/lean4/L4Factoidal/OWL/JointScope.lean) gives
a second, sufficient check of logical scope alone. It traverses the
axiom set, including nested expressions, literals and datatype bounds.
The [logical scope report](20261222-owl-direct-scope.md) separately
records external requirements, unsupported inputs and violations of
the canonical XML condition. `Verified.joint_positive` and `Verified.joint_negative`
discharge all map and scope hypotheses when both scope checks and the
required reasoning certificates succeed. Pattern clash evidence cannot
provide a model. The [kernel example](../formal/lean4/L4Factoidal/OWL/VerifiedReadingTests.lean)
validates both labels for an empty premise, an empty conclusion and
a non-conclusion identifying two named individuals. The reference map
and vocabulary are shared by all three. The catalogue count below
does not assume the scope checker has verified every input.

## Reading the catalogue

The [entailment table](test-results/owl-direct-validity.tsv) records
one row for each normative task and syntax pair requiring two documents.
The audit joins on test IRI, task and normative syntax. Positive checks
reuse the independently checked consistency result on the premise in
that syntax. Negative checks send the same non-conclusion used by the
entailment client to its consistency procedure. An auxiliary result
cannot increase the [answer score](20261222-owl-direct-coverage.md).
The audit checks evidence kind and finite witness size and rejects
missing, duplicate and unexpected records.

| Task and syntax pairs | Supported | Rejected | Open | Total |
|---|---:|---:|---:|---:|
| Consistency | 242 | 0 | 13 | 255 |
| Inconsistency | 114 | 1 | 1 | 116 |
| Positive entailment | 98 | 0 | 6 | 104 |
| Negative entailment | 13 | 0 | 0 | 13 |
| All | 467 | 1 | 20 | 488 |
| Approved subset | 395 | 0 | 12 | 407 |

All 111 matching entailment answers have supporting consistency
evidence. The 13 non-conclusion checks returned ten singleton witnesses,
one empty-extension witness and two finite models with one object each.
Six RDF/XML entailment inputs remain open. Three of those have a
premise witness, which cannot supply a missing conclusion reading.
Across all four kinds, `open` records unavailable inputs here.
The `unknown` column of the answer coverage report includes those
inputs. It does not record a conforming checker response of Unknown
on a parsing failure. Section 2.2.1 requires Error on such a failure.

The table records conditional support for **one structural reading**
of each input. The proofs concern the semantic meaning of certificates
when the relevant prerequisites hold. The harness and Python audit
do not reconstruct proof terms from the log. They do not validate
every grammar, imports environment, DL condition, external parameter
or parse of the original bytes. A disagreement on a reading does not
establish a defect in a W3C document.

## Two semantics on the same premise

The [pinned catalogue](../third_party/testing/owl/all.rdf) asks for
inconsistency of `WebOnt-description-logic-909` under both semantics.
Its status is Extracredit. It has one normative syntax, RDF/XML, with
an anonymous ontology header and no imports. No expectation was edited.

* **Direct Semantics.** The [singleton model](20261214-owl-direct-909.md)
  makes the class `finite` empty. The [structural certificate](../formal/lean4/L4Factoidal/OWL/NominalDLTests.lean)
  checks the 38 distinct axiom identities and the conditions formalised
  for an anonymous single-document family, including the global
  restrictions. It assumes disambiguated grammar and valid expanded IRIs.
  The missing declaration for the individual `d` is permitted by
  [§5.8.1](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Declaration_Consistency).
  The stricter optional declaration condition fails. The singleton is a
  model of the structural identities of the closure. The disagreement
  remains in the audit.
* **RDF-Based Semantics.** The [semantic argument](../formal/lean4/L4Factoidal/OWL/RdfBased/InverseMaximum.lean)
  uses Tables 5.5, 5.6, 5.8, 5.9 and 5.12. Let `f` have range `C`,
  and let `C` be equivalent to a maximum restriction on its inverse.
  Every resource outside `C` has zero predecessors via `f`. It therefore
  satisfies that restriction and belongs to `C`. Thus `C` covers the
  entire resource domain. In 909, `C` is also the singleton enumeration
  containing `d`. This would identify the distinct values zero and one.
  Direct Semantics places datatype values in a separate domain, so the
  same last step is unavailable there.

The [RDF-Based certificate](../formal/lean4/L4Factoidal/OWL/RdfBased/InverseMaximumTests.lean)
isolates eight triples. It checks the value of the integer lexical form
`1000000000` without enumerating a billion objects. The general result
rules out any finite enumeration of the range and tolerates other list
readings, repetitions and co-denoting elements. The [executable detector](../formal/lean4/L4Factoidal/OWL/RdfBased/InverseMaximumCheck.lean)
is invariant under replacement of a triple enumeration by another of
the same RDF graph. Its soundness theorem covers every projectable
RDF 2004 graph giving this projection at the joint map, and also
establishes that there is at least one such graph. The catalogue
credits this once, in the [joint replay](20261222-owl-rdf-expanded-model.md).
The [dual replay](../formal/lean4/Harness/OwlDirectModelReview.lean)
checks both readings on the supplied, reversed distinct and doubled
triple enumerations.

## Reproduction

The [regression gate](../tools/check-w3c-semantics.sh) pins the
original answer tables, the separate entailment obligations, the
joint RDF-Based table and the control for 909. To inspect the two
Direct reports independently, run these commands from `formal/lean4`
with the gate's Lean targets built.

```sh
report=$(mktemp)
lake env lean Harness/OwlDirectExamples.lean > "$report"
lake env lean Harness/OwlMappingReview.lean >> "$report"
python3 ../../tools/owl-syntax-audit.py --log "$report" --validity-tsv |
  diff -u ../../docs/test-results/owl-direct-validity.tsv -
python3 ../../tools/owl-syntax-audit.py --log "$report" --validity --strict
```

The table comparison succeeds. The strict check exits with status 1
because every normative reading of every task would have to agree.
The regression gate preserves that distinction. It also checks the
[separate comparison of document meanings](test-results/owl-direct-alignment.tsv),
so matching answers on two different readings do not imply equivalence.
In particular the two `New-Feature-Keys-007` premises still have a
distinguishing model.

The focused Lake build finished 698 jobs with 33 existing warnings.
All 2,331 axiom reports in that log passed the Lean hygiene check.
The four OWL audit suites passed 77 tests and the foundation suite
passed 17. The dependency audit counted 229 independent modules and
the same 59 allowed import exceptions. The separate reachability gate
still flags the same 30 pre-existing modules. All modules added here
are reachable. This run covered the affected OWL clients and proofs,
with no full repository build or merge.
