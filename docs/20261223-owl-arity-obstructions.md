# When an RDF graph maps but has no OWL 2 DL reading

23 December 2026

Three Direct DL tasks map successfully through step 5. One concerns
a conclusion and two share a premise. Lean proves that **every**
candidate family for those graphs fails the root arity check in the
modelled 2012 mapping, on both readings of Table 5. The checker now
gives an input error in place of Unknown. None of the three earns a
match.

[Compatibility overview](20261222-owl-compatibility.md) ·
[Specification boundary](20261222-specification-imports.md) ·
[Replayed Direct answers](test-results/owl-checked-mapping.tsv)

## What counts as an operand

[OWL 2 Structural Specification §§2.1 and 3.6](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/)
distinguishes exchange syntax, structural equivalence and canonical
parsing. Duplicate elimination during conversion is a SHOULD. We apply
the UML lower bounds in §§8.1.1 and 9.1.2 to sets of structurally
distinct operands in the converted objects. This interpretation is
explicit. We do not infer an RDF syntax error from a duplicate.

| Object | Equality and multiplicity |
| --- | --- |
| RDF graph | A set of triples. Repeating a triple leaves the graph unchanged. |
| Two-cell RDF collection | Two positions, even when the values at both positions are identical. |
| OWL intersection or class equivalence | At least two structurally distinct class expressions. Two positions alone give no such guarantee. |
| Ordered property chain | Repetition can contribute a second step. The set condition above does not apply. |
| Class extension | Two structurally different classes may have the same extension in an interpretation. |

The existing [logical examples](../formal/lean4/L4Factoidal/OWL/ArityExamples.lean)
show that self-equivalence is true and a repeated intersection has
the same extension as its operand. Neither fact permits dropping the
axiom or rewriting the intersection before checking the supplied input.

## Why an alternative mapping cannot help

All four modules below belong to the independent specification.
They quantify over the [Mapping to RDF Graphs §3](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/)
relation. The hypotheses are sufficient and intentionally limited.

1. [MappingEquivalenceEdge](../formal/lean4/L4Factoidal/OWL/MappingEquivalenceEdge.lean)
   follows an `owl:equivalentClass` triple with a blank object through
   the header, declaration, annotation, expression and axiom operations.
   It rules out competing uses, including a datatype definition and
   property assertions, under explicit declaration and endpoint guards.
   The resulting equivalence may carry arbitrary axiom annotations.
2. [MappingRepeatedIntersection](../formal/lean4/L4Factoidal/OWL/MappingRepeatedIntersection.lean)
   constrains the class expression assigned to a blank node with one
   intersection edge, at most an additional class type, and an exact
   two-cell collection with identical subject-valued members. Each
   cell has unique first and rest values. Neither the empty nor the
   singleton convenience rule can account for this sequence.
3. [ArityObstruction](../formal/lean4/L4Factoidal/OWL/ArityObstruction.lean)
   proves the lower bound fails on the resulting structural identities.
   This covers both a repeated operand at the top of the equivalence
   and a repetition nested inside an intersection. Reordering operands
   or choosing a different written representative cannot repair it.
4. [MappingArityFailure](../formal/lean4/L4Factoidal/OWL/MappingArityFailure.lean)
   lifts the result to all families at the retrieved root. The graph
   has no IRI import and no explicit `rdf:List` type. Unrelated retrieved
   documents cannot add declarations. Both Table 5 interpretations agree.
   Even without assuming successful mapping, any candidate violates
   the root arity condition in canonical parsing step 6.

This also excludes EL, QL and RL profile membership. The
[checker domain](../formal/lean4/L4Factoidal/OWL/MappingTaskDomain.lean)
is a separate question. Under [Conformance §§2.1–2.2.1](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/)
a valid RDF/XML document remains Full. The Full and RL checkers can
take it under RDF-Based Semantics. No RDF-Based truth value follows
from the arity proof. The result makes no claim about OWL 1 DL, Lite
or other conversion policies.

## From a supplied graph to a report

The [collection test](../formal/lean4/L4Factoidal/OWL/MappingRepeatedIntersectionCheck.lean)
and [graph test](../formal/lean4/L4Factoidal/OWL/MappingArityFailureCheck.lean)
are executable clients. Their reflection theorems prove equivalence
to the graph conditions. They operate on finite sets by a lift that
requires equality under changes of triple order and duplication.
A negative test leaves the question open.

[CheckedMappingArity](../formal/lean4/L4Factoidal/OWL/CheckedMappingArity.lean)
retains the original observation. It records `mappedArity` only for a
mapped source with a positive graph test. `Config.rejectedDL` excludes
all Direct questions on the required roles when this checker gives
Error without an external failure. `FirstReading.Blocked` and the
[earlier obstruction table](test-results/owl-direct-blocked.tsv) still
refer to syntax and steps 1–5 only. No fixture identifier enters the
Lean checker.

## Catalogue evidence

The [replay](../formal/lean4/Harness/OwlCheckedMappingReview.lean)
assumes the byte-to-graph correspondence and the supplied retrieval
snapshot. The catalogue and XML readers remain outside the proofs.
The [audit](../tools/owl-checked-mapping-audit.py) independently checks
the following XML witnesses against the pinned catalogue, verifies the
required roles and cross-checks the selected source's DL exclusion.

| Catalogue case | Required role | What changes |
| --- | --- | --- |
| Approved `WebOnt-I5.26-009` | Conclusion | A restriction on `p` with minimum cardinality 1 is equivalent to itself. Only positive entailment changes. The separate premise consistency check still matches. |
| Extracredit `WebOnt-description-logic-206` | Premise | Six classes, C40, C62, C84, C88, C114 and C136, use intersections with TOP twice. Both consistency and positive entailment change. |

See the [complete policy comparison and reproduction commands](20261223-owl-checked-mapping.md).
The strict universal baseline still matches 336/411 tasks. The broader
Table 5 interpretation with tolerant prefixes and grammar fragments
matches 387/411. At the arity checkpoint that combination left 21 errors,
two unknowns and one disagreement. The subsequent
[Functional Syntax checks](20261223-owl-functional-inputs.md) classify
both unknowns as input errors. Each error remains in the denominator.

## Verification

* The [Lean tests](../formal/lean4/L4Factoidal/OWL/MappingArityFailureTests.lean)
  include 36 guards and two kernel-checked examples. They exercise
  both stages, unused roles, conflicting declarations, repeated triples,
  cycles and competing list paths. The catalogue replay changed six of
  770 rows, one per affected task and reading.
* The targeted build covered 411 targets across RDF, RDFS, OWL,
  the two Direct DL interfaces and selected SPARQL checks. All 1,560
  jobs passed. The hygiene audit checked 5,750 axiom reports.
* All 241 tests across the 13 OWL audit suites and 17 foundation tests
  passed. The import check counted 392 independent specification modules
  and no new exceptions.
* Both strict coverage checks still fail. The RDF-Based graph audit
  remains at 509/699 matches, 34 disagreements and 156 unknowns.
  The repository-wide tail recursion gate still flags the same 102
  declarations. The only change in the findings is a line number in
  MappingListCheck. The full repository build was outside this run.
