# OWL 2 checker inputs and entity typing, 23 December 2026

[Compatibility](20261222-owl-compatibility.md) ·
[Blocked RDF/XML tasks](test-results/owl-direct-blocked.tsv) ·
[Typing by document](test-results/owl-direct-typing.tsv) ·
[Checking every imported source](20261223-owl-family-syntax.md)

A valid inference can have a defective test input. The Approved
negative entailment `New-Feature-Keys-007` illustrates why the
distinction matters. Its Functional Syntax non-conclusion says
`ClassAssertion(:Man :Peter)`. Its RDF/XML non-conclusion also
declares `Man` as an OWL class. There are no imports in either.

[TypingKeyExample](../formal/lean4/L4Factoidal/OWL/TypingKeyExample.lean)
proves that these two axiom sets have the same logical projection.
For any premise and vocabulary, entailment of one is equivalent to
entailment of the other. Only the second axiom set meets §5.8.1.
Neither meets §5.8.2 because neither declares `Peter`. The missing
class declaration affects the negative entailment input. The separate
consistency task for this case requires only the premise. We keep
the original documents and all catalogue labels.

## What §5.8 establishes

The [Structural Specification](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Typing_Constraints_of_OWL_2_DL)
applies the constraints to the **axiom closure**. The predicates in
[EntityTyping](../formal/lean4/L4Factoidal/OWL/EntityTyping.lean)
use a set of structural axiom identities. A declaration may be
explicit or provided by Table 5. Individual declarations are optional
for DL typing. Declaring all individual names is necessary for the
separate consistency of declarations check.

[TypingExtension](../formal/lean4/L4Factoidal/OWL/TypingExtension.lean)
proves the following laws for arbitrary axiom sets.

* Typing is equivalent to mandatory declaration coverage and
  compatibility of all uses with one another and with built-ins.
* Compatible uses are equivalent to the existence of a well-typed
  superset. Adding just the missing mandatory declarations suffices
  and preserves the entity occurrences.
* Incompatible uses therefore exclude every well-typed extension.
  Importing additional ontologies cannot repair the conflict.
  The existence result concerns typing alone. An extension may still
  violate other DL conditions.

The executable client is [TypingCheck](../formal/lean4/L4Factoidal/OWL/TypingCheck.lean).
Three traversals establish membership equivalences for the
[axiom bodies](../formal/lean4/L4Factoidal/OWL/BodyOccurrences.lean),
[object and annotation properties](../formal/lean4/L4Factoidal/OWL/PropertyOccurrences.lean)
and [datatypes](../formal/lean4/L4Factoidal/OWL/DatatypeOccurrences.lean).
They cover nested expressions, inverse properties, facet literals,
annotations on axioms and annotations on annotations. Ontology
annotations are checked separately at the source level. Bare IRI
values in annotations introduce no individual by themselves.

[TypingDecision](../formal/lean4/L4Factoidal/OWL/TypingDecision.lean)
proves the four output fields against the predicates. Equal sets
of axiom identities give identical decisions under reordering and
duplication. [MappingResolveTyping](../formal/lean4/L4Factoidal/OWL/MappingResolveTyping.lean)
identifies the mapped family's logical input with its root axiom
closure for these checks. A missing declaration refutes typing only
for that particular closure. No unexamined alternative mapping is
excluded. Each imported source still needs its own checks.

## Replay

The two Direct readers supply one record per normative syntax, case
and required role. Premises shared between tasks count once here.
An unavailable document has no typing decision. In the table,
`covered` concerns mandatory declarations, `compatible` concerns
the possibility of a typed extension and `typed` is their conjunction.
`consistentDeclarations` records §5.8.2 independently of compatibility
and of semantic consistency.

| Normative form | Documents | Unavailable | Mandatory typing | Compatible uses | All declarations |
|---|---:|---:|---:|---:|---:|
| RDF/XML | 385 | 18 | 367 | 367 | 206 |
| Functional Syntax | 103 | 0 | 99 | 101 | 39 |

For both forms, the number of distinct case-role pairs happens to
equal the number of tasks using that form. The counts are computed
separately. The 367 available RDF/XML closures supply all required
roles on 365 tasks. Three different Functional premises and the
non-conclusion above fail mandatory typing. Failing the optional
check alone does not exclude a DL input.

| Evidence on every normative form of the same task | All | Approved |
|---|---:|---:|
| Matching answer | 390/411 | 338/350 |
| All required roots have typed axiom closures | 390/411 | 337/350 |
| Supported label, [logical scope under the XML and XSD grammar laws](20261222-owl-grammar-scope.md) and typed closures | **389/411** | **337/350** |

The first two rows count different sets. The input to
`WebOnt-description-logic-909` passes typing but the answer disagrees.
`New-Feature-Keys-007` has a matching negative answer but its
Functional non-conclusion fails typing. The combined result still
requires the specified lexical hypotheses. It covers neither the
entire parsing process nor the remaining structural constraints, such
as operand counts, reserved entity IRIs and regularity of property
chains.

Among the Functional premises, the two
`FS2RDF-domain-range-*-ar` premises declare `:p3` a data property
and use it in an object property range. Both have incompatible uses.
`FS2RDF-equivalent-classes-3-annotation-ar` lacks the declarations
of the three classes. The [controls](../formal/lean4/L4Factoidal/OWL/TypingCheckTests.lean)
exercise these patterns, nested keys, legal punning, repeated operands,
built-ins and conflicting declarations inside imports.

The semantic answer scores remain unchanged. The default RDF/XML
experiment matches **364/411** Direct DL tasks, or 364/385 with
normative RDF/XML. Twenty are blocked, 26 have no normative RDF/XML
and `WebOnt-description-logic-909` disagrees. The Functional reader
matches **103/103** semantic answers. Across all normative forms
**390/411** match in every form and 398/411 in at least one.
The [alternative Table 5 reading](20261223-owl-table5-comparison.md)
gives 366/411 on RDF/XML, 392/411 in every form and 400/411 in
at least one. We have kept typing results specific to the default
readers. None of these totals establishes full DL conformance.

## Why inputs are blocked

[MappingTaskDomain](../formal/lean4/L4Factoidal/OWL/MappingTaskDomain.lean)
proves that invalid RDF/XML or impossibility of canonical parsing
steps 1–5 in a required role excludes a Direct DL test reading.
The argument quantifies over populations for the specified resolution
and retrievals. A failed search alone does not establish impossibility.
Step 6 also requires the structural conditions, including §5.8.

[MappingImportFailure](../formal/lean4/L4Factoidal/OWL/MappingImportFailure.lean)
follows forced imports at arbitrary depth. Each edge needs a unique
header and a source unchanged by includes. An unresolved IRI, missing
retrieval or impossible header at the end of the path rules out either
Table 5 reading. A headerless include can change the graph, so it
cannot be followed as an ordinary import by this argument. The
[tests](../formal/lean4/L4Factoidal/OWL/MappingImportFailureTests.lean)
cover a two-step failure, a cycle, an unreachable fault and include
processing. The finite diagnostic covers root and direct import
obstructions. The general path theorem has no depth bound.

[MappingTaskCheck](../formal/lean4/L4Factoidal/OWL/MappingTaskCheck.lean)
combines the XML and graph observations. Its soundness theorem requires
faithful XML projection or agreement with the retrievals of the formal
input. The reader, base IRI handling, blank node scoping, import
wrappers and the fidelity of the serialisation boundary remain external.
A graph finding including its transfer to the other Table 5 reading
is invariant under equality of the retrieval function at the same
start IRI. A shadowed entry in a lookup table cannot change it.
[MappingHeaderExamples](../formal/lean4/L4Factoidal/OWL/MappingHeaderExamples.lean)
contains kernel proofs on three transcribed graph sets.

The default replay identifies 18 unavailable RDF/XML documents.
Six have header problems, eleven have body obstructions and one
fails the XML grammar condition. There are 21 affected task-role
pairs across 20 tasks. Both documents in the positive entailment
`WebOnt-I5.5-005` fail. The alternative reading supports both tasks
using the shared `WebOnt-oneOf-004` premise, leaving 18 blocked tasks.
The [input review](20261222-owl-input-conditions.md) gives the reasons.

## What the checker must do

[CheckerContract](../formal/lean4/L4Factoidal/OWL/CheckerContract.lean)
models the shared checker clauses of OWL 2 Conformance §§2.1–2.2.1
in [2009](https://www.w3.org/TR/2009/REC-owl2-conformance-20091027/)
and [2012](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/).
The reference distinguishes the first edition before and after XSD 1.1
became a Recommendation, and the second edition. It selects external
syntax facts, ontology denotations, entailment and RL rule consequence.
OWL 1 has [separate conditions](../formal/lean4/L4Factoidal/OWL/Conformance2004.lean).

The contract ranges over possible executions on the required RDF/XML
interface. It separates failure obligations, Boolean soundness,
recommendations, termination and completeness. Every input and budget
has a possible run, including divergence. A failure observation requires
an Error. It supplies no Boolean entailment answer. Termination given
sufficient resources permits Unknown and excludes Error. Completeness
requires a definite answer on every such run. Soundness then gives the
exact polarity on the semantic domain. Resource sufficiency, availability
of adequate budgets and failure observations are explicit assumptions.

Full, DL, EL, QL and RL checker classes have distinct input or response
duties. An RL checker takes Full inputs. The special recommendation
about RL rule consequence applies under RDF-Based Semantics. We read
“syntactically-valid inputs” in §2.2.1 by the checker's declared
input class in §2.1.1. This makes the termination guarantee stronger
for Full and RL under Direct Semantics than quantifying only over
pairs with two DL structures.

[MappingCheckerDomain](../formal/lean4/L4Factoidal/OWL/MappingCheckerDomain.lean)
relates the 2012 Direct reading to those executions. Syntax agreement
compares document conditions only. The transfer of semantic answers
requires an independent entailment equivalence. For a valid task a
sound answer cannot have the wrong polarity, even without completeness.
An adequate run of a sound and complete checker has the expected
answer. Reducing consistency to entailment requires an admissible
inconsistent target and the reduced polarity. These theorems place
conditions on implementations. They do not certify a particular tool.

## Reproduction

Use [the W3C checks](../tools/check-w3c-semantics.sh) to regenerate
and compare the tables. From `formal/lean4`, after building the relevant
targets, capture the output of `lake env lean Harness/OwlDirectExamples.lean`
and `lake env lean Harness/OwlMappingReview.lean` in one log. Capture
`lake env lean Harness/OwlHeaderReview.lean` separately. From the
repository root use the following commands with those log paths.

```sh
python3 tools/owl-scope-audit.py --log direct.log --typing-tsv
python3 tools/owl-scope-audit.py --log direct.log --strict-typing
python3 tools/owl-syntax-audit.py --log direct.log --input-log headers.log --blocked-tsv
python3 tools/owl-syntax-audit.py --log direct.log --input-log headers.log --strict
```

The strict commands are expected to fail while the corresponding
obligations remain open. Regression checks compare the actual tables
and reject omitted or duplicated observations. The [specification
import audit](20261222-specification-imports.md) keeps the readers,
finite decisions, example executions and catalogue outside the five
new independent modules.

The selected Lean build finished 1,032 jobs. The hygiene audit
checked 3,819 axiom reports. All 158 controls in the foundation,
catalogue, family, witness, syntax, scope and plain literal audits
passed. The Direct replay reproduced the existing answer, alignment,
scope and grammar tables. The RDF-Based figures in the compatibility
review were rechecked from the committed evidence tables. This run
did not regenerate the RDF-Based witnesses or run the native probe.
