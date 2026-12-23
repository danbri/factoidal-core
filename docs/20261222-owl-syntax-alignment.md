# Comparing OWL 2 Direct readings, 22 December 2026

The [successors and queries review](20261222-owl-successors-and-queries.md)
updates these figures and the shared per-task table. The paired document
comparisons are unchanged.

The [previous review](20261222-owl-compatibility.md) gave separate totals
for two readers. This review asks two more questions. How many distinct
tasks have a matching answer in each normative syntax? Do the resulting
axiom sets have the same models? **The two answers can differ.**

## Direct DL results

**Full compatibility remains open.** The pinned export contains 711
reasoning tasks overall. The table below selects 411 Direct DL tasks
over 311 case IRIs. Of these, 308 tasks specify RDF/XML alone, 26
specify Functional-Style Syntax alone and 77 specify both. Each row
uses the denominator relevant to its question. No scores from the
experimental tableau or the public checked API enter the table.

| Selection | Matches | Unknown | Disagreements | Approved matches |
|---|---:|---:|---:|---:|
| RDF/XML client over the entire selection | 239/411 | 171 | 1 | 214/350 |
| RDF/XML where normative | 239/385 | 145 | 1 | 214/329 |
| Functional-Style Syntax where normative | 103/103 | 0 | 0 | 78/78 |
| Match in at least one normative form | 273/411 | 137 | 1 | 238/350 |
| Match in every normative form | 265/411 | 145 | 1 | 235/350 |
| Task and normative syntax pairs | 342/488 | 145 | 1 | 292/407 |

The [per-task witness table](test-results/owl-direct-witness-baseline.tsv)
preserves all 221 earlier matches with their datatype assumptions. The
18 newly answered tasks were all unknown. Six use object cardinality
bounds and five use Boolean class laws. Seven use numeric laws, comprising
two inconsistencies and five consequences. Two of these conclusions
also assert membership of owl:Thing. An unrelated asserted class would
require its own evidence.

The RDF/XML client reports 167 matches on the standalone reading and
176 after family resolution and its additional checks. The final 239
include 63 more matches from certificates. Of the 239, 224 hold for
arbitrary datatype maps and 15 need additional laws. Of the 103
Functional-Style Syntax matches, 73 hold for arbitrary maps and 30
need additional laws. All these results presuppose a faithful reading
in a shared, appropriate vocabulary. The fixture adapters do not prove
the syntax or scope conditions.

Of the 171 unknowns on the full RDF/XML run, 26 tasks have no normative
RDF/XML input, 20 lack a checked mapping of a required input and 125
remain open after mapping. The [909 replay](20261214-owl-direct-909.md)
still disagrees with the Extracredit inconsistency label. Both readers
used in that replay yield the 38 reference axioms on the original,
reversed deduplicated and repeated graph enumerations. The general
structural comparison now replaces the local matcher. The reference
proof transfers consistency, the one-object restriction and the empty
extension of the class called finite to any matching reading. This
does not settle every possible reading of the source. No fixture or
expected result was changed.

## Cross-checking the premises and goals

Sixty cases have both normative forms and at least one Direct DL
reasoning task. Their 77 [document comparisons](test-results/owl-direct-alignment.tsv)
comprise 60 premises and 17 goals. Coincidentally there are also
77 reasoning tasks. Two tasks can share a premise.

| Document comparison | Count | Condition |
|---|---:|---|
| Same structural axioms | 45 | Arbitrary map |
| Same after erasing declarations and annotations | 11 | Arbitrary map |
| Same after expanding n-ary equivalences | 3 | Arbitrary map |
| Same after comparing string values in data assertions | 9 | String and plain literal laws |
| Countermodel separating the premises | 1 | Arbitrary map |
| Unavailable checked RDF/XML reading | 8 | No comparison |

Seven premises and one goal lacked an RDF/XML reading. The missing
goal belongs to `New-Feature-ObjectPropertyChain-001`. The other 16
goals had positive comparisons. For 67 of the 77 tasks every required
comparison succeeded. Of these 53 hold for an arbitrary map
and 14 use the extra string laws. Two tasks use different premises.
For eight more the Functional-Style Syntax result cannot fill the
RDF/XML gap. The document table identifies the affected inputs.

The three adjacent-pair cases cover one class equivalence and two
SameIndividual statements, including an annotated one. For the nine
conditional comparisons, the XML reader returned an untagged string
and the Functional-Style Syntax reader expanded a bare literal with a
trailing `@`. [Structural Specification §5.7](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Literals)
and the [plain literal mapping](https://www.w3.org/TR/2012/REC-rdf-plain-literal-20121211/)
explain why these can denote the same value with different structural
identities. The string comparison leaves nested class expressions alone.

## One test with two different premises

The Approved case `New-Feature-Keys-007` in the [pinned catalogue](../third_party/testing/owl/all.rdf)
asks for consistency and non-entailment. Its Functional-Style Syntax
premise contains `SubClassOf(:Man :Person)`. The RDF/XML premise omits
it. Both state a key on Person and give Peter and an existential filler
the same social security number. Both allow Peter to be outside Man.
The negative goal asks whether Peter must be in Man, so it cannot
detect the missing subclass axiom. The [RDF-Based key proof](20261223-owl-key-semantics.md#two-distinct-premises-in-keys-007)
shows why it matters if the existential filler is unnamed.

A two-object interpretation separates the premises. All individual
names can denote the first object. Person contains only that object.
The second object belongs to Man, witnesses the existential and lies
outside NAMED. Give both objects the required data value. The key on
Person is satisfied. The second object falsifies the subclass axiom,
irrespective of any anonymous assignment. See
[SeparationWitness](../formal/lean4/L4Factoidal/OWL/SeparationWitness.lean)
and the [kernel-checked example](../formal/lean4/L4Factoidal/OWL/ReadingComparisonTests.lean).
The example proves the distinction on structural inputs. The catalogue
run applies the same procedure to the reader outputs.

## What the specification says

The [OWL 2 Conformance Recommendation](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/)
§§2, 3.1.2 and 3.2.3 distinguishes the mandatory RDF/XML interface from
the normative forms supplied for a test. An additional form may be
redundant. We count normative forms only. A positive entailment test
uses a conclusion. A negative one uses a non-conclusion. A consistency
or inconsistency test uses the premise alone. A case may have more
than one task. A shared premise is compared once.

The independent [specification](../formal/lean4/L4Factoidal/OWL/Spec.lean)
imports the following additions. None imports the test suite or a
decision procedure.

| Module | Statement |
|---|---|
| DirectTestInputs | Each normative form must supply the roles of the task. Agreement on those roles preserves validity of the reading, including consistency of both inputs to an entailment test. |
| DirectProjection | For a fixed vocabulary and datatype map, declarations and annotations can be erased for [Direct Semantics](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/) §§2.3–2.5. Structural identity respects the projection. |
| DirectEquivalenceChains | At one shared assignment, each of four n-ary equivalences has the same truth conditions as its adjacent pairs in [Mapping to RDF Graphs](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/) Table 1. |
| DirectBooleanClasses | Pointwise laws for equivalence, class assertions, enumerations and complements. |
| DirectCardinalBounds | Exact object cardinality combines the two bounds on the same qualifying successors. Incompatible bounds exclude a member of the class. |
| NumericRangeBounds | Under numeric datatype agreement, integer range inclusion, capacity and saturation follow from the endpoints. Only the cover needs to be finite. |

## What the clients do

[ReadingComparison](../formal/lean4/L4Factoidal/OWL/ReadingComparison.lean)
compares local axiom sets. It declines unresolved imports. It does not
equate ontology IRIs, headers, ontology annotations or documents.

1. [Structural comparison](../formal/lean4/L4Factoidal/OWL/StructuralAxiomComparison.lean)
   decides equality of the recursive identities in
   [Structural Specification §2.1](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Structural_Specification).
   It uses mutual coverage for set associations. A repeated operand
   cannot change such a set. Property chains keep their order and
   multiplicity. Lexical identity is separate from value equality.
2. [AxiomAlignment](../formal/lean4/L4Factoidal/OWL/AxiomAlignment.lean)
   compares structural axiom sets, then their projections. Erasure for
   Direct Semantics cannot justify dropping declarations during parsing
   or ignoring annotations in DL and profile checks.
3. [ChainAlignment](../formal/lean4/L4Factoidal/OWL/ChainAlignment.lean)
   tries the adjacent pairs of EquivalentClasses, SameIndividual,
   EquivalentObjectProperties and EquivalentDataProperties. A different
   choice of links can remain unproved.
4. A two-object countermodel in either direction refutes equivalence.
   Otherwise [StringAxiomAlignment](../formal/lean4/L4Factoidal/OWL/StringAxiomAlignment.lean)
   can compare positive and negative data property assertions using
   the laws of xsd:string and rdf:PlainLiteral. This extra condition
   applies to agreement even when both individual answers hold for
   every datatype map. An unsuccessful comparison is inconclusive.

[MappingAlignment](../formal/lean4/L4Factoidal/OWL/MappingAlignment.lean)
relates the result to a witness of the graph mapping relation. Repeating
or reordering RDF triples preserves the comparison. The transfer of
definite answers requires scope and the recorded datatype laws. For
entailment both premise and goal need to agree. This establishes no
uniqueness of the mapping, parser fidelity, input validity, DL or profile
membership. No answer is copied between runs.

Both readers use the same [DirectCheck](../formal/lean4/L4Factoidal/OWL/MappingDirectCheck.lean)
client. Their scores therefore measure two sets of input readings from
a shared reasoning client. After import resolution the RDF/XML experiment also
tries additional certificates. Its Boolean procedure bounds expression
depth at eight, combined axiom occurrences and atom occurrences at 128
each and distinct atoms at seven. That permits 128 truth assignments.
It can ignore unsupported premises when proving an implication. Every
goal needs support. The finite interpretation search has its own limits
in [the witness review](20261222-owl-direct-witnesses.md). These are
implementation choices. No such limits enter the Direct Semantics.

## Checks on this change

The focused build and its dependants completed 341 Lake jobs. The
foundation import check and the Lean hygiene audit passed. The
catalogue, family, witness and syntax audits passed their protocol
tests. The new regression table fixes the outcome for every paired
input, including the eight missing readings. The compatibility checks
that require every task to match still fail.

A wider build including WebAssembly dispatch was stopped after its
dependencies expanded well beyond these modules. The other language
suites and native compatibility matrix were not rerun. The separate
repository reachability check lists the same 30 existing omissions as
before the change. All new Lean modules are reachable.

## Reproducing the comparison

Run from `formal/lean4` with the pinned catalogue and toolchain. The
[regression script](../tools/check-w3c-semantics.sh) also runs the two
harnesses and checks the complete document table. The smaller replay
below isolates the OWL checks.

```sh
set -euo pipefail
out=$(mktemp -d)
lake build Harness.OwlCatalogue Harness.OwlProbe L4Factoidal.SemanticsImports \
  L4Factoidal.JSON.Serialize L4Factoidal.OWL.FunctionalSyntax \
  L4Factoidal.OWL.ProfileRefinement L4Factoidal.OWL.StructureFromRdf \
  L4Factoidal.OWL.MappingDocument L4Factoidal.OWL.VerifiedDirectTests \
  L4Factoidal.OWL.VerifiedNominalTests L4Factoidal.OWL.MappingAlignmentTests \
  L4Factoidal.OWL.StructuralAxiomComparisonTests L4Factoidal.OWL.AxiomAlignmentTests \
  L4Factoidal.OWL.ChainAlignmentTests L4Factoidal.OWL.StringAxiomAlignmentTests \
  L4Factoidal.OWL.ReadingComparisonTests L4Factoidal.OWL.IntegerRangeCheckTests \
  L4Factoidal.OWL.CardinalBoundsCheckTests L4Factoidal.OWL.BooleanClassCheckTests \
  L4Factoidal.OWL.FiniteVerificationTests
lake env lean Harness/OwlDirectExamples.lean > "$out/functional"
lake env lean Harness/OwlMappingReview.lean > "$out/mapping"
lake env lean Harness/OwlDirectModelReview.lean
cat "$out/functional" "$out/mapping" > "$out/both"
python3 ../../tools/owl-witness-audit.py --log "$out/mapping" \
  --preserve ../../docs/test-results/owl-direct-witness-baseline.tsv
python3 ../../tools/owl-syntax-audit.py --log "$out/both" --tsv |
  diff -u ../../docs/test-results/owl-direct-alignment.tsv -
python3 ../../tools/owl-syntax-audit.py --log "$out/both" --strict
```

The final command fails until all normative task and syntax pairs
match. A successful regression check preserves the reviewed results,
including recorded gaps. The count of matching answers does not
establish that the compared readings are equivalent. The command
with `--json` reports both properties separately for every task.
