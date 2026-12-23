# A selectable Diff clause for SELECT, 23 December 2026

[OptionalQuery.select](../formal/lean4/L4Factoidal/SPARQL/OptionalQuery.lean)
makes one choice explicit. For example, consider this query.

```sparql
SELECT ?x WHERE {
  VALUES ?x { 1 1 }
  OPTIONAL { VALUES ?y { 2 } FILTER (?missing > 0) }
}
```

Each occurrence of the left mapping has a compatible extension.
Comparing the unbound variable with zero raises an error. With
`DiffText.rec11`, neither occurrence survives. With `DiffText.wd12`,
both survive. A defined false result would retain both under either
rule. The [comparison of Diff clauses](20261223-sparql-leftjoin.md)
gives the source texts, errata and precise condition for disagreement.

## Specification

[InlineData](../formal/lean4/L4Factoidal/SPARQL/InlineData.lean)
formalises [SPARQL 1.1 §10.2](https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#inline-data)
and the InlineData translation. Each row denotes the partial function
consisting of exactly its defined cells. An `UNDEF` occupies a column
without binding its variable. A mapping's multiplicity counts the row
occurrences denoting it. Two empty rows contribute two occurrences of
the empty mapping. Zero rows contribute none. A list is appropriate
for column positions and repeated rows of a data block. The resulting
bag is observed only through multiplicities. RDF graph membership
remains set-valued.

A data block has distinct column names and exact row widths, explicit
conditions in [SPARQL 1.2 WD §19.7](https://www.w3.org/TR/2026/WD-sparql12-query-20261222/#grammar).
For 1.1 this result is restricted to well-shaped blocks. Theorems
prove existence and uniqueness of the mapping and the bag, and
invariance under permutation of the rows. The definitions take parsed
terms and make no claim of parser correctness.

## Implementation boundary

* [InlineDataRefinement](../formal/lean4/L4Factoidal/SPARQL/InlineDataRefinement.lean)
  proves that `evalValues` returns rows with unique keys and implements
  this bag relation, including multiplicities.
* `ordered_bag` proves that processing one left occurrence at a time
  preserves the specified counts. The traversal order is an implementation
  choice. It does not imply a W3C ordering guarantee.
* `conditional_spec` relates one compiled OPTIONAL to independent
  LeftJoin for all three texts, assuming unique keys on left rows
  and agreement of the test with the supplied partial condition on
  actual merges. `conditional_service` accounts for both operands'
  SERVICE failures when the condition makes no SERVICE calls.
* `compile_values` proves the compiler produces such a plan when
  both operands are data blocks with arbitrary valid denotations
  and the expression contains no EXISTS. It retains the condition
  agreement hypothesis. These are local proofs. The parser, the
  remaining pipeline and the full query results are tested.

After parsing, call `OptionalQuery.select .rec11 env ds q` with
`env.ebvVersion := .v11` for the Recommendation's combination.
For the 22 December draft, use `.wd12` and `.v12`. The grammar is
selected separately by `parseSparql`. The `.rec10` option selects
only the 2008 Diff formula. It does not add a SPARQL 1.0 grammar.
The ordinary `evalSelect` and the shipped evaluator are unchanged.

The client accepts SELECT, including nested OPTIONAL, sub-SELECTs,
and EXISTS and NOT EXISTS directly or through Boolean connectives
in FILTER, BIND and OPTIONAL conditions. It returns an explicit
error for other forms, for EXISTS in postprocessing expressions,
and for unsupported uses of EXISTS in the pattern, including bodies
that might invoke SERVICE. The conservative service check also
rejects sub-SELECTs in EXISTS. This avoids applying the default
rule inside an otherwise edition-specific evaluation.

## Checks

From `formal/lean4`, run

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.SPARQL.InlineDataTests \
  L4Factoidal.SPARQL.LeftJoinTests L4Factoidal.SPARQL.OptionalQueryTests
```

[Parsed query tests](../formal/lean4/L4Factoidal/SPARQL/OptionalQueryTests.lean)
include the distinguishing error, duplicate extensions, incompatibility,
false and error together, a true result alongside an error, an empty
right operand, a named graph, nested evaluation, SERVICE and refusals.

A separate local comparison reused the reference portions of
`Harness/Run.lean` and `Harness/Main.lean`, without the storage backend.
It read the W3C SPARQL 1.0 `optional` and `optional-filter` manifests
and the SPARQL 1.1 query manifest. All 365 cases passed. The comparison
ran both modes on 232 SELECTs. It compared the Recommendation results
with the expected rows, and the draft results with the ordinary
evaluator's rows, preserving the fixture grammar and EBV settings.
The other 133 cases ran the existing reference code. The comparison
was a local experiment, separate from the committed regression tests.
It does not measure support for the entire 1.2 draft.
