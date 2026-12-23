# What OPTIONAL keeps after an error, 23 December 2026

For the same mapping and effective Boolean value (EBV), the
[SPARQL 1.1 Recommendation](https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#defn_algDiff)
and the [22 December 2026 SPARQL 1.2 Working Draft](https://www.w3.org/TR/2026/WD-sparql12-query-20261222/#defn_algDiff)
give different conditions for Diff. Both define LeftJoin by adding the
multiplicities of Filter over Join and of Diff. The [1.1 errata, entries
7 and 7a](https://www.w3.org/2013/sparql-errata#errata-query-7a) address
the explanatory expansion and leave that composition intact.

For each occurrence of a left solution, consider only compatible right
solutions. An error covers an expression error or a term without an EBV.

| Outcomes of compatible merges | 2013 Diff | 2026 draft Diff |
|---|---|---|
| No compatible solution | Keep | Keep |
| All false | Keep | Keep |
| At least one true | Drop | Drop |
| An error and no true | Drop | Keep |

The [2008 Recommendation](https://www.w3.org/TR/2008/REC-rdf-sparql-query-20080115/#defn_algDiff)
uses the same Diff and LeftJoin formulas as 2013. `DiffText` identifies
the three dated clauses. `LeftJoin.rec10_iff_rec11` proves agreement
on given mappings and outcomes. This comparison presupposes the same
term identity. In particular, converting RDF 2004 plain literals to
RDF 1.1 strings could identify terms that were distinct in 2004.

A successful extension is always counted in Filter over Join. Its
multiplicity is the product of the input multiplicities, summed over
all pairs producing the same mapping. Only the last row of this table
changes the output. For example, on the following pattern both copies
of the left solution have a compatible extension. The comparison on
the unbound variable raises an error.

```sparql
SELECT ?x WHERE {
  VALUES ?x { 1 1 }
  OPTIONAL { VALUES ?y { 2 } FILTER (?missing > 0) }
}
```

The 2013 formula yields zero rows. The draft yields two copies of
`?x = 1`. In a query probe the existing reference evaluator returned
two copies with both parser and EBV settings. **Changing the parser or
the EBV version does not select a different Diff clause.**

## Independent definitions

[JoinExistence](../formal/lean4/L4Factoidal/SPARQL/JoinExistence.lean)
proves existence and characterises the support of Join directly from
the finiteness of the two bags. It also proves that a pair admits a
merge exactly when the mappings are compatible. The proof permits
several pairs to produce the same result.

[LeftJoinSpec](../formal/lean4/L4Factoidal/SPARQL/LeftJoinSpec.lean)
states Filter, Diff and LeftJoin over finite partial functions and
multisets. The condition supplies an optional Boolean for each mapping
at a fixed dataset, active graph and expression context. Both readings
assume a fixed outcome per mapping and the appropriate RDF term
alphabet. The comparison holds those inputs fixed. It does not model
changes to expression evaluation or nondeterministic functions.

[LeftJoinLaws](../formal/lean4/L4Factoidal/SPARQL/LeftJoinLaws.lean)
proves existence and uniqueness under both texts. `LeftJoin.card_change`
gives the exact change in multiplicity for every mapping. It is the
entire left multiplicity in the last row of the table and zero otherwise.
`LeftJoin.rec11_iff` gives the necessary and sufficient condition for
the draft result to satisfy the 2013 formula.

The [graph algebra](20261223-sparql-graph-algebra.md) also contains a
counterexample independent of either operation on rows. A union of two
empty BGPs supplies two copies of the empty solution. LeftJoin with a
third empty BGP and an error condition gives that solution multiplicity
zero in 2013 and two in the draft.

## Implementations and tests

[LeftJoinRefinement](../formal/lean4/L4Factoidal/SPARQL/LeftJoinRefinement.lean)
proves the existing nested-loop and hash operations implement the draft
formula if their Boolean predicate recognises precisely the merges
with EBV true. The left rows must have unique variable keys. Repeated
rows and different key orders are permitted. The proof of
`hashLeftJoin_rec11_iff` identifies exactly when the same answer
also satisfies the 2013 definition.

The separate reference operation `BagRefinement.leftJoinRec11` receives
an optional Boolean. It implements the 2013 formula, including errors,
when its test agrees with the supplied EBV on every actual join row.
The existing query path in [QueryPattern.lowerWith](../formal/lean4/L4Factoidal/SPARQL/Query.lean)
uses `ebvOrFalse` at the LeftJoin boundary. It cannot recover the
distinction afterwards. The [separate SELECT client](20261223-sparql-optional-query.md)
preserves all three values. The default path is unchanged.

[LeftJoinTests](../formal/lean4/L4Factoidal/SPARQL/LeftJoinTests.lean)
contains a kernel-checked counterexample to 2013 compliance of the
Boolean hash operation. Additional tests cover an empty right bag,
conflicting bindings, repeated rows, mixed successful and failing
extensions, and different layouts of the same partial function.

The W3C SPARQL 1.0 `optional` and `optional-filter` manifests provide
7 and 5 tests. A standalone run of the reference parts of the harness
matched all 68 result rows with no skips. These fixtures did not reveal
the error case above. The reference run used the manifest reader,
evaluator and row comparison without the shipped engine or lenient
modes. The [project gate](../tools/check-w3c-semantics.sh) requires
all 12 cases through the regular harness. To reproduce the focused
checks from `formal/lean4` with the harness dependencies built, run

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.SPARQL.LeftJoinTests
lake env lean --run Harness/Main.lean --quiet \
  ../../third_party/testing/w3c/sparql/sparql10/{optional,optional-filter}/manifest.ttl
```
