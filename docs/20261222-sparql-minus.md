# SPARQL 1.1 MINUS, 22 December 2026

The [Recommendation, §§18.3 and 18.5](https://www.w3.org/TR/2013/REC-sparql11-query-20130321/#defn_algMinus)
uses partial functions for solution mappings and multisets for solutions.
RDF triple multiplicities have no bearing on the definition of an RDF graph.
In a SPARQL result, two occurrences of the same mapping can both matter.

[MinusSpec](../formal/lean4/L4Factoidal/SPARQL/MinusSpec.lean) imports only
[BagSpec](../formal/lean4/L4Factoidal/SPARQL/BagSpec.lean). A mapping on
the left is excluded if a mapping present on the right agrees with it on
all shared variables and they share at least one variable. The result has
zero copies of excluded mappings and the full left cardinality of every
other mapping.

The proofs give existence and uniqueness, invariance under changes to
positive multiplicities on the right, and the law for subtracting a union.
Subtracting a bag from itself preserves every copy of the empty mapping.
A compatible pair with disjoint domains cannot remove a row.

[MinusRefinement](../formal/lean4/L4Factoidal/SPARQL/MinusRefinement.lean)
relates the reference and hash procedures to this relation. It uses the
same denotation of rows and bags as the join proof. Only the left input
needs the representation condition that each row has at most one binding
per variable. Duplicate rows are unrestricted on either side. A lookup
on the right observes just the denoted partial function. On the left,
the compatibility loop inspects every stored pair. The
[counterexample](../formal/lean4/L4Factoidal/SPARQL/MinusTests.lean)
shows how a hidden conflicting second value could invalidate the proof
without this condition.

## Verification

The combined Lean build passed with 372 jobs. It included the specification
import gate and the new tests for multiplicities, partial bindings,
variable order, conflicts, empty domains and the hash key path.
The source gate found 156 independent specifications. No exception
was added. No query evaluator code changed.

A separate focused replay of the [W3C negation manifest](../third_party/testing/w3c/sparql/sparql11/negation/manifest.ttl)
matched all 12 SELECT results, including all eight queries containing
MINUS. It used the repository's manifest, Turtle and SPARQL readers,
`evalSelect`, the XML results reader and `compareSelectRows` with the
query's ordering flag. All variable sets matched. The full and partial
minuends each produced two rows. The outer GRAPH disjointness case
produced one. This replay exercised the reference query route. The
hash MINUS proof applies independently at the algebra operation.

To build the focused proofs from `formal/lean4` run

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.SPARQL.MinusTests
```

To exercise the same manifest through the broader project runner use

```sh
lake exe l4w3c --quiet ../../third_party/testing/w3c/sparql/sparql11/negation/manifest.ttl
```

The repository-wide suite was outside this focused run. In particular
the older BagTests target brings in storage backend agreement and its
dependencies. Its separate build was interrupted after BagRefinement
succeeded. The new proofs use BagRefinement directly.
