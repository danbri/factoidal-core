# An infinite model for OWL 2 RDF-Based Semantics

The [extension to fresh names](20261222-owl-rdf-name-models.md)
uses this interpretation to exhibit models and countermodels for
resource graphs and to test claims about the existence of lists.

Lean checks two independent results about the [2012 Recommendation](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/).

1. The identity and negative assertion conditions already force
   infinitely many resources. The result needs no datatype assumptions.
2. A single infinite interpretation satisfies the entire conjunction of
   [Tables 5.1–5.15](20261222-owl-rdf-based-tables.md). It extends to
   the [RDF 2004 and RDFS conditions](20261222-rdf-2004-owl-models.md)
   for a specific **substitute datatype map**. Both RDF readings and
   both settings of the tuple option have models.

This rules out a contradiction in the combined predicates that would
make every graph follow for every possible choice of external meanings.
Whether they have a model for the actual standard datatype and facet
meanings remains open. The construction supplies no new catalogue
score and makes no claim about Direct Semantics.

## Why finite universes fail

[NegativeInfinity](../formal/lean4/L4Factoidal/OWL/RdfBased/NegativeInfinity.lean)
derives this consequence of §§5.3, 5.9 and 5.15. For any resource
`a`, the pair `(a,a)` is missing from `owl:differentFrom`. The
second row of Table 5.15 requires a witness `z` with the three links
to source `a`, property `owl:differentFrom` and target `a`.

If the same witness were used for a different resource `b`, the
source link for `a` and target link for `b` would also participate
in the first row. They would deny `a owl:differentFrom b`. So the
witnesses give an injection of the resource domain into itself.

The denotations of `owl:sameAs` and `owl:differentFrom` are distinct
because the two extensions disagree on every diagonal pair. Their
missing `owl:sameAs` edge needs a witness with *different* endpoints.
No earlier diagonal witness can provide it. Iterating the injection
from this additional witness embeds the natural numbers in the
extension of `owl:NegativePropertyAssertion`.

This applies even to the empty input. A finite diagram alone cannot
serve as a countermodel to entailment under these conditions.

## How the example works

All files under [Model](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/)
are clients of the definitions. The independent specification imports
none of them. The proof uses three ideas.

* [Universe](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Universe.lean)
  has fixed resources, infinite families of values and arbitrarily
  nested assertion resources. [Edges](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Edges.lean)
  defines the target link of a constructed witness by inspecting the
  edge it would deny. Its source is a strict subterm. This works even
  when assertions about assertion resources require further witnesses.
* [Projection](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Projection.lean)
  proves that the lower relation is exact on a 69-point sample after the
  [extension for enumerations](20261223-owl-singleton-models.md) and the
  [disjoint data properties](20261223-owl-disjoint-data.md).
  On the full universe, pairs lie between lower and upper bounds.
  Within each variable block three representatives suffice to preserve
  the equality pattern of the three resources used in a transitivity
  test. A different projection can be used for each triple.
* [Comparisons](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Comparisons.lean)
  and [Characteristics](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Characteristics.lean)
  use the bounds to prove positive universal conditions and lift concrete
  counterexamples from the sample. The existential and list conditions
  are checked separately. Only `rdf:nil` has a sequence reading.
  The empty sequence still forces witnesses for several converses.

The [offline generator](../tools/gen-owl-model.py) recomputes the class
and property extensions simultaneously from empty tables. For this
choice of representatives they stabilise after five updates. The
generator has no role in a build. Lean checks the resulting constants
against the semantic conditions, including both directions of the
equivalences. No convergence theorem or external solver is assumed.

## What the combined model exercises

[Table satisfiability](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Tables.lean)
is expressed by `Model.satisfiable`. The stronger
[`Toy.interpretation`](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Example.lean)
combines all tables with RDF 2004, RDFS, datatype interpretation,
vocabulary and literal conditions. It includes all numbered RDF
container membership properties. The graph examples use sets of
statements and the actual definitions of consistency and entailment.

The [tests](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Tests.lean)
include all strings consisting of zero or more copies of the letter
`a`. For example, take the premise
`owl:Thing owl:topDataProperty "a" .` in RDF 2004 syntax.

| Result under the example parameters | Published | Corrected |
|---|---|---|
| Premise is consistent | Yes | Yes |
| Entails `owl:Thing owl:topDataProperty "a"^^xsd:string .` | No | Yes |
| Entails `owl:Thing owl:differentFrom owl:Thing .` | No | No |

The published reading permits a vocabulary missing the typed term.
The [correction to §5.1](https://www.w3.org/2001/sw/RDFCore/errata#rdf-mt)
requires coverage of the well-typed literal. Both readings admit the
same plain string and the same property extension. In the final row,
all three IRIs are in the vocabulary and the property edge is absent.

### Limits of the witness

* [Data](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Data.lean)
  supplies all 33 names. Most denote the same datatype, with a numerical
  extension and no lexical forms. The example uses simplified lexical
  spaces for nonnegative integers, XML and strings, and empty facet
  spaces. The later [shared datatype construction](20261222-owl-rdf-datatype-models.md)
  proves that this resource interpretation cannot support standard
  numeric bounds. It assigns both minimum facets the same property.
  The [expanded model](20261222-owl-rdf-expanded-model.md) keeps the
  original sample, separates the facets and realises the shared map.
* [Names](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Names.lean)
  checks the restricted W3C IRI vocabulary used here. There are no
  language-tagged literals. The example covers ill-typed XML and
  unrecognised datatypes as well as valid literals.
* There are no `owl:onProperty` or `owl:onDatatype` links.
  Enabling the tuple option checks its conditions, but no nonempty
  property list occurs. The separate
  [Table 5.7 analysis](20261222-owl-rdf-based-tables.md#review-finding-on-table-57)
  now covers all 33 names under the shared construction.

## Reproduction

From `formal/lean4` run

```sh
lake build L4Factoidal.SemanticsImports \
  L4Factoidal.OWL.RdfBased.NegativeInfinityTests \
  L4Factoidal.OWL.RdfBased.Model.Tests
lake env lean Harness/OwlRdfRestrictionReview.lean
```

From the repository root the finite data can be reproduced independently.

```sh
python3 tools/gen-owl-model.py | diff - formal/lean4/L4Factoidal/OWL/RdfBased/Model/Matrix.lean
```

The focused build passed 533 jobs with 19 warnings in unchanged files.
The foundation gate passed with 203 independent modules and the same
59 exceptions. All 17 gate tests passed. The hygiene audit passed with
1,671 axiom reports. Every new module was reachable. The reachability
gate still reports 30 previously unreached modules. The separate
`WebOnt-equivalentProperty-005` catalogue entailment replay passed.
The full repository and full OWL suites were not rerun.
