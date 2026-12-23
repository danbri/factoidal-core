# Enumerated ranges and OWL 2 RDF-Based models, 23 December 2026

## What follows in every interpretation

[EnumerationProperties](../formal/lean4/L4Factoidal/OWL/RdfBased/EnumerationProperties.lean)
uses [Tables 5.5, 5.8 and 5.13](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Semantic_Conditions).
Suppose the range of a property is bounded by an enumeration and
each listed resource has an edge to itself. Then

* Inverse functionality is equivalent to the property consisting
  exactly of the pairs `(x,x)` for the listed resources. For an edge
  `(x,y)`, its target must be listed, so `(y,y)` is an edge. Inverse
  functionality forces `x = y`. Functionality, symmetry and transitivity
  follow, even for the empty enumeration.
* For a symmetric property and a two-position enumeration, the
  extension is either the diagonal or the whole square of the listed
  resources. The latter occurs if the two entries are related. Either
  way the property is transitive. Repeated positions are permitted.

[PropertyConsequences](../formal/lean4/L4Factoidal/OWL/RdfBased/PropertyConsequences.lean)
also gives an exact characterisation for the restriction used in
`WebOnt-I4.5-001`. A class equivalent to an existential restriction
on the inverse of a property with filler `owl:Thing` consists of
exactly its targets. A class bounds the range of the original
property if and only if it is a superclass of that restriction.
[IdentityLaws](../formal/lean4/L4Factoidal/OWL/RdfBased/IdentityLaws.lean)
uses the membership implication in the inference checker.

The statements concern resources in a semantic interpretation. They
do not require every syntactically different IRI to denote a different
resource. Nor do they require a resource for a new list or restriction.
[NominalWitnesses](../formal/lean4/L4Factoidal/OWL/RdfBased/NominalWitnesses.lean)
shows how additional hypotheses from the
[informative comprehension appendix](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Appendix:_Comprehension_Conditions_.28Informative.29)
supply such witnesses. The specification imports these mathematical
statements. It does not import the constructions below.

## Two interpretations for checking examples

[SingletonCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/SingletonCheck.lean)
proposes names for a resource graph. It checks every triple after
substitution. A success certifies a common assignment for repeated
occurrences. A failure leaves consistency open. `plan_congr`,
`check_congr` and `ResourceModels.find_congr` express invariance under
equality of the sets of triples. The sequence of entries in a list
still matters to the semantic tables.

The [first construction](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/SingletonExistence.lean)
uses the class with extension `{I(rdf:nil)}` for an enumeration and an
existential restriction. The property is its own inverse, with just the
pair `(I(rdf:nil),I(rdf:nil))`. The only restriction linked by
`owl:onProperty` is this singleton class. Its fillers under
`owl:someValuesFrom` are its superclasses, hence all contain the
unique target. This verifies both directions of the restriction clause.

The last two list cells have separate resources. Earlier cells can
coincide. A rest edge back to the same resource allows arbitrarily
long finite readings, including the six positions of the
`WebOnt-I4.5-001` premise. [SingletonTables](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/SingletonTables.lean)
checks **all** readings of every head. For example, the distinctness
condition for `owl:AllDifferent` can distinguish two equal entries
from one. Merely comparing the sets of entries would lose that fact.

The [second construction](../formal/lean4/L4Factoidal/OWL/RdfBased/SingletonCounter.lean)
uses the earlier collection interpretation with a name for the
same one-pair relation. It can satisfy the two-entry range premises
without assigning any pairs to `owl:onProperty`. The new
[disjoint class list](20261223-owl-group-witnesses.md) includes
`rdfs:Class` as an entry. Its head is in the extension of
`owl:Thing` and is the object of no `rdf:first` edge.
A name used solely as an individual of
`owl:Thing` can denote this resource. This omission is proved for
every possible subject, including a freshly assigned blank node.

The [generated finite sample](../tools/gen-owl-model.py) grew to 67 points
in this step and to 69 for [disjoint data properties](20261223-owl-disjoint-data.md).
Three additional property denotations describe the one-pair relation,
the alternative rest edges and the restriction link. The final three
points still represent arbitrary nested negative assertions.
[MatrixLaws](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/MatrixLaws.lean)
checks the widened row and column computations. These are certificates
for examples with infinite domains. The OWL specification puts no
67-resource bound on interpretations.

Both constructions use the joint datatype map, with its external
syntax and XML assumptions, for the selected RDF 2004 reading and
either tuple option. These results are conditional on those parameters.
They concern OWL 2 RDF-Based Semantics (2012). They do not change the
separate OWL 2 Direct Semantics or OWL 1 results.

## Reading the W3C cases

The [pinned catalogue](../third_party/testing/owl/all.rdf) lists all
three cases as Approved for Direct and RDF-Based Semantics. Each has
a consistency task and a positive entailment task. All six match in
the [default Direct DL table](test-results/owl-direct-witness-baseline.tsv).
The RDF-Based results depend on the graph assertions in the conclusion.

* In `WebOnt-I4.5-001`, the UK has Kinnock as a EuroMP. The inverse
  edge gives Kinnock a successor in `owl:Thing`. The restriction and
  class equivalence imply membership in `EuroMP`. That argument applies
  in every interpretation and does not require the six names to
  coincide. The existence proof can use a single resource for those
  names because the premise requires no differences.
* In `WebOnt-SymmetricProperty-002`, the property is symmetric. The
  conclusion also demands a list with a third value `c`. In the second
  interpretation `c` denotes a resource that cannot be the object of
  **any** first edge. No choice of the conclusion blank nodes works.
* In `WebOnt-TransitiveProperty-002`, the property is transitive.
  The conclusion also demands a restriction with an `owl:onProperty`
  edge. The second interpretation has none.

A countermodel to either of the last two positive entailments counts
as a disagreement with the catalogue. It is not a failing proof of the
property characteristic. This comparison concerns the formalised
normative tables and the chosen map. It does not adjudicate the test
suite or certify a complete implementation.

## Results

The [joint replay](test-results/owl-rdf-joint-models.tsv) changed five
rows out of 699. Three Approved consistency tasks now match. Two
Approved entailment tasks moved from unknown to disagreement. The
[rule](test-results/owl-rdf-rule-transfer.tsv) and
[example](test-results/owl-rdf-example-models.tsv) tables and the
[paired diagnostics](test-results/owl-rdf-first-omission.tsv) were
unchanged. The example map contributes no matches to the joint score.

| OWL 2 RDF-Based tasks | Matches | Disagreements | Unknown | Total |
|---|---:|---:|---:|---:|
| All statuses | 412 | 24 | 263 | 699 |
| Approved | 296 | 14 | 190 | 500 |

The 149 rule matches and 263 joint-map matches do not overlap.
All 130 positive matches have a premise model and all nine negative
matches have a separate model for the non-conclusion. Removing the
new consistency result for `WebOnt-I4.5-001` leaves the implication
in place but loses two fully supported answers. This is now an
[audit regression test](../tools/test-owl-catalogue-audit.py).
The answers with all required model evidence increase from 408 to 412.

The strict RDF-Based check still fails on 287 tasks. Of the 263
unknowns, 157 have a non-resource term, 67 lack evidence on resource
inputs, 26 lack normative RDF/XML, twelve need an import context and
one premise fails to parse. The 24 disagreements need separate review.
The [Direct baseline](test-results/owl-direct-witness-baseline.tsv)
was re-audited using the existing mapping log. Its strict check
still fails, with 364 matches, one disagreement and 46 unknowns on
411 tasks. No Direct parser or solver was changed.

## Verification

The 57 catalogue tests, 59 other OWL audit tests and 17 foundation tests passed.
The targeted Lake build passed 750 jobs, including the RDF-Based
models and tests, the specification import check, and selected
Direct, RDF, RDFS and SPARQL regressions. The 27 warning lines match
the preceding build. The hygiene audit read 2,792 axiom reports and
found no proof placeholders, user axioms or native decisions. The
foundation audit identified 302 independent modules with the same
59 permitted dependency exceptions. The same 30 Lean modules remain
unreachable from the registered build roots.

For the focused Lean checks use `formal/lean4` as the working directory.

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.RdfBased.SingletonCheckTests \
  L4Factoidal.OWL.RdfBased.ValidityTransferTests Harness.OwlRdfReplay \
  $(awk '/^import / {print $2}' Harness/OwlRdf{Rules,Model,Joint}Review.lean | sort -u)
lake env lean Harness/OwlRdfRulesReview.lean
lake env lean Harness/OwlRdfModelReview.lean
lake env lean Harness/OwlRdfJointReview.lean
```

From the repository root the following commands check the generated
data and the recorded tables. The strict audit requires agreement on
all catalogue tasks.

```sh
python3 tools/gen-owl-model.py | diff - formal/lean4/L4Factoidal/OWL/RdfBased/Model/Matrix.lean
python3 -I tools/foundation-gate.py
python3 tools/test-owl-catalogue-audit.py
python3 tools/owl-catalogue-audit.py --strict-rdf \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv
```
