# OWL 2 RDF-Based class and ontology witnesses, 23 December 2026

The [2012 RDF-Based Semantics](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
places conditions on every interpretation. A model can establish
consistency or refute entailment. Failure to find one gives neither
an inconsistency proof nor an entailment proof.

The new constructions are clients of the same §§4–5 specification,
at the [joint datatype map](20261222-owl-rdf-datatype-models.md).
They retain the external lexical assumptions and XML value pair,
both RDF 2004 readings and both tuple settings. The finite matrix
of representative resources is checked in Lean. The domain also
contains the datatype and witness resources of the expanded model.
No size bound on OWL interpretations enters the specification.

## A singleton containing the empty class

The seven Approved consistency cases `WebOnt-disjointWith-003`
through `-009` use singleton class intersections. In a model of
these premises the names and intersection expressions can co-denote
the empty class. The empty class is disjoint with itself. Its
singleton intersection is again empty.

[The extended interpretation](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassList.lean)
retains a chain of six cells whose first element denotes `owl:Thing`.
A separate seventh cell has first element `owl:Nothing` and rest
`rdf:nil`. This is a one-element list. It differs from the empty
list, whose intersection is universal. [The proof of the possible
readings](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/ClassListEdges.lean)
checks every sequence in this interpretation. The Boolean and
relation tables include the converse conditions on class expressions,
disjoint union, enumerations and groups of disjoint classes.

[ClassListCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/ClassListCheck.lean)
can try this assignment if the previous one fails. It checks every
ground triple after applying the assignment consistently to shared
names. `plan_congr` and `check_congr` show that acceptance depends
only on membership in the graph. This representation imposes no
unique-name assumption or general list well-formedness condition.

## Links between ontologies

[OntologyModel](../formal/lean4/L4Factoidal/OWL/RdfBased/OntologyModel.lean)
covers declarations and the five ontology links of Table 5.3.
In this model every resource is an ontology, every property is an
ontology property, and each of the five links has the universal
binary extension. The model is deliberately permissive. The
[interpretation proof](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/OntologyTables.lean)
checks its compatibility with the rest of the semantic tables.

The cases `WebOnt-backwardCompatibleWith-001`, `-002` and
`WebOnt-imports-012` have single-graph witnesses. The second is
Approved. An `owl:imports` triple can be true in this graph without
the checker loading any documents. Catalogue tasks requiring import
resolution remain separate. The checker also has negative controls
for graph shapes outside this search.

## Why DisjointClasses-001 differs across semantics

The premise declares Boy and Girl disjoint and makes Stewie an
instance of Boy. The [Direct result](test-results/owl-direct-validity.tsv)
is positive in Functional Syntax and RDF/XML. Stewie must belong to
the set complement of Girl.

The unmodified RDF conclusion has a further requirement. A blank
node must denote a class that stands in `owl:complementOf` to Girl.
[The witness equivalence](../formal/lean4/L4Factoidal/OWL/RdfBased/DisjointComplementWitnessTests.lean)
proves that the existence of that resource is exactly what is
needed in every premise model, accounting for the declarations
and ontology headers too.

* [One model](../formal/lean4/L4Factoidal/OWL/RdfBased/DisjointComplement.lean)
  assigns Boy and Girl to the classes of reflexive and irreflexive
  properties. The latter has no complement edge with any resource,
  in either direction. The vocabulary covers the conclusion and
  every assignment of its blank nodes fails.
* A second model assigns Boy to the universal class and Girl to the
  empty class. Both graphs hold together. Inconsistency of either
  graph cannot explain the first model.
* With the extra existence hypothesis from informative Table 8.2,
  the conclusion follows. The [comprehension review](20261222-owl-comprehension-scope.md)
  explains why all informative hypotheses cannot safely be assumed
  together. Transforming graphs under §7 would also change the question.

This is a disagreement with an Approved positive expectation under
the present formalisation of the normative tables on the original
graphs. It warrants review of both the formalisation and the test's
intended reading. The replay leaves it visible and awards no match.

## Reproducing the review

The [catalogue](../third_party/testing/owl/all.rdf) supplies the labels
and the RDF/XML inputs. The checker receives just the graph
presentations. [OwlRdfReplay](../formal/lean4/Harness/OwlRdfReplay.lean)
compares the evidence on each accepted presentation with the evidence
on its reversal and on two copies concatenated. It checks the label
separately. These tests complement the set invariance proofs.
Parsing RDF/XML and running the catalogue are executable checks.

```sh
cd formal/lean4
lake build L4Factoidal.SemanticsImports Harness.OwlRdfReplay \
  L4Factoidal.OWL.RdfBased.ClassListCheckTests \
  L4Factoidal.OWL.RdfBased.OntologyModelCheckTests \
  L4Factoidal.OWL.RdfBased.DisjointComplementWitnessTests \
  L4Factoidal.OWL.RdfBased.ValidityTransferTests \
  L4Factoidal.OWL.RdfBased.JointRestrictionCheck \
  L4Factoidal.OWL.RdfBased.MaximumCheck L4Factoidal.OWL.RdfBased.InverseMaximumCheck \
  L4Factoidal.OWL.RdfBased.SharedValueCheck L4Factoidal.OWL.RdfBased.DistinctMaximum \
  L4Factoidal.OWL.RdfBased.DataClashCheck
lake env lean Harness/OwlRdfJointReview.lean
```

The full list of replay dependencies and the comparisons against
all reviewed rows are in [check-w3c-semantics.sh](../tools/check-w3c-semantics.sh).
From the repository root the strict audit is

```sh
python3 tools/owl-catalogue-audit.py --strict-rdf \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv
```

Without `--strict-rdf` the command checks the table formats, task
identities, evidence methods, input diagnoses and outcome polarities.
Strict mode additionally requires every label to match and each
positive and negative match to have its required consistency evidence
at the same map. It checks the pinned suite. Even a complete table
would leave the handling of other input documents and parameters open.

## Results at the pinned revision

The [joint table](test-results/owl-rdf-joint-models.tsv) changes 11
formerly unknown outcomes. Ten are consistency matches, eight of them
Approved. The remaining row is the Approved disagreement above.
All previous matches and disagreements are retained.

| RDF-Based tasks | Matches | Disagreements | Unknown | Matches with all required model evidence |
|---|---:|---:|---:|---:|
| All 699 | 372 | 21 | 306 | 346 |
| Approved 500 | 268 | 11 | 221 | 253 |

There are 149 rule matches and 223 joint-map matches, with no overlap.
Of the 130 positive matches, 107 have a separate premise model.
Of the six negative matches, three have a model of the non-conclusion.
That leaves 26 matches with outstanding evidence under Conformance
§3.1.2. These count once, alongside 21 disagreements and 306 unknowns,
giving **353 outstanding tasks** in the strict audit.

Of the 306 unknowns, 172 involve non-resource terms. Another 95 are
resource-only tasks without evidence, 26 lack normative RDF/XML, 12
require an import context and one has a premise parse failure. The
[rule table](test-results/owl-rdf-rule-transfer.tsv) and the
[substitute-map table](test-results/owl-rdf-example-models.tsv) are
unchanged. The latter contributes no matches to this score.
