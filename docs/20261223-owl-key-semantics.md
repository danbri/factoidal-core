# Keys, inverse functionality and named individuals, 23 December 2026

A key can identify two individuals with a shared value. It places
no upper bound on how many values either individual may have.
The two OWL 2 semantics differ about which individuals a key covers.

## What the specifications say

[DirectSingletonKey](../formal/lean4/L4Factoidal/OWL/DirectSingletonKey.lean)
gives equivalences for the one-property cases of Table 9 in both
editions of OWL 2 Direct Semantics.

* In [2009](https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/#Keys)
  the name test uses individual names occurring in the axiom closure
  of the ontology under consideration.
* In [2012](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/#Keys)
  the interpretation supplies NAMED. Both sources and any shared
  object value must belong to it. A shared data value is an element
  of the data domain.

For a key on owl:Thing with one object property, inverse functionality
suffices. The converse holds if the endpoints of every edge pass the
name test. For a data property it suffices that all sources pass it.
The latter result is a statement about a relation. OWL 2 DL has
no InverseFunctionalDataProperty axiom.
[DirectKeyTests](../formal/lean4/L4Factoidal/OWL/DirectKeyTests.lean)
gives counterexamples to dropping the name conditions. In one case
the shared object value lies outside NAMED. In another case one
subject lies outside NAMED.

[Table 5.14 of RDF-Based Semantics](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
quantifies over the class extension, including unnamed resources.
[SingletonProperty](../formal/lean4/L4Factoidal/OWL/RdfBased/SingletonProperty.lean)
proves that whenever a list reads as the single property p, a key
on owl:Thing using that list is equivalent to inverse functionality
of p. For a proper subclass the uniqueness condition applies only
to sources in that class. A one-step property chain similarly gives
exactly the corresponding subproperty condition. These statements
do not require every list head to have a unique reading.

The [string identity law](../formal/lean4/L4Factoidal/OWL/RdfBased/StringIdentity.lean)
uses the RDF 2004 vocabulary of each actual occurrence. Given untagged
plain literals or valid xsd:string forms, their denotations agree
exactly when their texts agree. This does not identify the RDF terms.
It also does not justify comparing the spelling of two integer literals
to decide whether they have different values.

## Two interpretations used by the checkers

The [first model](../formal/lean4/L4Factoidal/OWL/RdfBased/DataKeyModel.lean)
has an inverse-functional data property with extension
`{rdf:nil} × LV`, writing rdf:nil for its denotation and LV for the
literal values. It can have many values. Its singleton list has
a key link from every class, including the added datatypes. The
corresponding chain links include all superproperties, including
the facet properties in this interpretation. The finite proposal
uses point 17 for the property and 42 for its list cell. Lean checks
the semantic conditions on the expanded domain.

The [second model](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/AllValues.lean)
uses the same domain. Here every resource is a literal value, every
class a datatype and every property a data property. The model
assigns six vocabulary names differently. In particular, the
universal data and object properties coincide. The proofs check the
[affected RDFS axioms](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/AllValuesBasis.lean),
[OWL vocabulary](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/AllValuesVocabulary.lean)
and [other semantic conditions](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/AllValuesTables.lean),
including the two forms of negative property assertion. All typed
literals admitted by this witness have lexical values at mapped names.
A method that admitted ill-typed literals would have to address the
requirement that their denotations lie outside LV.

This second choice lets a data property give the same value to
members and non-members of a class. In the
[scoped key countermodel](../formal/lean4/L4Factoidal/OWL/RdfBased/ScopedKeyModel.lean)
the class contains just the denotation of rdf:nil. Peter and
Peter_Griffin denote that resource. StPeter denotes another one.
The checker verifies every triple, including the class assertions.
The absence of a membership assertion supplies no negative fact.
A separate interpretation witnesses the consistency of the proposed
equality, as required by [OWL 2 Conformance §3.1.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Semantic_Tests).

The assignment heuristics and the generated finite data are clients
of the specifications. Reordering or duplicating triples cannot
change acceptance. For the accepted graphs with literal values,
the proofs establish that RDF 2004 preimages exist. For an entailment
test they cover every pair of such readings, with the same datatype
parameters, RDF reading and tuple choice throughout. The replay uses
[AliasJoint.admitted](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasJoint.lean)
for IRIs and [AliasProjection.language](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasProjection.lean)
for RFC 3066 subtag shape. Registration is a separate question.
Constructing these models requires two distinct legal XML lexical
forms. These results are conditional on the supplied datatype meanings.
The parser and catalogue replay are executable checks outside the
independent specifications.

## Two distinct premises in Keys-007

The [syntax comparison](20261222-owl-syntax-alignment.md) already
separates the two normative documents. The Functional-Style Syntax
premise states `SubClassOf(:Man :Person)`. The RDF/XML premise omits
that axiom. The new regression checks both pinned documents and the
recorded Direct comparison.

[KeyWitness](../formal/lean4/L4Factoidal/OWL/RdfBased/KeyWitness.lean)
proves the consequence of adding that link under RDF-Based Semantics.
The existential filler is a Man with the same key value as Peter.
If every Man is a Person, the key forces the filler to coincide with
Peter. Direct Semantics can leave the filler outside NAMED. The
theorems start from the semantic premises, with a shared value.
Neither is evidence for adding a missing triple to the RDF/XML input.

## Results

All seven changes to the [joint replay](test-results/owl-rdf-joint-models.tsv)
are Approved tasks. The method sees the graph alone. The catalogue ID
and expected result are used only when reporting the outcome.

| RDF-Based task | New evidence |
|---|---|
| Consistency of `New-Feature-Keys-001`, `-003` and `rdfbased-sem-char-inversefunc-data` | A model for each premise, completing the evidence for three earlier positive entailments as well |
| Consistency of `New-Feature-Keys-004` and `-005` | A model allowing multiple data values on one source |
| Inconsistency of `New-Feature-Keys-006` | Functionality forces two different string values to coincide |
| Negative entailment in `New-Feature-Keys-004` | A countermodel and a separate model of the non-conclusion |

The [examples](../formal/lean4/L4Factoidal/OWL/RdfBased/DataKeyCheckTests.lean)
check the transcribed graphs in Lean. Replaying the catalogue also
checks evidence after reversing and doubling each input list. The
new checkers have stronger proofs that every list with the same
members gives the same decision.

The [previous review](20261223-owl-rdf-distinct-models.md) found 398
matching answers, 390 with the required models. Combining the 149
rule results and 256 joint results now gives the following totals.

| Selection | Matching answers | Matches with required evidence | Disagreements | Unknown |
|---|---:|---:|---:|---:|
| All 699 | 405 | 400 | 22 | 272 |
| Approved 500 | 289 | 285 | 12 | 199 |

The strict audit still finds **299 outstanding tasks**. In addition
to the disagreements and unknowns, three positive matches still need
a premise model, and two negative matches need a model of the
non-conclusion.

* The missing premises are `WebOnt-I4.5-001`,
  `rdfbased-sem-restrict-maxcard-inst-obj-one` and
  `rdfbased-sem-restrict-maxqcr-inst-obj-one`.
* The missing non-conclusions are `WebOnt-description-logic-902`
  and `WebOnt-description-logic-904`.

[Expanded.noMaximum](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/RangeLimits.lean)
explains a limit of the current model construction. Keep the
interpretation of rdf:type and interpret xsd:nonNegativeInteger by
one of the fresh datatype resources. Under the vocabulary conditions,
renaming the remaining IRIs leaves both maximum cardinality predicates
empty. To witness those two premises while preserving these choices,
we need different property extensions. This result concerns the
specific construction. It imposes no extra condition on OWL models.

## Verification

From `formal/lean4`, build the declarations and small examples.
The shell expression selects the direct imports of the three
catalogue replays.

```bash
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.DirectKeyTests \
  L4Factoidal.OWL.RdfBased.DataKeyCheckTests \
  L4Factoidal.OWL.RdfBased.DataClashCheckTests \
  L4Factoidal.OWL.RdfBased.Model.Expanded.RangeLimits \
  $(awk '/^import / {print $2}' Harness/OwlRdf{Rules,Joint,Model}Review.lean | sort -u)
lake env lean Harness/OwlRdfRulesReview.lean
lake env lean Harness/OwlRdfJointReview.lean
lake env lean Harness/OwlRdfModelReview.lean
```

The [semantics gate](../tools/check-w3c-semantics.sh) compares the
rows to the checked-in evidence. From the repository root, run

```sh
python3 -I tools/foundation-gate.py
python3 tools/test-owl-catalogue-audit.py
python3 tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv --strict-rdf
```

The strict check exits with status 1 while any obligation remains.
The separate replay with substitute datatype meanings contributes no
credit. The [Direct DL results](20261222-owl-compatibility.md) are
reported separately.
