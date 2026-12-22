# OWL 2 RDF-Based consistency and class identity

22 December 2026

## Two classes can have exactly the same members

The Approved test `WebOnt-I4.6-004` asks whether equivalence of two
classes entails identity of the classes themselves. Under
[OWL 2 RDF-Based Semantics, Table 5.9](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Semantic_Conditions_for_the_Vocabulary_of_OWL_2)
the answer is **no**. There are two separate model obligations.

* The [first model](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/Coextensive.lean)
  contains two different resources whose extensions both consist of
  all literal values. Neither name adds a datatype map entry. Use
  these resources for the class names in the premise. The equivalence
  edge holds. Every blank node assignment for the proposed conclusion
  still requires the two named resources to be equal.
* In a second model both names can denote `owl:Thing`. All class
  declarations and the identity assertion hold together. This proves
  the independent consistency of the non-conclusion required by
  [OWL 2 Conformance §3.1.2.2](https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/#Semantic_Tests).

[DistinctClasses](../formal/lean4/L4Factoidal/OWL/RdfBased/DistinctClasses.lean)
checks the complete premise against a proposed assignment. Its
auxiliary IRIs select resources in a particular witness. No unique
name assumption or special interpretation of URNs enters the semantic
tables. The [kernel example](../formal/lean4/L4Factoidal/OWL/RdfBased/ValidityTransferTests.lean)
checks both obligations. A separate XML test resolves the relative
`rdf:about` references and `rdf:ID` fragments against their respective
bases in the catalogue. Both documents refer to the same pair.

## Premise models

[ResourceModels](../formal/lean4/L4Factoidal/OWL/RdfBased/ResourceModels.lean)
selects an assignment for a graph of resource triples. Each selection
has a consistency proof for the [shared datatype map](20261222-owl-rdf-expanded-model.md)
under the same external assumptions, including two distinct accepted
XML forms. These results apply at either RDF reading and either
multiple-property setting. Searches can fail on consistent graphs.
The proof of `find_congr` depends only on triple membership, so
permutation and duplication preserve even the choice of method.

| New evidence | New consistency matches | Why the construction works |
| --- | ---: | --- |
| [Empty property](../formal/lean4/L4Factoidal/OWL/RdfBased/EmptyRange.lean) | 6 | Domain and range constrain existing pairs. Any number of class bounds can hold together for an empty property. |
| [Disjoint classes and properties](../formal/lean4/L4Factoidal/OWL/RdfBased/DisjointModel.lean) | 3 | Reflexive and irreflexive properties give disjoint classes with members. Identity and inequality supply disjoint relations. |
| [Additional ground facts](../formal/lean4/L4Factoidal/OWL/RdfBased/AdditionalFacts.lean) | 10 | The proof separates facts about complements and identity from choices specific to the model, including which properties are annotation properties. |

The search clients and catalogue reader stay outside the W3C
definitions. Candidate facts must hold in the same interpretation.
One assignment covers repeated names and blank nodes across every
triple. A successful search cannot combine separately consistent
fragments with incompatible assignments.

## Results and limits

The [joint replay](test-results/owl-rdf-joint-models.tsv) gained 19
consistency answers and one negative entailment answer over the
[previous review](20261222-owl-comprehension-scope.md). The 149
[rule results](test-results/owl-rdf-rule-transfer.tsv) are unchanged.
Together they yield the following comparison.

| Catalogue tasks | Matches | Disagreements | Unknown | Positive matches with a premise model | Negative matches with a non-conclusion model |
| --- | ---: | ---: | ---: | ---: | ---: |
| All 699 | 326 | 16 | 357 | 85 / 130 | 1 / 6 |
| Approved 500 | 231 | 10 | 259 | 66 / 98 | 1 / 2 |

The final two columns count evidence for the additional conditions
on semantic tests. Twelve existing positive matches gained a premise
model. A match still counts only once. All five other negative matches
involve goals requiring a list, while the model used to refute them
has no `rdf:first` edges. Those goals still need independent models.
The 16 disagreements remain explicit. No informative comprehension
assumptions were added to the normative interpretation conditions.

The [combined audit](../tools/owl-catalogue-audit.py) checks the
identity, polarity and input scope of every recorded row against the
catalogue. It reports 146 resource cases without evidence, 172 with
non-resource terms, 26 without normative RDF/XML, 12 requiring import
context and one premise parse failure. Parsing and execution of the
replay remain implementation steps. These figures describe progress
on this catalogue and do not establish processor conformance.
