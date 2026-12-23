# OWL 2 intersections of existential and universal restrictions

23 December 2026

Two Approved consistency tests combine list structure with property
restrictions. Both [RDF/XML premises](../third_party/testing/owl/all.rdf#L62528)
supply an ontology declaration. The catalogue comments describe a
revision of the earlier WebOnt inputs to include that statement.
This comparison uses the revised OWL 2 catalogue.

| Test | Universal operand | Existential operand | Consequence |
| --- | --- | --- | --- |
| [WebOnt-miscellaneous-102](../third_party/testing/owl/all.rdf#L62528) | All p successors are in A | Some p successor belongs to S | There is a p successor in both A and S. |
| [WebOnt-miscellaneous-103](../third_party/testing/owl/all.rdf#L62593) | All p successors are in A | Some q successor belongs to S | The q successor is in A if it is also a p successor. |

In each test `:i` belongs to the intersection. Here A and S stand for
`:a` and `:s`. The two spellings of the property in 103 allow one
common denotation in a consistency witness. No distinct-names
principle applies. In 102 the repeated declaration of `:p` contributes
only one triple.

The [Direct checks](test-results/owl-checked-mapping.tsv) already
confirmed both answers under either reading of Mapping Table 5.
The [structural membership checks](test-results/owl-direct-membership.tsv)
put each recovered ontology in OWL 2 DL and outside EL, QL and RL.
The RDF-Based results below require their own model.

## Consequences of the specification

[IntersectionRestrictions](../formal/lean4/L4Factoidal/OWL/RdfBased/IntersectionRestrictions.lean)
uses Tables 5.4, 5.6, 5.8 and 5.9 of the
[2012 RDF-Based Semantics](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/).
For any sequence reading of an intersection, `witness` selects one
successor for the existential operand. Every universal operand that
applies to that edge constrains the same successor. Other existential
operands can have their own witnesses. When these two operands exhaust
the sequence, `extension` proves the converse as well, including
repetitions and either order.

There is a useful test of the quantifiers. Add the hypothesis that A
and S are disjoint. If some individual is still in the intersection,
a q successor must lie outside the p relation at that individual.
Consequently q and p denote distinct properties and q cannot be a
subproperty of p. If the inclusion holds, the intersection is
equivalent to `owl:Nothing`. This reasoning would rule out 102 with
such a disjointness axiom. Neither input asserts disjointness.

## A witness in the implementation layer

A model of the list triples and a separate model of the restriction
triples do not suffice. The two uses of a restriction node must agree.
The model construction keeps the resource domain, literal assignment
and property extensions fixed throughout.

1. [Basis.reassign](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/BasisTransport.lean)
   preserves the RDF and RDFS axiomatic triples, including the entire
   family of container membership properties. It also preserves the
   datatype and facet conditions when the relevant names are fixed.
2. [LinkedList](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/LinkedList.lean)
   combines the collection model with five restriction denotations.
   The [vocabulary](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/LinkedListVocabulary.lean)
   and [other table proofs](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/LinkedListTables.lean)
   check the new interpretation. The
   [construction](../formal/lean4/L4Factoidal/OWL/RdfBased/Model/Expanded/LinkedListExistence.lean)
   works with the 33-name joint datatype map in both tuple modes.
3. The [checker](../formal/lean4/L4Factoidal/OWL/RdfBased/LinkedListCheck.lean)
   proposes list cells and assigns the properties to
   `owl:topObjectProperty`. In these examples the fillers, restrictions
   and intersection denote the universal class. Both positions of the
   list survive. Each position can refer to the same class. The
   [soundness proof](../formal/lean4/L4Factoidal/OWL/RdfBased/LinkedListModel.lean)
   checks every statement against the combined interpretation.
   A failed proposal leaves consistency open.

The [regressions](../formal/lean4/L4Factoidal/OWL/RdfBased/LinkedListCheckTests.lean)
include the common successor in 102 and conditional property separation
in 103. Reversal and repetition of the input triples preserve the answer.
Changing a list cell to conflict with a property use defeats the proposed
assignment. The semantic object is a set of RDF 2004 statements.
The input list used by the checker is one presentation of that set.

The joint-map construction still requires a pair of legal XML forms,
the external datatype parameters and the stated vocabulary and syntax
conditions. The catalogue replay uses its IRI and language tests.
The recovered resource graphs are the starting point for the proofs.
Correctness of extracting the XML and reading RDF/XML remains separate.

## Results

The [joint replay](test-results/owl-rdf-joint-models.tsv) changes just
these two consistency answers. They are disjoint from the 170 rule
matches. All 34 earlier disagreements on projected graphs remain.
The other comparisons retain the same prefix and import policies.

| Cumulative evidence | Matches | Approved matches | Disagreements | Unknown |
| --- | ---: | ---: | ---: | ---: |
| Joint map alone | 341/699 | 246/500 | 34 | 324 |
| With rule evidence on projections | 511/699 | 385/500 | 34 | 154 |
| With exact RDF/XML evidence | 515/699 | 386/500 | 34 | 150 |
| With selected imports and strict prefixes | 523/699 | 388/500 | 34 | 142 |
| With tolerant prefixes, withholding forward facet evidence | 532/699 | 397/500 | 34 | 133 |
| Also count the [printed Table 5.7 results](20261223-owl-forward-facets.md) | 537/699 | 401/500 | 36 | 126 |

The projected results leave 34 tasks without evidence on parsed
resource inputs. These are 23 consistency questions, nine positive
entailments and two negative entailments.

## Reproduction

Run in Bash from `formal/lean4/`.

```bash
set -eo pipefail
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.RdfBased.LinkedListCheckTests \
  Harness.OwlRdfReplay L4Factoidal.OWL.RdfBased.ValidityTransferTests
lake env lean Harness/OwlRdfJointReview.lean | grep $'^ROW\t' | cut -f2- |
  diff -u ../../docs/test-results/owl-rdf-joint-models.tsv -
python3 -I ../../tools/test-owl-catalogue-audit.py
python3 -I ../../tools/owl-forward-audit.py
python3 -I ../../tools/owl-forward-audit.py --prefix-mode tolerant --omit-forward-facets
python3 -I ../../tools/owl-forward-audit.py --prefix-mode tolerant
```

## Verification scope

The targeted Lean build passed for 417 targets (1,600 jobs). The hygiene
audit checked 5,878 axiom reports and passed. All 250 Python OWL audit
tests and 17 foundation tests passed. The foundation gate reports the
same 59 existing import violations. The repository-wide tail recursion
gate still fails on the same 102 declarations as before this change.
The strict OWL completeness checks still fail on the gaps above.
