# OWL 2 datatype restrictions and RDF-Based Table 5.7

23 December 2026

The same [seven Functional Syntax premises](test-results/owl-rdf-forward.tsv)
give five agreements and two disagreements under the RDF-Based
joint map and the printed property guard. The two disagreements are
particularly useful checks. One uses identical inclusive date bounds.
The other allows the second data property to take 18 while the first
takes 10. The [Direct checker](test-results/owl-checked-structural.tsv)
finds both consistent after prefix recovery.

## What the Recommendation says

The [2012 Mapping, Table 1](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/#a_DatatypeRestriction)
writes a datatype restriction as a resource with `owl:onDatatype` and
`owl:withRestrictions`. Each list position points to a fresh node with
one written facet edge. Two occurrences of the same pair still use
separate nodes. The graph itself is a set of RDF 2004 statements.

[Table 5.7](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#table-semcond-facets)
has a property variable for each position. Its antecedent requires
each property to belong to IP and to have the selected edge from its
position's node. The conclusions include membership in the interpreted
facet space IFS and an exact intersection of value sets.

There are two useful ways to instantiate that implication.

1. Choose the written property and literal at every position. Membership
   in the resulting datatype is then equivalent to membership in the base
   and in every selected facet's value set. This argument needs just
   this instance of Table 5.7.
2. Choose `owl:topObjectProperty` at every position and the same arbitrary
   resource as the value. [Table 5.3](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#item-semcond-properties-topobjectproperty)
   provides every required edge. For a nonempty sequence this forces
   every such value to be a facet argument. In the [joint datatype map](20261222-owl-rdf-datatype-models.md)
   the entity denoting the base datatype lies outside the value spaces
   from which facet arguments are drawn. That entity supplies a contradiction.

The second argument applies even when no individual belongs to the
class constrained by the restriction. It says nothing about whether
the bounds themselves conflict. We found no change to this guard in
the [reviewed W3C errata](https://www.w3.org/2001/sw/wiki/index.php?title=OWL_Errata&oldid=4787).
The interaction deserves specification review. The formal result depends
on the literal reading and the map construction. It does not establish
a defect in the catalogue or an official correction.

## What Lean proves

| Independent specification | Claim |
| --- | --- |
| [MappingForwardLists](../formal/lean4/L4Factoidal/OWL/MappingForwardLists.lean) | The new Table 1 rows cover some and all values from a restricted datatype, a data has-value superclass and binary disjoint data properties. The original data fragment retains its exact graph relation. |
| [MappingFacetSequence](../formal/lean4/L4Factoidal/OWL/MappingFacetSequence.lean) | A satisfying assignment yields a sequence of the right length. Each position has its corresponding interpreted facet edge under that same assignment. Fresh node labels may denote the same resource. |
| [ForwardFacetExtension](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardFacetExtension.lean) | The written selection supplies the guard. The conclusion for that selection alone gives the exact extension for an arbitrary facet interpretation. |
| [ForwardFacetConsequences](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardFacetConsequences.lean) | With the full guard every active element must be a facet argument of the mapped base. The joint-map specialisation excludes every translation in the fragment containing a nonempty restriction on a mapped datatype. |

The [finite check](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardFacetCheck.lean)
requires a supported, anonymous, unannotated document with no imports
or version IRI. A successful check proves that a translation exists.
The [reader theorem](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardListDocument.lean)
also records the prefix policy and graph validity, conditional on
the absolute IRI test implying the supplied reference grammar.
The [tests](../formal/lean4/L4Factoidal/OWL/RdfBased/ForwardFacetTests.lean)
use kernel reduction on all seven structural inputs and prove
refutation for all their translations. The proof begins at the
recovered structural object. Text parsing and catalogue extraction
remain separate implementation steps.

## Catalogue comparison

The [replay](../formal/lean4/Harness/OwlRdfForwardReview.lean) selects
evidence from the premise before comparing the test type. It checks
the same evidence on reversed and doubled axiom lists, compares each
recovered row set with a transcription and removes redundant prefix
declarations as a strict control. All seven premises redeclare a reserved
prefix. The original documents fail the strict header test.

| Test | Expected and checked Direct answer with grammar fragments | RDF-Based answer under the printed guard |
| --- | --- | --- |
| [consistent-dataproperty-disjointness](../third_party/testing/owl/all.rdf#L622) | Consistent | Inconsistent |
| [Consistent-dateTime](../third_party/testing/owl/all.rdf#L669) | Consistent | Inconsistent |
| [Contradicting datatype Restrictions](../third_party/testing/owl/all.rdf#L759) | Inconsistent | Inconsistent |
| [Contradicting-dateTime-restrictions](../third_party/testing/owl/all.rdf#L808) | Inconsistent | Inconsistent |
| [datatype-restriction-min-max-inconsistency](../third_party/testing/owl/all.rdf#L1009) | Inconsistent | Inconsistent |
| [Inconsistent Disjoint Dataproperties](../third_party/testing/owl/all.rdf#L2981) | Inconsistent | Inconsistent |
| [Inconsistent String Pattern with Disjoint Dataproperties](../third_party/testing/owl/all.rdf#L3029) | Inconsistent | Inconsistent |

The last test is Proposed. The other six are Approved. The Direct
universal policy leaves the pattern case unknown. The
[structural membership review](test-results/owl-direct-membership.tsv)
certifies all seven recovered premises as DL and excludes them from
EL, QL and RL. No corresponding RL-labelled task gains coverage.

### Combined RDF-Based evidence

All rows include the same graph, exact RDF/XML and selected import
evidence. The option to withhold facet results affects only this
additional Functional Syntax comparison. It does not alter Table 5.7
or recompute the separate RDF/XML results.

| Prefix policy and forward evidence | Matches | Disagreements | Unknown | Approved matches |
| --- | ---: | ---: | ---: | ---: |
| Strict | 521/699 | 34 | 144 | 386/500 |
| Tolerant, [first nine proofs](20261223-owl-forward-enumerations.md) | 530/699 | 34 | 135 | 395/500 |
| Tolerant, including the printed guard | 535/699 | 36 | 128 | 399/500 |

In the final row the 26 Functional Syntax tasks contribute 14 matches,
two disagreements and ten unknowns. All 14 inconsistency expectations
match. None of these refutations supplies a consistency or an entailment
witness. The named ontology in `Qualified-cardinality-restricted-int`
and its exact cardinality are outside the mapping fragment.

### Reproduction

Run the following from `formal/lean4/` with Lean 4.33.1.

```sh
lake build L4Factoidal.OWL.RdfBased.ForwardFacetTests L4Factoidal.SemanticsImports Harness.OwlRdfForwardReview
lake env lean Harness/OwlRdfForwardReview.lean
```

From the repository root compare the recorded evidence.

```sh
python3 -I tools/owl-forward-audit.py
python3 -I tools/owl-forward-audit.py --prefix-mode tolerant --omit-forward-facets
python3 -I tools/owl-forward-audit.py --prefix-mode tolerant
python3 -I tools/test-owl-forward-audit.py
python3 -I tools/test-owl-rl-evidence-audit.py
```

The separate `--strict` completion check still fails under both prefix policies.

## Verification at this step

The targeted build passed 416 Lean targets in 1,591 jobs. It included
the RDF, RDFS and OWL checks, selected SPARQL checks, the import check
and the DL WebAssembly operation. The whole repository was not rebuilt.
The hygiene audit passed with 5,849 axiom reports. All 249 Python OWL
audit tests and 17 foundation tests passed. The import check now tracks
404 independent modules. The 59 existing exceptions are unchanged.
The repository recursion gate still flags the same 102 declarations.
