# Property chains and disjoint properties in OWL 2, 23 December 2026

The Approved negative test `New-Feature-ObjectPropertyChain-BJP-004`
asks whether a property chain makes its first property transitive.
The answer is **no**. The Approved positive test
`New-Feature-DisjointObjectProperties-002` asks for an
`owl:AllDifferent` group. The individuals must be different. Whether
the graph describing that group follows depends on the semantics.

## What the chain implies

Read `[p,q] ⊑ p` from left to right. If `p(x,y)` and `q(y,z)`, then
`p(x,z)`. The second edge in a transitivity test is `p(y,z)`.
[ChainTransitivity](../formal/lean4/L4Factoidal/OWL/ChainTransitivity.lean)
proves the exact remaining obligation in both semantics. It suffices
and is necessary to check the triples with `p(x,y)`, `p(y,z)` and
**no** `q(y,z)`. If `p ⊑ q` also holds, there are no such triples.
Under RDF-Based Semantics the original chain also licenses any finite
number of further q steps, even without a resource denoting the longer
list.

[DirectChainLaw](../formal/lean4/L4Factoidal/OWL/DirectChainLaw.lean)
proves an entailment criterion for the
[2009](https://www.w3.org/TR/2009/REC-owl2-direct-semantics-20091027/)
and [2012](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
Direct Semantics, Tables 6 and 10. Take ordinary object property names
other than the built-in top and bottom properties. Allow the chain,
declarations and any set of positive assertions using q. The conclusion
contains transitivity of p and may include declarations. Entailment
holds exactly when the two property names coincide.

For distinct property names take two objects, interpret p by
inequality and q by identity, and let all individuals denote the
first object. Any q assertion holds. The composite equals p. Going
to the second object and back witnesses the failure of transitivity.
This argument works for arbitrary datatype maps and requires no
finite-model search or unique-name assumption.

## DL and profile restrictions

[GlobalChainTarget](../formal/lean4/L4Factoidal/OWL/GlobalChainTarget.lean)
concerns the [Structural Specification §§11.1–11.2](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure).
For `[p,q] ⊑ p`, with p distinct from q and from the top property,
regularity forbids a path in the property hierarchy from p to either
q or its inverse. In particular, adding the explicit inclusion
`p ⊑ q` above violates regularity. If this is the only chain form,
absence of both paths suffices for regularity. A self-chain or a
top target needs neither comparison. The proof also shows that p,
its superproperties and their inverses are non-simple.

[ProfileChains](../formal/lean4/L4Factoidal/OWL/ProfileChains.lean)
uses the [2012 Profiles §§2–4](https://www.w3.org/TR/2012/REC-owl2-profiles-20121211/).

| Local production | EL | QL | RL |
|---|---|---|---|
| Chain inclusion | At least two named properties, named target | Excluded | At least two permitted expressions, permitted target |
| Transitivity | Named property | Excluded | Permitted expression |

In each grammar a self-chain and the corresponding transitivity axiom
have the same local status. EL §2.2.6 also requires every range
imposed on p to be imposed on the last property q, including ranges
inherited via single-property inclusions. Adding the chain leaves the
inherited ranges unchanged and adds this obligation. Other axioms,
imports and the remaining DL restrictions still require their own
checks.

## Which resources must exist

[GroupEntailment](../formal/lean4/L4Factoidal/OWL/RdfBased/GroupEntailment.lean)
lifts the [group witness laws](20261223-owl-group-witnesses.md) to
entailment of the complete RDF 2004 graphs, with separately scoped
blank nodes and vocabulary coverage. The following equivalences
quantify over **every** model of the premise under the
[2012 RDF-Based Semantics](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/).

| Case | Necessary and sufficient condition in each premise model | Additional sufficient assumption |
|---|---|---|
| `New-Feature-DisjointObjectProperties-002` | A sequence reading for the three target values in conclusion order | Informative Table 8.1 |
| `DisjointClasses-003` | A resource for each required class complement | Boolean comprehension in informative Table 8.2 |

For the property group, pairwise disjoint extensions and the same
source force pairwise unequal targets. Given their sequence, Table 5.10
supplies the group witness. Existence of a sequence listing the
**properties** does not ensure a sequence listing their **targets**.
The two extra comprehension assumptions remain explicit parameters of
`EntailsWith`. Neither is used for the normative catalogue scores.

## Interpretation and implementation

[RoleListModel](../formal/lean4/L4Factoidal/OWL/RdfBased/RoleListModel.lean)
uses the [parameterised joint map](20261222-owl-rdf-expanded-model.md)
with 33 datatype names, the supplied XML witnesses, either RDF 2004
reading and either tuple option. The finite matrix describes part of
one interpretation. The expanded model also has the resources needed
for datatype values. The specification places no such matrix bound
on interpretations.

Three new cells in the model, numbered 55–57, have the following
ordered entries. Their extensions are pairwise disjoint.

| Property | Extension | Target of the asserted edge from `rdf:nil` |
|---|---|---|
| Data property | From `rdf:nil` to every literal value | A fixed literal value |
| `rdf:type` | Class membership | `owl:Thing` |
| Singleton property | Only the loop at `rdf:nil` | `rdf:nil` |

No resource has an `rdf:first` edge to the chosen literal value.
Consequently no assignment to the blank nodes of the target graph
can satisfy its list. This is a model of the 15-triple premise
refuting the 9-triple positive conclusion.

For the chain use the two-entry suffix. Let p denote `rdf:type`,
q the singleton property, and a, b and c all denote `rdf:nil`.
Both q assertions hold. Nothing has type `rdf:nil`, so the chain
has an empty composite. The type relation fails transitivity.
A separate model satisfies the 3-triple non-conclusion, as required
for the negative test.

[RoleListCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/RoleListCheck.lean)
proposes an assignment from graph structure and checks all the triples
under that assignment. It receives no catalogue identifiers or expected
answers. A failed proposal leaves the question open. The
[controls](../formal/lean4/L4Factoidal/OWL/RdfBased/RoleListCheckTests.lean)
include shared targets, malformed lists and fresh blank nodes. Input
order and duplicate triples are immaterial to these proofs. The order
of properties inside a chain is significant. Parsing RDF/XML and
running the catalogue remain implementation steps.

[GroupGraphTransfer](../formal/lean4/L4Factoidal/OWL/RdfBased/GroupGraphTransfer.lean)
identifies the RDF 2004 graph of a checked presentation with the
independent graph whenever they present the same set of triples.
The tests `sequence_assumption` and `boolean_assumption` each prove
failure of normative entailment and entailment under the indicated
extra assumption for the same graph pair. They make no claim about
consistency under the extra assumptions.

## Results

These counts record the property chain checkpoint. The
[cardinality review](20261223-owl-cardinality-refutations.md#results)
continues from this table.

| Scope | Matches with required evidence | Disagreements | Unresolved |
|---|---:|---:|---:|
| OWL 2 RDF-Based | 437 / 699 | 26 | 236 |
| Approved RDF-Based | 320 / 500 | 16 | 164 |
| Direct DL, default RDF/XML mapping | 364 / 411 | 1 | 46 |
| Approved Direct DL | 317 / 350 | 0 | 33 |

The [joint model table](test-results/owl-rdf-joint-models.tsv)
changes in three Approved rows. The property group has a consistency
match and a positive disagreement. The chain has a negative match.
The existing property-list model still supplies its consistency match.

The [rule table](test-results/owl-rdf-rule-transfer.tsv) contributes
170 matches, the joint map contributes 267 and there is no overlap.
All 130 positive matches have a premise model. All ten negative
matches have a model of the non-conclusion. The remaining 236
unresolved rows comprise 157 with non-resource terms, 40 parsed
resource tasks without evidence, 26 without normative RDF/XML,
12 involving imports and one premise parse failure.
The [compatibility review](20261222-owl-compatibility.md) describes
the separate Direct mapping options. A test can be in both scopes.

## Verification

Use the pinned Lean toolchain from `formal/lean4`.

```sh
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.ChainTransitivityTests \
  L4Factoidal.OWL.RdfBased.RoleListCheckTests L4Factoidal.OWL.RdfBased.TernaryListCheckTests \
  L4Factoidal.OWL.RdfBased.ValidityTransferTests Harness.OwlRdfReplay \
  $(awk '/^import / {print $2}' Harness/OwlRdf{Rules,Model,Joint}Review.lean | sort -u)
lake env lean Harness/OwlRdfRulesReview.lean
lake env lean Harness/OwlRdfModelReview.lean
lake env lean Harness/OwlRdfJointReview.lean
```

From the repository root, the last command below deliberately
fails until every RDF-Based obligation is covered.

```sh
python3 -I tools/foundation-gate.py
python3 -I tools/test-owl-catalogue-audit.py
python3 -I tools/owl-catalogue-audit.py \
  --rdf-rule-table docs/test-results/owl-rdf-rule-transfer.tsv \
  --rdf-joint-table docs/test-results/owl-rdf-joint-models.tsv --strict-rdf
```

The strict RDF-Based audit reports 262 outstanding tasks, including
180 Approved. It includes disagreements among the outstanding tasks.
The Direct DL strict audit also fails. The new results establish
specific semantic consequences and countermodels. Full compatibility
remains open.
