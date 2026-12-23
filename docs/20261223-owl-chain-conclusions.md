# OWL 2 property chains and undeclared conclusion predicates

23 December 2026

Two Approved tests ask for an edge at the end of a two-step path.
**Both original RDF/XML goals follow under RDF-Based Semantics. Neither
has a standalone Direct DL reading under the modelled 2012 mapping.**
The difference arises before Direct reasoning begins. The conclusion
cannot acquire the premise's declarations merely by being paired with it
in a test.

| Catalogue case | Chain in the premise | Edge in the conclusion |
| --- | --- | --- |
| [New-Feature-ObjectPropertyChain-001](../third_party/testing/owl/all.rdf#L4752) | `hasMother` then `hasSister` implies `hasAunt` | `Stewie hasAunt Carol` |
| [New-Feature-ObjectPropertyChain-BJP-003](../third_party/testing/owl/all.rdf#L4875) | `p` then `q` implies `p` | `a p c` |

The names use the `http://example.org/` base. Each target also has a
single anonymous `owl:Ontology` header. Neither target declares a
property or imports another document. Only the first test supplies
normative Functional Syntax too. Its Functional Syntax target **does**
declare `hasAunt`.

## The specification

### Structural reading

[Structural Specification §3.6, CP 3.1 and 3.3](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Canonical_Parsing_of_OWL_2_Ontologies)
use declarations from the document, its imports closure and the
implicit declarations in Table 5 of that specification. The two
predicates here are ordinary IRIs. The headers do not supply the
missing property declarations. [Mapping §§3.1–3.2](https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/)
cannot populate a structural ontology from these triples alone.

[MappingBareAssertion](../formal/lean4/L4Factoidal/OWL/MappingBareAssertion.lean)
proves this for any graph of this shape with an ordinary predicate.
It excludes **all** populations on either interpretation of Mapping
Table 5, even if the retrieval contains unrelated documents. The mapping
table about list types is distinct from Structural Specification
Table 5 about built-ins. Neither of the two goals contains a list.

There is a further independent test at CP 6.
[DirectChainConclusion](../formal/lean4/L4Factoidal/OWL/DirectChainConclusion.lean)
proves that if one supplied the missing declaration just to read
the assertion, a closure containing only that assertion would fail
[mandatory typing under §5.8.1](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Typing_Constraints_of_OWL_2_DL).
For these ordinary predicates, adding an object property declaration to
the closure satisfies mandatory typing. The optional §5.8.2 check still
fails because the named subject has no declaration.

In a fixed [Direct Semantics](https://www.w3.org/TR/2012/REC-owl2-direct-semantics-20121211/)
vocabulary, the two proposed axiom sets have identical logical projections.
The chain and an asserted path entail both. That implication uses the
ordered sequence of properties even though the axioms form a set.
It takes an additional premise model to establish positive test validity.

### RDF-Based reading

In [RDF-Based Semantics Table 5.2](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
the extension of `owl:ObjectProperty` is IP, the set of properties.
In any model of an RDF statement its predicate denotes a property.
Consequently adjoining an explicit object property declaration for
an already used predicate preserves RDF-Based satisfaction.
[ChainConclusion.predicate_iff](../formal/lean4/L4Factoidal/OWL/RdfBased/ChainConclusion.lean)
establishes this for any such graph. It does not identify the two sets
of statements.

Table 5.11 gives the edge for any matching nonempty path through
the property's RDF list. The anonymous header still requires a member
of the ontology extension IX. The premise header supplies that witness.
Its blank label is local to the premise. The target may choose a
different label, including when a list cell in the premise uses that
spelling.

[ChainComparison.same_graph and separation](../formal/lean4/L4Factoidal/OWL/ChainComparison.lean)
link the two proofs through the projection of the **entire** 2004
graph. For a consistent premise with the chain, path and header, the
RDF-Based positive test is valid and the identical original target is
blocked for Direct DL. The argument leaves the RDF datatype map and
tuple option explicit.

## Proofs, controls and measured results

The [example proofs](../formal/lean4/L4Factoidal/OWL/ChainComparisonTests.lean)
instantiate the obstruction and the positive RDF-Based result together.
They construct the premise models using the joint map with the admitted
IRI policy and the `XmlPair` assumption. The tag predicate, 2004
reading and multiple-property setting remain parameters. The proofs
start at transcribed triple sets. Separate executable controls check
that a changed target with an added declaration obtains a positive
Direct answer and a premise model. It stays outside the score.

[OwlScopedReview](../formal/lean4/Harness/OwlScopedReview.lean) compares
the actual XML reader results to those sets in both directions. It
repeats the comparison after reversal and duplication. In BJP-003 the
superproperty is also the first operand, so listing its declaration twice
makes no difference. The original XML extraction and resolution of
relative IRIs still depend on the reader.

[ChainCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/ChainCheck.lean)
first tests the original assignment. A conclusion with blank nodes
can also use one verified substitution for all its triples. The
[controls](../formal/lean4/L4Factoidal/OWL/RdfBased/ChainCheckTests.lean)
include fresh labels and a shared node whose two obligations cannot be
proved by choosing different witnesses. The search is sufficient and
can miss other successful assignments.

Both cases already had [RDF-Based rule evidence](test-results/owl-rdf-rule-transfer.tsv)
and [premise model evidence](test-results/owl-rdf-joint-models.tsv).
The 699 rule results and eight conflict pairs reproduced byte for byte.
The two [Direct DL errors](20261223-owl-checked-mapping.md) remain in
every policy combination. No catalogue documents or labels changed.

## Reproduction

From `formal/lean4` with the pinned catalogue, use Bash.

```bash
set -eo pipefail
lake build L4Factoidal.SemanticsImports L4Factoidal.OWL.ChainComparisonTests \
  L4Factoidal.OWL.RdfBased.ChainCheckTests Harness.OwlScopedReview \
  Harness.OwlFamilyInputs Harness.OwlRdfReplay
lake env lean Harness/OwlHeaderReview.lean
lake env lean Harness/OwlRdfRulesReview.lean | grep $'^ROW\t' | cut -f2- |
  diff -u ../../docs/test-results/owl-rdf-rule-transfer.tsv -
python3 -I ../../tools/owl-checked-mapping-audit.py
```
