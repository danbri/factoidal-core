# OWL 2 RDF-Based Semantics, 22 December 2026

This is a reading of the [11 December 2012 Recommendation](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/).
The independent [OWL specification](../formal/lean4/L4Factoidal/OWL/Spec.lean)
now includes Definitions 4.1–4.5 and all fifteen table groups in §5.
The [RDF 2004 model and errata review](20261222-rdf-2004-owl-models.md)
now supplies the RDF, RDFS and datatype interpretation conditions for
these tables. Full conformance remains open.

The [first three informative comprehension tables](20261222-owl-rdf-name-models.md)
state additional hypotheses. Their consequences are tested separately.
They do not enter Definition 4.2 or the normative semantic tables.

The distinction matters for the [previous compatibility results](20261222-owl-compatibility.md).
The older [RDF-Based rule assumptions](../formal/lean4/L4Factoidal/OWL/RdfBased/Spec.lean)
are a separate set of hypotheses used by executable procedures.
They omit many rows and include additional assumptions. See the
[transfer proofs and counterexamples](20261222-owl-rdf-rule-transfer.md).
The specification is independent of those procedures. The only sharing
with Direct Semantics for cardinalities is the mathematical predicate
that a set admits an injection from a finite initial segment.

## Definitions and dependencies

| Source | Lean module | What it contributes |
|---|---|---|
| §§3.3–3.4, 4.4, 5.1–5.3 | [VocabularyTables](../formal/lean4/L4Factoidal/OWL/RdfBased/VocabularyTables.lean) | Parts of the universe, classes, properties, 33 datatype names and nine facet names |
| §4.1 | [DatatypeMaps](../formal/lean4/L4Factoidal/OWL/RdfBased/DatatypeMaps.lean) | Agreement with a reference on lexical and value spaces, lexical mapping, facet space and facet mapping |
| §§4.2–4.5 | [Interpretations](../formal/lean4/L4Factoidal/OWL/RdfBased/Interpretations.lean) | Satisfaction, consistency and entailment over sets of graphs for one datatype map |
| §§5.4–5.5 | [BooleanTables](../formal/lean4/L4Factoidal/OWL/RdfBased/BooleanTables.lean) | Boolean operations, enumerations and the nonempty guards for datatype promotion |
| §5.6 | [RestrictionTables](../formal/lean4/L4Factoidal/OWL/RdfBased/RestrictionTables.lean) | Property restrictions, qualified counts and optional tuples |
| §5.7 | [FacetTable](../formal/lean4/L4Factoidal/OWL/RdfBased/FacetTable.lean) | Datatype restrictions over all readings and all choices of facet edges |
| §§5.8–5.10 | [RelationTables](../formal/lean4/L4Factoidal/OWL/RdfBased/RelationTables.lean) | RDFS relations, equality and disjointness, including the existential converses |
| §§5.11–5.15 | [PropertyTables](../formal/lean4/L4Factoidal/OWL/RdfBased/PropertyTables.lean) | Chains, inverses, characteristics, keys and negative assertions |
| §5 together | [SemanticTables](../formal/lean4/L4Factoidal/OWL/RdfBased/SemanticTables.lean) | Combined conditions, their relation to the original pilot and the optional extension |

Each graph is a set of triples. All triples of a graph share one
blank-node assignment. Satisfaction of two separate graphs can use
different assignments. A list in the table predicates describes an
ordered semantic sequence, with one position per link and potentially
many readings of the same head. Two occurrences of a class in an
all-disjoint sequence force its extension to be empty. Repeated
occurrences of an individual in an all-different sequence contradict
the condition. A set of sequence members would lose these distinctions.

The optional `owl:onProperties` extension selects both the typing
obligation in §5.3 and the two tuple conditions in §5.6. A theorem
characterises the additional obligations and proves that forgetting
the option preserves the mandatory conditions. For unary tuples the
extension must agree with ordinary membership. The §5.6 self row
applies to any object of `owl:hasSelf`, including values that a
structural reader might reject.

## Review finding on Table 5.7

The [interaction proof](../formal/lean4/L4Factoidal/OWL/RdfBased/FacetConsequences.lean)
uses the printed guard that each selected property belongs to IP.
Consider a resource with `owl:onDatatype` and `owl:withRestrictions`
and a nonempty sequence reading. Choose `owl:topObjectProperty` at
every position and the same arbitrary resource as the target of each
edge. Table 5.3 gives all those edges. Table 5.7 then entails that the
target belongs to LV, that the property is a data property, and that
the pair belongs to the datatype's interpreted facet space.

Consequently any one nonliteral resource, or any value excluded from
all facets of that datatype, is enough to contradict those premises.
The proof does not assume every graph has such a value. An empty
sequence instead leaves the original datatype extension unchanged.
The linked [W3C errata](https://www.w3.org/2007/OWL/errata) showed no
correction to that guard in this review. Restricting it to recognised
facet names would change the formal statement. This finding merits
independent standards review.

[Further proofs](20261222-owl-rdf-datatype-models.md#consequences-that-distinguish-the-semantics)
rule out nonempty restriction sequences for any of 16 standard real-family
bases under numeric agreement and for each floating format under float
and real agreement. The particular joint map reserves datatype entities
outside all value spaces. Under that stronger assumption the result
extends to all 33 names. The approved float example is inconsistent
even after the two facet assertions are deleted.

## Proof boundary and example

The generic background interface retains explicit vocabulary and
coverage obligations. The [RDF 2004 specialisation](../formal/lean4/L4Factoidal/OWL/RdfBased/Rdf2004.lean)
discharges them for the shared restriction example through a separate
[transfer proof](../formal/lean4/L4Factoidal/OWL/RdfBased/SharedRestrictionTransfer.lean).
The reference parameter does not construct all 33 standard datatype
interpretations. Additional datatypes can be present. Their facet
values must belong to some value space in the map, which can differ
from the restricted datatype. A subsequent [joint witness](20261222-owl-rdf-infinite-model.md)
satisfies all §5 conditions on one infinite universe. It also satisfies
the RDF 2004 and RDFS requirements with substitute datatype meanings.
The [shared map](20261222-owl-rdf-datatype-models.md) supplies all 33
names relative to explicit external standards. The [expanded
interpretation](20261222-owl-rdf-expanded-model.md) verifies the
same obligations with these meanings at the specified parameters.

[SharedRestriction](../formal/lean4/L4Factoidal/OWL/RdfBased/SharedRestriction.lean)
proves the consequence used by `WebOnt-equivalentProperty-005`. If
two functional properties have as domain the same restriction which
requires both to have the same fixed value, each extension is exactly
the pairs from that domain to the value. Table 5.9 recognises their
equivalence. No uniqueness of `owl:onProperty` is needed.

The [client](../formal/lean4/L4Factoidal/OWL/RdfBased/SharedRestrictionCheck.lean)
is proved sound and insensitive to repetition and reordering. The
[review](../formal/lean4/Harness/OwlRdfRestrictionReview.lean) passed
on the catalogue RDF/XML, reversal and duplication. This exercises
the actual reader without proving the byte-to-graph conversion.
It is one RDF-Based example. It has no effect on the
[Direct DL results](20261222-owl-interpretations.md) or the earlier
native suite scores.

## Reproduction

Run from `formal/lean4`.

```sh
lake build L4Factoidal.SemanticsImports Harness.OwlCatalogue \
  L4Factoidal.OWL.RdfBased.VocabularyTablesTests \
  L4Factoidal.OWL.RdfBased.DatatypeMapsTests \
  L4Factoidal.OWL.RdfBased.BooleanTablesTests \
  L4Factoidal.OWL.RdfBased.RelationTablesTests \
  L4Factoidal.OWL.RdfBased.PropertyTablesTests \
  L4Factoidal.OWL.RdfBased.SemanticTablesTests \
  L4Factoidal.OWL.RdfBased.SharedRestrictionCheckTests
lake env lean Harness/OwlRdfRestrictionReview.lean
```

The combined scoped build passed 416 jobs including the Direct DL and
SPARQL MINUS controls. The foundation gate passed with 173 independent
modules and no new exceptions. All 17 foundation tests passed. The
reachability gate still reports the same 30 unrelated modules as before.
The full repository suite remains unverified here.
