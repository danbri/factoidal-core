# When does an OWL 2 RDF-Based interpretation contain a list?

**Eight catalogue cases have incompatible paired expectations under
the formalised normative conditions.** Three are Approved. For each case
the same premise is expected to be consistent and to entail a graph
that requires a nonempty RDF list. The premise never mentions
`rdf:first`. Given any model of that premise we can construct another
one with no such lists.

This result applies to the original graphs at a fixed datatype map
using just the standard names, either tuple choice and either RDF 2004
reading. It also applies to extensions that keep `rdf:first` out of
the datatype and active facet names. It gives no verdict on the two
tasks individually without further information about model existence.
The [joint model replay](20261222-owl-rdf-expanded-model.md#what-the-disagreements-mean)
now supplies this information for all eight cases at its specified
parameters. Every premise has a model. Each positive entailment
expectation has a countermodel. These results are specific to OWL 2
RDF-Based Semantics.

| Case in [all.rdf](../third_party/testing/owl/all.rdf) | Status | Conclusion needs |
|---|---|---|
| WebOnt-I5.5-005 | Approved | A singleton union |
| WebOnt-equivalentClass-006 | Approved | Two lists for De Morgan's law with explicit class declarations |
| WebOnt-description-logic-901 | Approved | An intersection of two minimum cardinality restrictions |
| WebOnt-Restriction-006 | Proposed | A union of two restrictions |
| WebOnt-description-logic-903 | Extracredit | A larger cardinality example with the same two list cells |
| WebOnt-Class-006 | Proposed | A union with a complement |
| WebOnt-I5.24-002 | Proposed | An intersection in the range of a property |
| WebOnt-equivalentClass-007 | Proposed | Two lists for De Morgan's law |

All eight entries list RDF/XML as normative, with both RDF-Based and
Direct semantics labels. All list Full. I5.5-005, equivalentClass-006
and both description-logic cases also list DL. I5.5-005 explicitly
lists EL, QL and RL. The labels on the same entry describe different
questions. For example, a structural class expression has a class
extension in Direct Semantics without needing RDF resources for the
cells of a list. We have kept the Direct results independent.

## Why the two expected answers conflict

[FirstOmission.incompatible](../formal/lean4/L4Factoidal/OWL/RdfBased/FirstOmission.lean)
is a theorem about arbitrary **sets** of RDF 2004 statements. Let G be
a graph omitting `rdf:first` as a subject, predicate and object, whose
typed literals all use mapped datatype names. Let H require at least
one triple with predicate `rdf:first`. The proof covers plain literals,
arbitrary blank nodes and infinite sets. It requires no particular
lexical forms, value spaces or facet meanings.

1. Assume that G has a model. Reassign the IRI `rdf:first` to the
   denotation of `owl:bottomObjectProperty`. Keep the resource domain,
   the extensions of all properties and all other IRI denotations.
2. The RDF and RDFS axioms about `rdf:first` require a property with
   domain `rdf:List` and range `rdfs:Resource`. Table 5.3 supplies
   propertyhood. Table 5.8 gives the required domain and range because
   the extension is empty. [RDF Semantics §3.3.3](https://www.w3.org/TR/2004/REC-rdf-mt-20040210/#collections)
   does not require the existence of nonempty collections.
3. The OWL tables apply to every reading of each sequence. The change
   introduces no new reading. The empty reading still ends at
   `rdf:nil`. In particular the empty-list row of Table 5.7 must
   still hold. All mapped datatype meanings and their active facets
   are preserved. The proof checks the full table predicates, including
   the optional tuple extension.
4. G retains its witnesses. H has none, whatever resources are
   assigned to its blank nodes. So if the consistency task has the
   expected answer, the positive entailment task cannot have it.

[FirstOmissionCheck](../formal/lean4/L4Factoidal/OWL/RdfBased/FirstOmissionCheck.lean)
uses a resource-only premise. The conclusion may include literals.
Its predicate survives every projection from an RDF 2004 graph,
including projections that identify two different string terms.
Reordering or duplicating either input leaves the check unchanged.
The [eight rows](test-results/owl-rdf-first-omission.tsv) were found
by checking parsed graphs, with no case names supplied to the checker.
An independent XML scan checks the explicit `rdf:first` and nonempty
`rdf:parseType="Collection"` spellings in the pinned documents. The
kernel proofs on [resource graphs](../formal/lean4/L4Factoidal/OWL/RdfBased/FirstOmissionTests.lean)
and [graphs with cardinality literals](../formal/lean4/L4Factoidal/OWL/RdfBased/FirstOmissionLiteralTests.lean)
use hand transcriptions. Neither the scan nor these proofs certify the
RDF/XML parser.

## Which assumptions would supply the lists?

The [informative appendix](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/#Appendix:_Comprehension_Conditions_.28Informative.29)
explains the change from OWL 1. The Recommendation warns of formal
inconsistency if all the comprehension conditions are added to §5.
The catalogue description of WebOnt-I5.5-005 specifically invokes
comprehension. We keep Tables 8.1, 8.2 and 8.3 as independent
[additional predicates](../formal/lean4/L4Factoidal/OWL/RdfBased/Comprehension.lean).
No interpretation is required to satisfy any of them.

For [WebOnt-I5.5-005](../formal/lean4/L4Factoidal/OWL/RdfBased/ComprehensionTests.lean)
the premise declares a class A. If §8.1 supplies a singleton sequence
containing A, Table 5.4 makes A itself a witness for the anonymous
union. The proof assigns both blank nodes and checks all six conclusion
triples. This needs neither Boolean nor enumeration comprehension.

For [Class-006 and I5.24-002](../formal/lean4/L4Factoidal/OWL/RdfBased/ComprehensionPairTests.lean)
we also assume §8.2. The first uses a complement and the existing
universal class for the union. The second uses the intersection class
and both directions of the range condition. For
[equivalentClass-006 and 007](../formal/lean4/L4Factoidal/OWL/RdfBased/ComprehensionDeMorganTests.lean)
De Morgan's law gives the equivalence of two class extensions when
the expressions are present. The witnesses for the RDF encoding use
§§8.1–8.2. The two proofs handle the distinct type assertions in 006
and 007. In 006 the premise's ontology witness can also witness the
anonymous ontology in the conclusion.

These are sufficient assumptions for the five graph implications
without literals. The other three cases would also require an account
of property restrictions and the meanings of the numeric literals.
The proofs do not establish that the additional assumptions have a
model, or that adding them is a conforming implementation choice.

## Extending a model to fresh names

The [OWL 2 RDF-Based Semantics](https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/)
allows different names to denote the same resource. This gives a way
to construct an interpretation for a graph. Start with an actual model
of the selected datatype specification. Assign names in the graph to
resources in that model and check that the resulting interpretation
meets all the semantic conditions.

### What the model construction proves

[Rename.interpretation](../formal/lean4/L4Factoidal/OWL/RdfBased/RenameModel.lean)
takes any interpretation at Definition 4.2 and a map from names to
names. It preserves the universe, the extensions of the properties,
the embedding of datatype values, the mapped facet meanings and the
chosen tuple option. The new interpretation of an IRI is the old
denotation of its target. The map need be neither injective nor
surjective. The result is independent of any catalogue.

* In the ordinary mode [Rename](../formal/lean4/L4Factoidal/OWL/RdfBased/Rename.lean) keeps
  the RDF, RDFS, OWL and XSD namespace prefixes fixed. Names elsewhere
  on the same host can change. A supplied map must also fix every
  datatype entry and every active facet name, including extensions.
  Keeping whole namespaces is a sufficient condition of this procedure.
* [RenameRdf](../formal/lean4/L4Factoidal/OWL/RdfBased/RenameRdf.lean)
  handles the RDF and RDFS conditions, including every positive
  `rdf:_n`. The new vocabulary admits all valid IRI references.
  It retains the plain literals and the typed literals whose datatype
  names are mapped. An unrecognised datatype name inside a literal
  could otherwise start denoting a mapped datatype when the vocabulary
  expands. All required literals in the corrected 2004 reading remain
  covered. This construction targets graphs with resource objects.
* The optional reassignment of `rdf:first` is used for the list
  argument. It preserves all active facets of mapped datatypes but
  can discard auxiliary facet entries for unmapped resources.
* [RenameTables](../formal/lean4/L4Factoidal/OWL/RdfBased/RenameTables.lean)
  preserves the vocabulary, expression, relation and property tables,
  including every sequence and path reading. [RenameFacets](../formal/lean4/L4Factoidal/OWL/RdfBased/RenameFacets.lean)
  establishes the two directions of the facet interpretation equations
  and preserves the agreement with the externally supplied meanings.

### From a graph to an assignment

[AliasFacts](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasFacts.lean)
proves 40 ground triples about the universal class, the identity relation
and the empty data property. For instance, an assertion that a property
is symmetric, together with a single edge, can be realised by assigning
the property to the identity relation and both endpoints to the same
resource. Treating different names as necessarily different would lose
this possibility.

The [joint model review](20261222-owl-rdf-expanded-model.md) uses
five additional ground facts for the empty class and admits
`owl:Nothing` as a fourth alias. Its treatment of ontology headers
and named individuals depends on a separate model construction.
Those declarations are checked on the original graph after search.

[AliasSearch](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasSearch.lean)
matches a canonical presentation of the input set against these facts.
The same name must keep its assignment in all three triple positions.
A blank label cannot be confused with an IRI with the same spelling.
The search retains at most 32 partial assignments after each triple.
It can miss an assignment. Lean proves that the answer is invariant
under reordering and repetition of input triples.

[AliasModel](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasModel.lean)
proves satisfaction of the **whole original graph** given the base
interpretation, name and facet conditions, valid syntax and a checked
assignment. A separate countermodel theorem excludes every assignment
of the conclusion's blank nodes if any required predicate has empty
extension in this model.

The independent specifications import none of these clients. In
particular, the candidate resources and the search limit belong to the
model finder. They impose no conditions on a W3C interpretation.

## From checked assignments to standard datatype meanings

[AliasReduction](../formal/lean4/L4Factoidal/OWL/RdfBased/AliasReduction.lean)
gives a way to reuse a checked assignment without committing to
particular meanings for the standard names. Suppose the premise is
a valid resource graph for the selected syntax, it omits `rdf:first`,
the search finds a checked assignment, and D has just the standard
datatype names. At fixed D and tuple setting the following statements
are equivalent.

1. There is a model of the empty collection of graphs.
2. There is a model of the premise.
3. For a fixed goal requiring an `rdf:first` edge, the premise fails
   to entail that goal.

The [basis reduction](20261222-owl-rdf-datatype-models.md#from-a-map-to-a-model)
constructs the literal assignment and the number, tuple and facet
parameters. The [expanded interpretation](20261222-owl-rdf-expanded-model.md)
now supplies the resource interpretation, embedding and table laws
for the shared datatype map. Its graph checks retain the syntax
obligations.

## Earlier rule and substitute-map replays

The normative [rule table](test-results/owl-rdf-rule-transfer.tsv)
retains 89 proved positive entailments and 30 proved inconsistencies
out of 699 tasks. All sixteen tasks in the eight pairs remain unknown
individually. No pair changes the denominator or earns credit.

The [example table](test-results/owl-rdf-example-models.tsv)
uses the [infinite model](20261222-owl-rdf-infinite-model.md)
with **substitute datatype meanings** and the project's absolute
IRI recogniser. The two tables were replayed independently.

| Example observation | Approved | Proposed | Total |
|---|---:|---:|---:|
| Models of consistency premises | 47 | 27 | 74 |
| Countermodels matching negative entailment labels | 0 | 2 | 2 |
| Countermodels disagreeing with positive entailment labels | 1 | 3 | 4 |

The negative entailment cases are WebOnt-I5.5-006 and 007.
The four disagreements are WebOnt-Class-006, WebOnt-I5.24-002,
WebOnt-I5.5-005 and WebOnt-equivalentClass-007. The example search
skips goals containing literals. For WebOnt-equivalentClass-006 it
does not have an ontology witness for the declaration. The paired theorem can start with an
arbitrary model of the premise. It finds a conflict even when the
search produces no example.

Of the 619 remaining diagnostic tasks, 362 had no evidence from the
search, 218 used non-resource terms, 26 lacked normative RDF/XML,
12 involved imports and one premise failed to parse. All 80 examples
come from tasks unresolved by the rule review. Results for reordered
and repeated triples are checked on every successful input. Neither
a missed assignment nor a missing input supplies a negative answer.

## Reproduction

Run these commands in `formal/lean4` with the repository toolchain.
The reviews use the pinned RDF/XML documents and skip import contexts.

```sh
lake build L4Factoidal.SemanticsImports Harness.OwlRdfReplay \
  L4Factoidal.OWL.RdfBased.AliasExampleTests \
  L4Factoidal.OWL.RdfBased.FirstOmissionTests \
  L4Factoidal.OWL.RdfBased.FirstOmissionLiteralTests
lake env lean Harness/OwlRdfRulesReview.lean > /tmp/owl-rdf-rules.log
lake env lean Harness/OwlRdfModelReview.lean > /tmp/owl-rdf-example.log
grep $'^ROW\t' /tmp/owl-rdf-rules.log | cut -f2- | \
  diff -u ../../docs/test-results/owl-rdf-rule-transfer.tsv -
{ printf 'id\tstatus\tiri\n'; grep $'^PAIR\t' /tmp/owl-rdf-rules.log | cut -f2-; } | \
  diff -u ../../docs/test-results/owl-rdf-first-omission.tsv -
grep $'^ROW\t' /tmp/owl-rdf-example.log | cut -f2- | \
  diff -u ../../docs/test-results/owl-rdf-example-models.tsv -
python3 ../../tools/owl-catalogue-audit.py \
  --rdf-rule-table ../../docs/test-results/owl-rdf-rule-transfer.tsv
python3 ../../tools/owl-catalogue-audit.py \
  --rdf-example-table ../../docs/test-results/owl-rdf-example-models.tsv
python3 ../../tools/test-owl-catalogue-audit.py RdfRuleCatalogue -v
```

The regression gate requires the rule review to have zero disagreements.
It compares the separate diagnostic results with every saved row,
including the four explicit disagreements. A green regression run
means the observations were reproduced. The strict Direct DL audits
still fail on the [earlier results](20261222-owl-direct-coverage.md).

## Verification on the work branch

The focused build including the [rule review](20261222-owl-rdf-rule-transfer.md)
targets passed 455 Lake jobs. All 33 warnings came from unchanged
files. The hygiene audit read 1,457 axiom reports and passed. The
foundation gate and its 17 tests passed with 204 independent modules
and the previous 59 exceptions. The reachability check still reports
the same 30 unrelated modules. All 19 new OWL modules are reachable.

The 30 catalogue audit tests passed. Both 699-row tables and the eight
paired results matched the saved files exactly. The Direct DL strict
audits were rerun on the saved input, mapping and Functional-Style
logs. They still report 398 of 411 matches in at least one normative
form, 390 in every form, and the WebOnt-description-logic-909
disagreement. This review ran focused builds and audits. It did not
rerun the entire standards suite.
