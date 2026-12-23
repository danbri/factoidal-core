# OWL 2 documents, imported sources and structural checks, 23 December 2026

[Compatibility](20261222-owl-compatibility.md) ·
[Documents and checks](test-results/owl-direct-structure.tsv) ·
[Root typing](20261223-owl-checker-domain.md) ·
[Specification imports](20261222-specification-imports.md)

The [global restriction review](20261223-owl-global-restrictions.md)
extends the structural report. The original eight checks described here
are retained in its `basic` column. The `mandatory` column and
`--strict-structure` now include three further checks on simple properties,
property hierarchy regularity and anonymous individuals.

**Two RDF/XML inputs lose a required operand when we count structural
identities.** They affect three Direct DL tasks, including one Approved
entailment. The logical answers still match. An additional four
Functional Syntax inputs lack mandatory declarations. Eighteen RDF/XML
inputs have no reading on the default mapping.

## What the catalogue establishes

The pinned [catalogue](../third_party/testing/owl/README.md) yields
411 Direct DL tasks in 488 task and syntax combinations. Each task
requires its premise and, where applicable, its conclusion or
non-conclusion. The table below counts documents by case, syntax and
role, using a shared premise only once. Its total of 488 is coincidental.

| Required documents | RDF/XML | Functional Syntax |
| --- | ---: | ---: |
| Total | 385 | 103 |
| Unavailable | 18 | 0 |
| Available | 367 | 103 |
| More than one resolved ontology | 1 | 0 |
| Fail the structural multiplicities | 2 | 0 |
| Fail mandatory entity typing | 0 | 4 |
| Meet all eight checked conditions | 365 | 99 |

All available inputs meet the other six checks and both version
conventions within their resolved families. Only the premise of
`WebOnt-imports-011` uses more than one resolved ontology. The synthetic
examples below test behaviours the catalogue does not exercise.

| Required evidence in every normative form | All 411 tasks | Approved 350 |
| --- | ---: | ---: |
| Matching logical answer | 390 | 338 |
| Eight structural checks alone | 387 | 336 |
| Supported label under the XML and XSD laws, plus root typing | 389 | 337 |
| Supported label under the same laws, plus all eight checks | 386 | 336 |

The last two rows include the side conditions for entailment tests
and use the [explicit grammar assumptions](20261222-owl-grammar-scope.md).
The corresponding final counts for the overlapping catalogue labels
are EL 106/114, QL 76/81 and RL 111/120. These are Direct DL tasks
carrying a positive label. A label supplies no proof of profile membership
or of a checker's completeness for the profile. All original test labels,
input spellings and answer tables are retained.

## When two occurrences give one operand

The [Structural Specification §2.1](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Structural_Specification)
allows duplicates in exchange syntaxes and says they SHOULD be
eliminated in conversion. We apply the UML multiplicities to sets of
distinct structural identities. This is a choice of how to assess the
converted objects. A duplicate by itself is no RDF syntax error.
An ordered property chain can still contain the same step twice.

* In the Approved `WebOnt-I5.26-009` conclusion a restriction on `p`
  with minimum cardinality one has an `owl:equivalentClass` edge to
  itself. The catalogue description even presents the original
  equivalence with one operand. Under the OWL 2 set reading there
  is one class expression. The premise passes, so its separate
  consistency test is unaffected.
* The Extracredit `WebOnt-description-logic-206` premise defines
  `C40`, `C62`, `C84`, `C88`, `C114` and `C136` using intersections
  with two copies of the class `http://oiled.man.example.net/test#TOP`.
  Each list has two positions and only one distinct member. This premise
  serves both the consistency and the positive entailment task.

[ArityExamples](../formal/lean4/L4Factoidal/OWL/ArityExamples.lean)
proves that self-equivalence holds under every interpretation and
that intersecting a class with itself preserves its extension.
It also proves the failures of the corresponding structural
multiplicities. This establishes facts about the projected expressions.
[MappingArityFailure](20261223-owl-arity-obstructions.md) extends the
exclusion to **all** candidate families for these two graphs on both
Table 5 readings. The proof uses the same UML interpretation and assumes
the supplied RDF/XML to graph correspondence.

## The specification and its clients

[FamilySyntax](../formal/lean4/L4Factoidal/OWL/FamilySyntax.lean) defines
predicates on written sources and sets of structural axiom identities.
Its theorem `Family.conditions_split` proves both directions of the
decomposition of the existing `Family.Conditions` into `Family.Syntax`
and `Family.FurtherConditions`. The specification has no dependency on
the finite traversal, document reader or test harness.

| Field | Where the condition applies |
| --- | --- |
| `headers` | Each written ontology and version IRI, including the dependency of a version IRI on an ontology IRI |
| `annotationNames` | Annotation property names throughout each source's ontology annotations |
| `arity` | Each written source, including nested expressions and the explicit chain production |
| `entities` | Reserved vocabulary by entity kind across the root axiom closure |
| `topData` | Every occurrence of `owl:topDataProperty` in that closure |
| `typing` | Each source's own axiom closure, with the §5.8.1 built-ins |
| `definitions` | Each source's own closure, counting structurally distinct datatype definitions |
| `ordering` | Acyclic dependencies of datatype definitions across the root closure |

The three checks on the root suffice for all its subsets. A missing
declaration or definition in a child can be supplied by the importer
in the union. [FamilyCoverageExample](../formal/lean4/L4Factoidal/OWL/FamilyCoverageExample.lean)
proves that a root can meet §5.8.1 with every import resolved while
a child fails, excluding the full conditions for any datatype map.

[MappingClosure](../formal/lean4/L4Factoidal/OWL/MappingClosure.lean)
derives sufficient traversal bounds from the resolved keys, including
cycles and aliases. A caller must prove membership to obtain a source
closure. [FamilySyntaxCheck](../formal/lean4/L4Factoidal/OWL/FamilySyntaxCheck.lean)
proves the finite decisions equivalent to their individual predicates,
and proves the whole report invariant under changes of presentation.
The standalone reader declines imports. The resolved reader retains the
written sources and proves that their imports resolve.

We take [§11.2](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#The_Restrictions_on_the_Axiom_Closure)
literally for `owl:topDataProperty`. Its only permitted axiom occurrence
is as superproperty in `SubDataPropertyOf`. An explicit declaration
is another occurrence. The implicit built-in declaration is still
available. A repeated identical definition counts once, including its
annotations. Dependency edges come from the defining data range, including
literal datatypes in facets. [DatatypeDecisionTests](../formal/lean4/L4Factoidal/OWL/DatatypeDecisionTests.lean)
separates classification, identity and acyclicity.

## Versions, documents and redirects

[OntologyDocuments](../formal/lean4/L4Factoidal/OWL/OntologyDocuments.lean)
models the common §§3.1–3.4 text of the
[2009](https://www.w3.org/TR/2009/REC-owl2-syntax-20091027/#Ontology_Documents)
and [2012](https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/#Ontology_Documents)
Recommendations. The series and its current version are external
to the ontology's structural syntax. The snapshot describes a
published collection with one current version per named series.
Public availability is a relation. A single result per address is
an explicit extra hypothesis where used.

* The publication recommendations distinguish unnamed, unversioned,
  current and previous ontologies. The archival rule reads “solely”
  as a restriction on the public addresses of the chosen document.
  It requires a previous version to have a version IRI. Equality of
  ontology and version IRIs is legal. Under single-valued public
  access, maintaining both addresses for that version forces it to
  stay current while the §3.2 recommendations hold.
* A client may redirect an IRI. At the document level the result must
  be preserved before conversion. Lean proves this suffices to preserve
  import closure. [The example](../formal/lean4/L4Factoidal/OWL/OntologyDocumentsTests.lean)
  changes the current version from 2.0 to 3.0 and uses a private copy of
  2.0. The catalogue cannot establish public availability or validate
  any external cache.
* The two finite observations `uniqueNames` and `compatibleVersions`
  check the §3.1 and §3.4 conventions only within the resolved family.
  They use the resolved keys as ontology identities. The second includes
  direct `owl:incompatibleWith` ontology annotations targeting either an
  ontology or version IRI. Neither convention enters `mandatory`.

The replay is for 2012 Direct DL. Shared clauses do not transfer a
result to OWL 1 or to all of OWL 2 (2009). For example, both OWL 2
editions require at least one property across the two groups in a key,
but [the semantic treatment of keys](20261223-owl-key-semantics.md)
requires separate edition parameters.

## Verification and remaining work

The eight checks are necessary for the modelled DL conditions.
Even with the three additional global checks, the reference datatype
map and its lexical and facet meanings, literal and annotation values
still need evidence. The interpretation of a
particular document also requires independent syntax and mapping
evidence. A failed structural observation does not prove inconsistency.

[The regression script](../tools/check-w3c-semantics.sh) compares the
new table with the output from both Lean replays. From the repository
root, with their combined logs in `direct.log`, run

```sh
python3 -I tools/owl-scope-audit.py --log direct.log --structural-tsv |
  diff -u docs/test-results/owl-direct-structure.tsv -
python3 -I tools/owl-scope-audit.py --log direct.log --strict-structure
```

The diff should be empty. The strict command fails for an unavailable
input or a failed mandatory field. It deliberately ignores the two
version recommendations. The strict logical and syntax checks also
remain red. The [RDF-Based counts](20261223-owl-unit-models.md#results)
were checked against the existing evidence tables. This step did not
regenerate the RDF-Based witnesses or run the native application.

The selected Lean build completed 1,052 jobs, including both independent
specification imports and the example modules. The hygiene check read
3,903 axiom reports. The 163 foundation and OWL audit controls passed.
Both Direct replays reproduced the previous answer evidence. The
regression comparison includes the separate Table 5 reading and uses
the earlier header replay for unchanged input diagnoses.
