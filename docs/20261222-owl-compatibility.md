# OWL compatibility review, 22–23 December 2026

Full compatibility remains open. The same catalogue question can
occur in several rows here. Counts must not be added across rows.

| Question or check | Matches | Approved matches |
| --- | ---: | ---: |
| Experimental Direct DL probe, previous run without budget hits | 410/411 | 350/350 |
| Experimental Direct DL probe, latest run with budget hits | 408/411 | 348/350 |
| Public checked atomic graph API | 45/411 | 36/350 |
| Checked structural Direct API, strict prefixes, universal policy | 336/411 | 298/350 |
| Checked structural Direct API, strict prefixes, grammar fragments | 339/411 | 301/350 |
| Checked structural Direct API, tolerant prefixes, grammar fragments | 385/411 | 335/350 |
| Checked mapping, any-object interpretation, strict prefixes, universal policy | 338/411 | 300/350 |
| Checked mapping, any-object interpretation, tolerant prefixes, grammar fragments | 387/411 | 337/350 |
| Direct answer evidence on every required syntax, with grammar assumptions | 390/411 | 338/350 |
| Also require the modelled DL conditions and prefix checks | 339/411 | 301/350 |
| RDF-Based graph projections | 511/699 | 385/500 |
| Also use the four exact RDF/XML proofs | 515/699 | 386/500 |
| Also use reachable supplied documents for four import cases | 523/699 | 388/500 |
| Also admit Functional Syntax with tolerant prefixes, withholding the seven Table 5.7 results | 532/699 | 397/500 |
| Also apply printed Table 5.7 to the forward translations | 537/699 | 401/500 |

The [interpretation comparison](20261223-owl-correspondence.md) explains
which Direct truth conditions follow from an RDF-Based model at a
shared standard datatype map. The proofs include scoped Direct class
assertions from the models of WebOnt-miscellaneous-102 and -103.
These assertions alone cannot establish DL conformance for a document.
The scores above are unchanged by this comparison.

The [checked mapping replay](20261223-owl-checked-mapping.md) distinguishes
71 input errors from three unknowns in the strict universal
baseline. The alternative reading of Mapping Table 5 recovers two Approved
tasks on the original graphs. The Recommendation defines no switch for
this distinction. With grammar fragments and tolerant prefixes,
23 errors and one disagreement remain on that reading. All tasks are
classified under those assumptions. The score still falls short of
full conformance.

The [Functional Syntax checks](20261223-owl-functional-inputs.md)
distinguish duplicate names, conflicting bindings, mandatory typing
and a noncanonical XML literal. In strict mode 53 tasks fail the name
requirements. A separate non-conclusion also fails §5.8.1.
All exclusions depend on the stated document links.
The three unknowns in the strict universal comparison are RDF/XML
literal cases 202, 203 and 204.

[The arity proofs](20261223-owl-arity-obstructions.md) account for three
of the RDF/XML errors. Two required documents map successfully through
canonical parsing step 5. Every possible mapping then fails a structural
multiplicity check at step 6. This leaves the match counts unchanged.

The [property chain comparison](20261223-owl-chain-conclusions.md)
explains two Approved conclusion errors. The original graphs have
RDF-Based consequences and premise models but fail the standalone
Direct mapping. A separate typed target passes the Direct checks.
Neither experiment changes the scores.

The [OWL Lite restriction examples](20261223-owl-opposed-bounds.md)
have nine matching Direct results. On the same six premise graphs,
RDF-Based Semantics also gives six consistency results and two
entailments. For the ninth task the two classes have the right union
extension, but the target collection need not exist.

The [rational number comparison](20261223-owl-rational-lists.md)
accounts for two further Approved Direct input errors. Both RDF/XML
documents end a list at the bare RDF namespace IRI. Under RDF-Based
Semantics both graphs have models, in conflict with the inconsistency
label on 002. The Functional Syntax axioms give the expected Direct
answers in both editions and satisfy the OWL 2 DL structural conditions.

The experimental probe can match by failing to find a contradiction.
The [structural Direct API](20261223-owl-checked-structure.md) checks
the DL family, datatype prerequisites and answers together. Each score
requires agreement across all normative forms. Even its tolerant mode
rejects conflicting prefixes. One Extracredit case disagrees and 25
tasks remain unknown under the two broader options together.
The atomic graph API has a separate input contract. The proof reviews
use the interpretation and reader assumptions described below.
[The RL-labelled sample](20261223-owl-rl-first-order.md) also separates
the native closure results from the first-order theory and the
independent RDF-Based evidence.

[All eight combinations](20261223-owl-profile-overlap.md) of EL, QL
and RL membership occur on satisfiable OWL 2 DL families. The same
Direct interpretation works for all eight. The RL checker input
class is Full, including inputs outside the RL profile. The separate
comparison of the 2009 and 2012 property productions records the
missing separator in both editions. These are structural witnesses
and add no catalogue results.

The [applicability audit](20261223-owl-test-applicability.md) checks
all 489 cases against both editions of OWL 2 Conformance. Throughout
this review, Approved means the literal status. Including the separate
Extracredit status brings the Working Group approved totals to 381
Direct DL tasks and 531 RDF-Based tasks. Three missing alternative
tests affect two cases. The formalised metadata still admits a model.

The [whole profile review](20261223-owl-profile-families.md) checks
all 675 normative inputs for the 418 identification cases.
**1,175/1,253** explicit EL, QL and RL labels agree. **78 disagree**
across 42 cases, including 44 disagreements on Approved labels.
One RL label is absent. The [case table](test-results/owl-profile-families.tsv)
separates structural judgements, Functional Syntax prefix checks and
RDF/XML syntax or mapping failures. On the Direct tasks, requiring
the prefix checks as well as the family conditions and answer support
leaves **339/411**, including **301/350 Approved**. This figure depends
on the grammar laws and reader assumptions described in the review.

The [family membership review](20261223-owl-family-membership.md)
checks logical and annotation literals together with the structural
conditions on one datatype map. **463/488 required Direct inputs** meet
the modelled DL conditions under the stated grammar laws. Seven readings
are excluded and 18 are unavailable. [EL, QL and RL judgements](test-results/owl-direct-membership.tsv)
use the same family. Of 411 reasoning tasks, **387** have DL evidence
for every required reading and **386** also have answer support.

The [global restriction review](20261223-owl-global-restrictions.md)
compares the 2009 and 2012 anonymous individual rules and adds checks
for simple properties, property hierarchy regularity and anonymous
individuals. In the 2012 Direct DL replay **470/488** required inputs
meet §11.2. The other 18 are unavailable. **464/488** meet all eleven
structural checks. Requiring a supported answer under the stated
grammar laws as well gives **386/411 tasks**, including **336/350
Approved**, across every normative syntax. The stricter checks leave
the previous counts unchanged.

The [family review](20261223-owl-family-syntax.md) adds eight structural
checks at the root and in imported sources. Two mapped RDF/XML inputs
repeat a single operand where the UML association needs two distinct
expressions. They affect three tasks, one Approved. Requiring all eight
checks alongside label support under the stated XML and XSD laws gives
**386/411** tasks in every normative form, including **336/350 Approved**.
The [document table](test-results/owl-direct-structure.tsv) records
the two version recommendations separately. Public document access,
current versions and redirects are explicit in the specification.
Additional DL obligations remain open.

The [checker and typing review](20261223-owl-checker-domain.md)
separates the answer, the availability of a mapped input and the
§5.8 typing constraints on its axiom closure. Both forms of
`New-Feature-Keys-007` give the same negative entailment result.
Only its RDF/XML non-conclusion declares the class `Man`.
[Document decisions](test-results/owl-direct-typing.tsv) and
[blocked tasks](test-results/owl-direct-blocked.tsv) retain the
original catalogue labels. Requiring mandatory entity typing alongside
a supported answer and logical scope under the stated XML and XSD laws
gives **389/411** tasks in every normative form, including **337/350
Approved**. Other DL requirements remain open.

[Consistency reduction proofs](20261223-owl-consistency-reduction.md)
cover the two Direct editions and 2012 RDF-Based Semantics. Using
the reduction does not create an additional catalogue result.

The [Direct DL replay](20261222-owl-direct-coverage.md)
matches 364 of 411 tasks on RDF/XML, 398 using at least one normative
syntax and 390 using every normative syntax. The strict checks still
fail. All 317 mapped Approved RDF/XML tasks match. Across all statuses
26 tasks have no normative RDF/XML. Syntax or mapping conditions block
20 further tasks across 18 documents. One Extracredit case,
`WebOnt-description-logic-909`, disagrees.
The [comparison of Table 5 readings](20261222-owl-mapping-readings.md)
finds one premise where the sort of the first object matters. Under
the broader reading the original graphs support both Approved
`WebOnt-oneOf-004` answers, including the CP 6 DL source and
closure conditions for both documents. The [separate replay](20261223-owl-table5-comparison.md)
under this reading gives **366/411** matching RDF/XML answers, including
**319/350 Approved**. The default remains 364/411 and 317/350 Approved.
The [task comparison](test-results/owl-direct-table5-syntax.tsv) holds
Functional Syntax results fixed. The broader mapping gives 400/411
with a match in at least one normative form and 392/411 in every form.
Those figures cover answers only. The mapping change does not transfer
alignment or input validation evidence from the default reading.
A projected RDF/XML grammar now explains the syntax
failure, and failed canonical parsing has explicit consequences for
checker inputs.

See also the [input conditions](20261222-owl-input-conditions.md),
[independent OWL 2 RDF-Based tables](20261222-owl-rdf-based-tables.md),
[RDF 2004 models and errata](20261222-rdf-2004-owl-models.md),
[rule transfer and its limits](20261222-owl-rdf-rule-transfer.md)
and [2004 RDF-compatible DL findings](20261222-owl-2004-rdf-compatible.md).

The [logical scope audit](20261222-owl-direct-scope.md) finds 386/411
Direct DL tasks with a supported label and checked scope in every
normative form, including 335/350 Approved tasks, for arbitrary
external datatype parameters. With [explicit XML and pattern laws](20261222-owl-grammar-scope.md)
the count rises to 390/411, including 338/350 Approved. The
[additional table](test-results/owl-direct-grammars.tsv) identifies
the four gains and the remaining excluded typed XML reading.
The [language-tag and string proofs](20261222-owl-language-tags.md)
separate the OWL production, the RDF well-formedness check and the
application option to reject unregistered subtags.

The [RDF-Based review](20261223-owl-intersection-restrictions.md#results) matches
**511 of 699 tasks** on graph projections. Thirty-one positive entailment expectations have
countermodels under the formalised conditions. Three expected
inconsistencies have models. The other 154 tasks are unresolved.
Of 500 Approved tasks, 385 match, 23 disagree and 92 are unresolved.
The [rules](20261222-owl-rdf-consequences.md) supply 119 entailments
and 51 inconsistencies. The [joint map](20261222-owl-rdf-expanded-model.md)
adds 253 consistencies, fifteen negative entailments, 60 inconsistencies
and thirteen positive entailments. Its parameters include external
standards for XML, strings and IRIs.

The [joint collection and restriction model](20261223-owl-intersection-restrictions.md)
covers two more Approved consistency questions. The model realises
the intersection list, the existential and the universal in one
interpretation. Their denotations are separate from the finite search
used to propose a witness.

The [exact RDF/XML review](20261223-owl-unit-models.md#plain-literals)
adds four positive entailments for the original documents, including
one Approved case. Counting those gives **515 of 699**, with 34
disagreements and 150 unknowns. Of 500 Approved tasks, 386 match,
23 disagree and 91 remain unknown. The projected graphs do not preserve
the distinction between plain strings and typed `xsd:string` literals.

The [separate import comparison](20261223-owl-imports-and-complements.md)
shows why the reader exclusion matters. In `WebOnt-imports-011` the
root with its import statement is consistent and has a countermodel
to the expected entailment. Supplying the auxiliary graph also gives
a consistent premise and now proves the conclusion. Including these
two results with that explicit choice brings the total to **517/699**,
including **388/500 Approved**.

The [import chain review](20261223-owl-import-chains.md) adds six
Proposed tasks to that comparison. Including exactly the supplied
graphs reachable from each root gives **523/699**, 34 disagreements
and 142 unknowns. The Approved result stays at **388/500**. The
single-document score remains separate.

The [forward mapping](20261223-owl-forward-data.md) uses Functional
Syntax on the 26 tasks for which it is the only normative input form.
Nine Approved inconsistencies follow on the structural readings.
[The four enumeration proofs](20261223-owl-forward-enumerations.md)
include a negative data assertion, two overlapping data ranges with
a complement, and a byte bound. Each of the nine documents repeats
a reserved prefix. Keeping the strict prefix rule adds zero matches.
Accepting coherent repetition gives **532/699**, including
**397/500 Approved**, with 34 disagreements and 133 unknowns.
On Approved tasks 23 disagree and 80 remain unknown.

The [facet proof](20261223-owl-forward-facets.md) adds seven refutations
under the printed guard and joint datatype map. Five match, including
four Approved. Two disagree with Approved consistency expectations.
All seven need prefix tolerance. Counting these results gives
**537/699** with 36 disagreements and 126 unknowns. On Approved tasks
**401/500** match, 25 disagree and 74 remain unknown. All 14 Functional
Syntax only inconsistency expectations now match under these choices.
The proof uses the scope of the guard. It does not compare the bounds.

The [disjoint data property comparison](20261223-owl-disjoint-data.md)
uses the same three source names under Direct Semantics, RDF-Based
Semantics and the published RL/RDF rules. All three force unequal
sources. The RDF-Based group conclusion additionally needs a list,
and the rules allow a model without explicit difference statements.

The [qualified maximum comparison](20261223-owl-qualified-and-existential-models.md)
proves the Direct consequence of `New-Feature-ObjectQCR-002` for
both OWL 2 editions. A model of the RDF-Based premises has no
resource for the complement required in the RDF conclusion.
This accounts for one Approved disagreement.

The [chain proofs](20261223-owl-property-chains.md) distinguish
transitivity from closure under further steps of a second property.
They cover both Direct editions, the RDF-Based conditions, the DL
hierarchy restriction and local EL, QL and RL grammar. For
`New-Feature-DisjointObjectProperties-002` an additional existence
assumption supplies the sequence listing the three distinct targets.

The [disjoint group proofs](20261223-owl-group-witnesses.md) explain
why the Approved `DisjointClasses-003` entailment can hold under both
Direct editions and fail under the RDF-Based conditions. A Direct
complement is a class expression. The RDF conclusion requires two
resources that denote the relevant complements.

[Membership proofs](20261223-owl-membership-proofs.md) add 21 Approved
inconsistencies. For the 53 inconsistency tasks with parsed resource
inputs, 51 match and two Proposed labels disagree with models. The
[cardinality proofs](20261223-owl-cardinality-refutations.md) resolve
50 further tasks with literals, including 45 Approved. For graph projections the
inconsistency group has fourteen unknowns. All lack normative RDF/XML.
The separate tolerant comparison leaves five inconsistency tasks unknown.

All 132 positive matches now have a premise model in this
replay, including all 100 Approved matches. All fifteen
negative matches also have an independently checked model of the
non-conclusion. They cover [class identity](20261222-owl-rdf-premise-models.md),
[nested collections](20261222-owl-collection-models.md), a
[rest cycle](20261223-owl-rdf-list-edges.md), a mixed class pair,
[two changes of string value](20261223-owl-rdf-distinct-models.md#keys-and-strings),
a [key on a proper subclass](20261223-owl-key-semantics.md#two-interpretations-used-by-the-checkers),
[two intersections with minima](20261223-owl-minimum-cardinality.md),
a [nontransitive chain](20261223-owl-property-chains.md#interpretation-and-implementation),
an [integer range](20261223-owl-integer-range.md),
[a universal restriction without a successor](20261223-owl-qualified-and-existential-models.md#an-approved-negative-test),
[an existential restriction and an ontology header](20261223-owl-qualified-and-existential-models.md#two-proposed-negative-tests)
and [subclasses of an exact restriction](20261223-owl-unit-models.md).
The [strict RDF-Based audit of graph projections](20261223-owl-intersection-restrictions.md#results)
finds matching answers with all required model evidence for **511 of
699 tasks**, including 385 of the 500 Approved tasks. It fails while
any obligation is outstanding. The separate review with substitute
datatype meanings contributes no credit.
Direct and RDF-Based tasks overlap and use different semantics.

[Three enumeration cases](20261223-owl-singleton-models.md#reading-the-w3c-cases)
add premise models. This completes the positive match for `WebOnt-I4.5-001`.
The other two positive expectations have countermodels. The property
characteristics follow, but the requested anonymous structures need
extra existence hypotheses.

The Approved test `WebOnt-unionOf-003` has a model with the specified
enumerations and no reading of the required pair of classes. The
[conditional union proof](20261223-owl-rdf-enumerated-union.md)
identifies exactly the missing existence hypothesis. The normative
tables impose conditions on every reading. Table 8.1 of the informative
appendix additionally requires the readings to exist.

Four Proposed cases about [collection edges](20261223-owl-rdf-list-edges.md)
account for the two expected inconsistencies and two of the positive
disagreements. The catalogue expects list well-formedness properties
that the formalised §§4–5 conditions do not force.

The [eight paired expectations about lists](20261222-owl-rdf-name-models.md)
require both consistency and entailment of a nonempty list. Under
the formalised normative RDF-Based clauses at a fixed standard-only
map those answers cannot both hold. The joint replay now demonstrates
a model of each premise and a countermodel to each expected positive
entailment. The Approved list disagreements are `WebOnt-I5.5-005`,
`WebOnt-equivalentClass-006` and `WebOnt-description-logic-901`.
Eight further [paired cases about restrictions](20261222-owl-rdf-literals.md)
have the same split, including seven Approved. Their goals require
an `owl:onProperty` edge. The [additional comprehension conditions](20261222-owl-comprehension-scope.md)
of §8 are informative and have their own Lean predicates.

The [shared datatype map](20261222-owl-rdf-datatype-models.md)
includes all 33 OWL 2 names relative to external syntax and pattern
parameters. A separate proof obtains the expected inconsistency of
`Datatype-Float-Discrete-001` from the printed RDF-Based Table 5.7
even after removing the bound assertions. The graph proof now counts
once in the joint replay. It does not validate rounding.

## Earlier results

The [comparison of normative syntaxes](20261222-owl-syntax-alignment.md)
explains how the task counts are combined. The figures below record
an earlier run, including its native probes.

**The strict OWL checks fail.** The main improvement is evidence for 52
more Direct DL tasks on mapped RDF/XML. A separate consistency result
disagrees with an Extracredit label. The public checked API still leaves
366 tasks open.

The [pinned catalogue](../third_party/testing/owl/all.rdf) has 489 cases
and 711 distinct reasoning tasks. Each test IRI and task type identifies
one task. Selecting a semantics and a language changes the denominator.
The same title, status or ontology can occur in more than one group.

## Direct Semantics

| Route | Matches | Disagreements | Unknown | Approved matches |
|---|---:|---:|---:|---:|
| Public checked atomic graph API | 45/411 | 0 | 366 | 36/350 |
| Standalone graph mapping | 160/411 | 0 | 251 | 140/350 |
| Mapping with import resolution and family checks | 169/411 | 0 | 242 | 149/350 |
| Earlier witness baseline | 221/411 | 1 | 189 | 200/350 |
| Current default RDF/XML witnesses | 364/411 | 1 | 46 | 317/350 |
| Alternative Table 5 reading, separate replay | 366/411 | 1 | 44 | 319/350 |

The [baseline table](test-results/owl-direct-witness-baseline.tsv)
includes each task and its assumptions. The [proof guide](20261222-owl-direct-witnesses.md)
describes the context and scope required of both inputs, unresolved
mapping work and datatype laws. The additional checker has no access to
the label or case identifier. We reproduced its table byte for byte from
a second run with a different thread count.

The [Functional-Style Syntax checks](20261214-owl-structural-results.md)
matched all 103 selected tasks in the current replay. Of these, 73 use
arbitrary datatype maps and 30 require specific datatype laws. These
tasks overlap the RDF/XML sample. Adding scores across the two readers
would double count cases and conceal disagreements between readers.

The recorded experimental DL probe matched 410/411 and 350/350 Approved. Among
the Approved matches, 178 consistency or negative results did not require
a model. Across all 711 tasks, 79 of 131 results decided by refutation
had checked certificates. The remaining 52 were unchecked. An earlier
run linked directly from the compiled Lean objects matched 409/411 with
a different pattern of budget hits. The [recorded native scores](test-results/owl-probe-20261222.json)
come from Lake's executable. A repeat on 23 December using the 2012
edition and a 3,000 ms refutation budget reproduced both Direct DL
scores and the 178 gaps. Across 711 tasks the experimental run matched
697, disagreed on 13 and skipped one, with no closure budget hits.
The checked API again returned 45 correct answers, no wrong answers
and 366 unknowns on Direct DL.

A further [full run](test-results/owl-probe-20261223.json) alongside
the [disjoint property proofs](20261223-owl-disjoint-data.md)
matched 408/411 Direct DL tasks and 348/350 Approved, with the same
3,000 ms refutation and default 30,000 ms closure limits. There were
six closure budget hits and no parse failures across the 711 tasks.
The two additional misses were Approved consistency tests
`WebOnt-miscellaneous-001` and `-002`. The engine withheld both
absence verdicts. Of the remaining Approved matches, 176 were still
by absence. The checked Direct API remained at 45 correct, zero wrong
and 366 unknown. The older results above remain separate.

[WebOnt-description-logic-909](20261214-owl-direct-909.md) is the one
Direct DL disagreement in both the recorded experimental run and the
evidence review. For the 38 structural axioms read here, Lean
proves consistency and forces a one-object domain. The statement concerns
that structural reading. No proof of the byte parser or of all possible
reverse mappings is claimed. The fixture remains unchanged.
The [comparison with RDF interpretations](20261223-owl-correspondence.md#why-there-is-no-general-converse)
excludes every Direct interpretation constructed with IR as its object
domain, because IR contains all nonnegative integer values.
The [independent RDF-Based proof](20261222-owl-reading-validity.md)
finds a contradiction on this same input. The Direct audit also checks
the separate consistency conditions for both documents of each
entailment test, under the recorded scope and datatype assumptions.

## Other native results

| Measurement | EL | QL | RL |
|---|---:|---:|---:|
| Profile labels with catalogue context | 403/418 | 408/418 | 411/417 |
| Profile labels with independent document reads | 401/418 | 408/418 | 409/417 |
| Extended RL closure applied to each labelled file | 118/121 | 87/87 | 126/126 |

The [RL rule theory and evidence audit](20261223-owl-rl-first-order.md)
separate the 78 rule rows from the extended closure, including its
comprehension assumptions. Four of the 126 RL-labelled tasks exclude
RDF-Based Semantics. Of the 122 applicable tasks, the independent
[single-document reviews](test-results/owl-rl-evidence.tsv) support 103,
disagree on seven and leave 12 unresolved. Following supplied imports
gives 105 matches. The additional [Functional Syntax comparison](20261223-owl-forward-data.md)
with tolerant prefixes gives 108 matches and seven unknowns, with seven
disagreements. Among 98 Approved tasks 91 match and seven disagree.

There are 1,253 explicit profile labels and one absent label. Between
normative syntaxes the profile results agreed in 55 pairs, with five
pairs skipped. The species check recorded 488/489 with one local override.
The EL closure failures were `New-Feature-Keys-002` and
`WebOnt-someValuesFrom-003`. The skipped inconsistency test,
`WebOnt-Thing-005`, has only an RDF-Based label. The QL and EL rows
exercise the RL closure algorithm. They say nothing about completeness
of a dedicated QL or EL engine.

RDF-Based reasoning recorded 203/699 matches, 124 failures, 370 cases
without a refutation and two local overrides. Adding balanced refutation
gave 266/699 matches. On the Approved subset these routes gave 156/500
and 218/500. A lack of refutation supplies no proof of consistency.

## Reproduction and limits

The [native compatibility procedure](20261213-owl-compatibility.md)
selects the 2012 edition. The 2004 and 2009 menus describe historical
choices. The probe rejects those selections. See [key semantics by
edition](20261222-owl-key-editions.md) for a comparison of one substantive
change between the OWL 2 editions. See the [independent entry points](20261222-specification-imports.md)
for the separation from the test clients.

Run from `formal/lean4` with the pinned Lean toolchain.

```sh
lake build l4owl-probe
python3 ../../tools/test-owl-catalogue-audit.py -v
python3 ../../tools/check-owl-compatibility.py --output-dir /tmp/owl-report --jobs 2
```

The compatibility command returns nonzero. The [23 December run](test-results/owl-probe-20261223.json)
used `--jobs 1` alongside the Lean rebuild. Across all 711 tasks the
experimental engine matched 695, failed 15 and skipped one. The
extended RL closure matched 560, failed 150 and skipped one. The
experimental DL, whole-catalogue RL and RDF-Based diagnostics reported
six, one and four closure budget hits respectively. The regression gate
failed. No threshold or default has been changed.

The three affected DL cases were also run with a longer per-closure
budget. All four selected tasks matched, with zero budget hits and zero
parse failures. The two Approved matches still rely on absence of a
refutation. These results have not been substituted into the full run.
From `formal/lean4` the diagnostic command is

```sh
.lake/build/bin/l4owl-probe --cap-ms 300000 --dl --refute-ms 3000 \
  --case WebOnt-miscellaneous-001 --case WebOnt-miscellaneous-002 \
  --case WebOnt-miscellaneous-011 all.rdf
```

### Earlier measurements

The [22 December run](test-results/owl-probe-20261222.json) used two jobs on a shared
four-core machine. I reprocessed the complete native logs with the
updated diagnostic reporting code. The scores and counters in the JSON
are from one run, with a 30-second closure limit. The full closure
measurement fell below the 560 baseline at 558/711, with 152 failures
and one skip. The experimental DL, whole-catalogue RL and RDF-Based
runs recorded two, two and four closure budget hits respectively. No
parse failures were reported in those runs. The regression check fails
even when scores reach the baseline if a budget hit is present.

A separate replay selected the affected cases with
`--cap-ms 300000`. This controls each closure. Total elapsed time can be longer.
The complete run and the replays must be reported separately. The
larger budget was diagnostic and did not change any defaults or
regression thresholds.

| Replay on WebOnt-miscellaneous cases | Tasks | Matches | Budget hits |
|---|---:|---:|---:|
| Experimental DL, 011 | 2 | 2 | 0 |
| RL closure, 001 and separately 002 with 011 | 4 | 4 | 0 |
| RDF-Based, 001, 002 and 011 | 4 | 1 | 0 |

The RDF-Based replay used the interim executable linked from the same
Lean objects while the native build ran. Three cases remained unrefuted.
The other two replays used the Lake executable. To repeat all three
measurements with the Lake executable, use the following commands from
`formal/lean4`. Task selections overlap across regimes.

```sh
probe=.lake/build/bin/l4owl-probe
"$probe" --cap-ms 300000 --dl --refute-ms 3000 --case WebOnt-miscellaneous-011 all.rdf
"$probe" --cap-ms 300000 --case WebOnt-miscellaneous-001 all.rdf
"$probe" --cap-ms 300000 --case WebOnt-miscellaneous-002 --case WebOnt-miscellaneous-011 all.rdf
"$probe" --cap-ms 300000 --rdf-based --refute-ms 3000 --case WebOnt-miscellaneous-001 \
  --case WebOnt-miscellaneous-002 --case WebOnt-miscellaneous-011 all.rdf
```

## Current proof priorities

* Classify the 34 RDF-Based tasks without evidence on parsed
  resource inputs. There are 23 consistency, nine positive entailment
  and two negative entailment tasks. Keep the 81 non-resource input
  diagnoses on graph projections,
  26 missing normative RDF/XML inputs, twelve import contexts and
  one premise parse failure separate.
* Preserve RDF 2004 literal forms at the document boundary. The RDF
  1.1 projection can collapse plain and typed spellings. A theorem for
  one recovered reading cannot justify a result for every preimage.
* Keep the 34 RDF-Based disagreements on the graph comparisons, the
  two further disagreements on the recovered Functional Syntax
  premises and the Direct DL disagreement visible. Additional
  comprehension, datatype laws and different mappings belong in
  separate comparisons.
* Track edition, profile, input syntax and implementation capability
  separately. A theorem for a class expression does not certify an
  ontology as DL or establish that a reasoner implements a profile.

## Priorities from the earlier review

The [Direct DL replay](20261222-owl-direct-coverage.md) and
[input review](20261222-owl-input-conditions.md) now account for the
mapped questions, missing inputs and normative syntax alternatives.
The [RDF-Based replay](20261222-owl-rdf-rule-transfer.md) measures a
separate set of proofs under the 2012 table conditions. The task counts
below describe the starting point for that work.

1. Separate the 46 Direct DL tasks with missing inputs from the 143
   mapped questions left open. For the first group, 26 lack normative
   RDF/XML. Review their other normative syntaxes and prove when the
   resulting structural theories agree. For the other 20, record the
   missing mapping production or import obligation.
2. For the mapped questions, prioritise certificate checking for the
   remaining 67 inconsistency and 50 positive entailment tests. Reuse
   models only after checking the same premises, conclusion, assignment
   scope and datatype requirements. Keep the negative controls for
   anonymous witnesses and the [909 counterexample](20261214-owl-direct-909.md).
3. Keep the public API result separate until its reader, import closure
   and error reporting have the proofs required by the new route. Check
   profile recognition independently for every normative document.
4. Measure the expensive closure cases in isolation. Require a complete
   run with no budget hits before reporting a regression pass. Separate
   historical editions and RDF-Based conditions still need independent
   coverage.
