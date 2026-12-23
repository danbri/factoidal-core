---
title: Test results
layout: base.njk
---

# Test results

Scores and measurements of Factoidal and of Foafnaut, the browser built on the same code.
Each page below reads its numbers from a recorded run; none is written by hand.

## Pages

- [Conformance](../web/hub/conformance/): Test262 (JavaScript) and the Web Platform Tests from full measured runs of Foafnaut, next to other browsers, with the history of every run.
- [Standards support](../web/hub/#standards-support): one row for each W3C data standard suite (RDF, SPARQL, OWL 2, SHACL, ShEx, JSON-LD, XSLT and more), from the latest scoreboard record.
- [Rendering and font scores](../web/hub/render-scores/): the score of each rendering and font suite by commit, and the largest failure groups.

## Files in this directory

Machine-readable results of older benchmark and server test runs:

- [Checked RDF/XML mapping and OWL 2 Direct DL answers](owl-checked-mapping.tsv) record the premise, goal, error and model evidence for [both interpretations of Mapping Table 5](../20261223-owl-checked-mapping.md).
- [Functional Syntax input checks](owl-checked-functional.tsv) record the required roles and both prefix policies for [103 Direct DL tasks](../20261223-owl-functional-inputs.md).
- [Checked structural OWL 2 Direct DL answers](owl-checked-structural.tsv) include both grammar policies, prefix diagnostics and side models on [all 488 required readings](../20261223-owl-checked-structure.md).
- [OWL 2 Direct DL witness baseline](owl-direct-witness-baseline.tsv) records every reviewed answer, unknown and disagreement. See the [proof obligations and measurement procedure](../20261222-owl-direct-witnesses.md).
- The [OWL 2 XML and pattern table](owl-direct-grammars.tsv) shows the [additional results under the grammar laws](../20261222-owl-grammar-scope.md).
- [OWL 2 Direct DL logical scope](owl-direct-scope.tsv) records [input and datatype obligations](../20261222-owl-direct-scope.md) separately from answers.
- [OWL 2 entailment test validity](owl-direct-validity.tsv) records the [separate consistency obligations](../20261222-owl-reading-validity.md) by normative syntax.
- [OWL 2 Direct DL comparison by document](owl-direct-alignment.tsv) records axiom comparisons, missing readings and countermodels. See the [results by normative syntax](../20261222-owl-syntax-alignment.md).
- [OWL 2 RDF-Based rule review](owl-rdf-rule-transfer.tsv) records each of the 699 tasks under the [parameterised interpretation conditions](../20261222-owl-rdf-rule-transfer.md).
- [OWL 2 RDF-Based joint map review](owl-rdf-joint-models.tsv) records the 699 tasks using the [33-name map and its external parameters](../20261222-owl-rdf-expanded-model.md). Combining the joint map with rule evidence gives [511 matches, 34 disagreements and 154 unknowns](../20261223-owl-intersection-restrictions.md#results).
- [OWL 2 forward mapping](owl-rdf-forward.tsv) covers the 26 RDF-Based tasks with only Functional Syntax. With tolerant prefixes, [nine refutations](../20261223-owl-forward-enumerations.md) agree with the catalogue. [Seven more](../20261223-owl-forward-facets.md) rely on printed Table 5.7 and include two disagreements. All 16 fail the strict header test.
- [Positive entailments on exact RDF/XML documents](owl-rdf-plain.tsv) records four additional proofs that rely on the original plain literal spelling. The review includes all 201 positive tasks.
- [OWL 2 RDF-Based import chains](owl-rdf-import-chains.tsv) compares root, all supplied graphs and [reachable graphs](../20261223-owl-import-chains.md) on six further tasks.
- [OWL 2 RDF-Based import comparison](owl-rdf-imports.tsv) covers the twelve import exclusions. [Document availability](../20261223-owl-imports-and-complements.md) changes one entailment answer.
- [Independent RDF-Based evidence for RL-labelled tests](owl-rl-evidence.tsv) records all 126 reasoning tasks, including four that exclude RDF-Based Semantics. Each row distinguishes the rule, joint model and exact document evidence from the native closure score. The [import options](../20261223-owl-disjoint-data.md#results) remain separate from this single-document table.
- [Blocked Direct RDF/XML tasks](owl-direct-blocked.tsv) records each required role with a syntax or mapping obstruction.
- [Direct DL structural checks](owl-direct-structure.tsv) report [eleven structural decisions, including the 2012 global restrictions](../20261223-owl-global-restrictions.md), and two separate version conventions for the resolved sources of each input.
- [Direct DL and profile membership](owl-direct-membership.tsv) records [DL, EL, QL and RL on each chosen reading](../20261223-owl-family-membership.md), including annotation obligations on the joint datatype map.
- [Profile identification across documents](owl-profile-families.tsv) records [the separate family, prefix and mapping evidence](../20261223-owl-profile-families.md) for all 418 profile identification cases.
- [Direct DL entity typing](owl-direct-typing.tsv) compares [mandatory typing and optional declaration consistency](../20261223-owl-checker-domain.md) for every required document.
- [Direct DL under the alternative Table 5 mapping](owl-direct-table5-syntax.tsv) compares the normative syntaxes for the same catalogue tasks.
- [Paired RDF-Based expectations](owl-rdf-first-omission.tsv) records eight conflicts about [list existence](../20261222-owl-rdf-name-models.md). The [example model review](owl-rdf-example-models.tsv) uses substitute datatype meanings and contributes no conformance credit.
- [Native OWL probe, 23 December 2026](owl-probe-20261223.json) records the default budgets. The [longer diagnostic replay](../20261222-owl-compatibility.md#reproduction-and-limits) is separate.
- [Native OWL probe, 22 December 2026](owl-probe-20261222.json) includes the [scores, time limits and incomplete checks](../20261222-owl-compatibility.md).
- [closure-bench-baseline.json](closure-bench-baseline.json): RDFS and OWL 2 RL closure timings.
- [npm-costs.json](npm-costs.json): size and start-up costs of the npm package.
- [perf-quadstore-baseline.json](perf-quadstore-baseline.json): quad store benchmark baseline.
- [ukparliament-bench.json](ukparliament-bench.json) ([CSV](ukparliament-bench.csv)) and [ukparliament-bench-modern.json](ukparliament-bench-modern.json) ([CSV](ukparliament-bench-modern.csv)): SPARQL timings over the UK Parliament data.
- [lws-touchstone-2026-10-21-index/run.txt](lws-touchstone-2026-10-21-index/run.txt): Linked Web Storage server tests of 2026-10-21.
