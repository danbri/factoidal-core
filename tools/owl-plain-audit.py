#!/usr/bin/env python3
"""Check the separate replay of OWL 2 RDF-Based positive tests on RDF/XML.

Lean checks the entailment and premise model for the recovered RDF 2004
graphs. These answers do not extend to every preimage of the projected
triples. Keep this report separate from the rule and joint replay scores.
Run python3 -I tools/owl-plain-audit.py [--json] from the repository root.
"""
import argparse
import json
import runpy
import sys
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path

CATALOGUE = runpy.run_path(str(Path(__file__).with_name('owl-catalogue-audit.py')))
RESULTS = Path(__file__).resolve().parents[1] / 'docs/test-results'
PLAIN = RESULTS / 'owl-rdf-plain.tsv'
RULES = RESULTS / 'owl-rdf-rule-transfer.tsv'
JOINT = RESULTS / 'owl-rdf-joint-models.tsv'
POSITIVE = 'PositiveEntailmentTest'
HEADER = 'id\ttype\tstatus\toutcome\tevidence\tiri'
# Regression expectations only. The Lean checker never sees these identifiers.
EXACT = {'WebOnt-FunctionalProperty-002': ('Proposed', 'joint literal model'),
         'WebOnt-I5.1-001': ('Proposed', 'joint blank key model'),
         'WebOnt-InverseFunctionalProperty-002': ('Proposed', 'joint literal model'),
         'WebOnt-sameAs-001': ('Approved', 'joint literal model')}


def inventory():
    directory = CATALOGUE['DEFAULT']
    census = CATALOGUE['audit'](directory)
    r, t = CATALOGUE['R'], CATALOGUE['T']
    imports = {node.attrib[r + 'about']
               for node in ET.parse(directory / 'all.rdf').findall(t + 'TestCase')
               if node.find(t + 'importedOntology') is not None}
    return census, imports


def reconcile(census, imports, table, rules, joint):
    combined = CATALOGUE['reconcile_rdf_combined'](census, rules, joint)
    errors = list(combined['errors'])
    lines = table.splitlines()
    if not lines or lines[0] != HEADER:
        errors.append('Missing or malformed exact document header')
    if errors:
        return dict(errors=errors)

    # Both tables have been checked against all.rdf by IRI and task.
    left = {u['iri']: u for u in combined['rules']['units'] if u['type'] == POSITIVE}
    right = {(u['iri'], u['type']): u for u in combined['joint']['units']}
    seen, exact, reasons = set(), {}, Counter()
    for n, line in enumerate(lines[1:], 2):
        fields = line.split('\t')
        if len(fields) != 6:
            errors.append(f'Malformed exact document row {n}')
            continue
        ident, task, status, outcome, evidence, iri = fields
        if task != POSITIVE or iri not in left or iri in seen:
            errors.append(f'Unexpected or duplicate exact document task {iri} {task}')
            continue
        seen.add(iri)
        positive = left[iri], right[iri, POSITIVE]
        if any((ident, status) != (u['id'], u['status']) for u in positive):
            errors.append(f'Wrong exact document metadata for {iri}')

        # Check the reader exclusions against the catalogue independently of
        # the other runs. Neither a parse failure nor a proof may hide one.
        excluded = None
        if 'RDFXML' not in census['cases'][iri]['normativeSyntax']:
            excluded = 'no normative RDF/XML'
        elif iri in imports:
            excluded = 'import context'
        for unit in positive:
            if unit['outcome'] == 'unknown' and unit['evidence'] not in {'no evidence', 'non-resource term'}:
                diagnosis = unit['evidence']
            else:
                diagnosis = None
            if diagnosis != excluded:
                errors.append(f'Wrong input diagnosis in projected replay for {iri}')
        if (outcome, evidence) == ('exact', 'plain equality') and not excluded:
            if any((u['outcome'], u['evidence']) != ('unknown', 'non-resource term') for u in positive):
                errors.append(f'Expected two unproved non-resource projections for {iri}')
            model = right.get((iri, 'ConsistencyTest'), {})
            exact[ident] = status, model.get('evidence')
            if model.get('outcome') != 'joint' or exact[ident] != EXACT.get(ident):
                errors.append(f'Expected the corresponding joint model of the same premise for {iri}')
        elif (outcome, evidence) != ('unknown', excluded or 'no proof'):
            errors.append(f'Wrong exact document outcome or evidence for {iri}')
        reasons[evidence] += 1

    for iri in sorted(left.keys() - seen):
        errors.append(f'Missing exact document task {iri}')
    if exact != EXACT:
        errors.append(f'Unexpected exact document matches {sorted(exact.items())}')
    parsed = reasons['no proof'] + reasons['plain equality']
    if (len(seen), parsed) != (201, 194):
        errors.append(f'Review exact document inventory of {len(seen)} tasks and {parsed} parsed pairs')
    if errors:
        return dict(errors=errors)
    # Each exact proof fills a previously unknown task and includes
    # the corresponding model. Preserve the graph-only report separately.
    approved = sum(status == 'Approved' for status, _ in exact.values())
    documents = {}
    for group, gain in [('all', len(exact)), ('approved', approved)]:
        counts = combined['rdfCombined'][group]
        obligations = combined['rdfObligations'][group]
        documents[group] = dict(total=counts['total'], projected=obligations['covered'],
                                exactOnly=gain, covered=obligations['covered'] + gain,
                                disagreements=counts['disagreements'], unpaired=obligations['unpaired'],
                                unknown=counts['unknown'] - gain)
    return dict(errors=[], total=len(seen), parsed=parsed, exact=len(exact),
                approvedExact=approved, documents=documents,
                unknown=len(seen) - len(exact), evidence=dict(reasons))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plain-table', type=Path, default=PLAIN)
    parser.add_argument('--rdf-rule-table', type=Path, default=RULES)
    parser.add_argument('--rdf-joint-table', type=Path, default=JOINT)
    parser.add_argument('--strict-documents', action='store_true',
                        help='Fail unless all catalogue tasks are covered with their model obligations')
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    try:
        report = reconcile(*inventory(), args.plain_table.read_text(encoding='utf-8'),
                           args.rdf_rule_table.read_text(encoding='utf-8'),
                           args.rdf_joint_table.read_text(encoding='utf-8'))
    except (ET.ParseError, OSError, KeyError, ValueError) as exc:
        report = dict(errors=[str(exc)])
    if args.json:
        print(json.dumps(report, sort_keys=True, indent=2))
    elif report['errors']:
        for error in report['errors']:
            print('ERROR  ' + error, file=sys.stderr)
    else:
        print(f"RDF-Based positive tasks on exact RDF/XML documents  {report['total']} tasks, "
              f"{report['parsed']} parsed, {report['exact']} proved ({report['approvedExact']} Approved), "
              f"{report['unknown']} unknown")
        for group, result in report['documents'].items():
            print(f"RDF-Based {group} including exact documents  {result['covered']}/{result['total']} "
                  f"covered, {result['disagreements']} disagreements, {result['unpaired']} unpaired, "
                  f"{result['unknown']} unknown")
    if report['errors']:
        return 1
    all_tasks = report['documents']['all']
    return int(args.strict_documents and all_tasks['covered'] != all_tasks['total'])


if __name__ == '__main__':
    sys.exit(main())
