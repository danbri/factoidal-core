#!/usr/bin/env python3
"""Reconcile OWL 2 Conformance §§3.2.4, 3.2.8 and 3.4 against all.rdf.

The 2009 and 2012 editions use the same applicability clauses. This checks
named links in the export, including the reverse of each asserted edge.
Missing links are gaps in explicit evidence. An OWL interpretation may
supply witnesses that are absent from the document.
"""
import argparse
import json
import runpy
import sys
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path

CATALOGUE = runpy.run_path(str(Path(__file__).with_name('owl-catalogue-audit.py')))
DEFAULT, R, T = (CATALOGUE[k] for k in ('DEFAULT', 'R', 'T'))
MARK = 'APPLICABILITY'
STATUS = ('Approved', 'Extracredit', 'Proposed', 'Rejected')
SEMANTICS = (('DIRECT', 'direct', 'suppliedDirect'),
             ('RDF-BASED', 'rdfBased', 'suppliedRdfBased'))
SAMPLES = ('directDlSample', 'rlSample', 'rdfSample')
FIELDS = {'iri', 'status', 'direct', 'rdfBased', 'alternatives', *SAMPLES,
          'suppliedDirect', 'suppliedRdfBased'}


def read_links(path):
    """Read only flat case assertions from this RDF/XML export."""
    root = ET.parse(path)
    links = {}
    tag = T + 'alternativeSemanticsTest'
    seen = 0
    for case in root.findall(T + 'TestCase'):
        iri = case.attrib[R + 'about']
        if iri in links:
            raise ValueError(f'Duplicate case {iri}')
        links[iri] = set()
        for edge in case.findall(tag):
            if set(edge.attrib) != {R + 'resource'} or len(edge) or (edge.text or '').strip():
                raise ValueError(f'Expected a named alternative for {iri}')
            links[iri].add(edge.attrib[R + 'resource'])
            seen += 1
    if seen != len(root.findall('.//' + tag)):
        raise ValueError('Alternative outside the case records')
    return links


def inventory(cases, links):
    """Keep the written edges separate from the symmetric relation."""
    if cases.keys() != links.keys():
        raise ValueError('Alternative sources differ from the case inventory')
    neighbours = {iri: set() for iri in cases}
    rows = {}
    for iri, case in cases.items():
        status = case['status']
        if len(status) > 1 or (status and status[0] not in STATUS):
            raise ValueError(f'Invalid status for {iri}')
        row = rows[iri] = dict(iri=iri, status=status[0] if status else 'other',
                               alternatives=sorted(links[iri]))
        for label, key, _ in SEMANTICS:
            pos = label in case['semantics']
            neg = label in case['negative'].get('semantics', [])
            if pos and neg:
                raise ValueError(f'Conflicting {label} assertions for {iri}')
            row[key] = 'positive' if pos else 'negative' if neg else 'missing'
        # Check the reporting filters with the original export. These
        # labels do not decide DL or profile membership.
        approved = row['status'] == 'Approved'
        dl = 'DL' in case.get('species', []) and 'DL' not in case['negative'].get('species', [])
        rl = 'RL' in case.get('profile', []) and 'RL' not in case['negative'].get('profile', [])
        row['directDlSample'] = approved and row['direct'] == 'positive' and dl
        row['rdfSample'] = approved and row['rdfBased'] == 'positive'
        row['rlSample'] = row['rdfSample'] and rl
        for target in links[iri]:
            if target not in cases:
                raise ValueError(f'Unknown alternative {target} for {iri}')
            neighbours[iri].add(target)
            neighbours[target].add(iri)

    for iri, targets in neighbours.items():
        if len(targets) > 1:
            raise ValueError(f'Nonfunctional symmetric links at {iri}')
        for label, key, supplied in SEMANTICS:
            if rows[iri][key] == 'negative' and any(rows[j][key] == 'negative' for j in targets):
                raise ValueError(f'Shared negative {label} on linked cases at {iri}')
            rows[iri][supplied] = any(rows[j][key] == 'positive' for j in targets)
    return rows


def observation(line):
    if not line.startswith(MARK + ' '):
        raise ValueError('Expected a space after ' + MARK)
    row = json.loads(line[len(MARK) + 1:], object_pairs_hook=CATALOGUE['_unique_fields'])
    if not isinstance(row, dict) or row.keys() != FIELDS:
        raise ValueError('Expected exactly the applicability fields')
    if not isinstance(row['iri'], str) or row['status'] not in (*STATUS, 'other'):
        raise ValueError('Invalid case IRI or status')
    if any(type(row[k]) is not bool for k in SAMPLES):
        raise ValueError('Invalid scope predicate')
    for _, key, supplied in SEMANTICS:
        if row[key] not in ('positive', 'negative', 'missing') or type(row[supplied]) is not bool:
            raise ValueError(f'Invalid or conflicting {key} observation')
    edges = row['alternatives']
    if (not isinstance(edges, list) or not all(isinstance(t, str) for t in edges)
            or len(edges) != len(set(edges))):
        raise ValueError('Expected a set of named alternatives')
    row['alternatives'] = sorted(edges)
    return row


def reconcile(rows, log):
    seen = set()
    for n, line in enumerate(log.splitlines(), 1):
        if not line.lstrip().startswith(MARK):
            continue
        try:
            row = observation(line)
        except ValueError as exc:
            raise ValueError(f'Line {n} {exc}') from exc
        iri = row['iri']
        if iri not in rows:
            raise ValueError(f'Unknown case {iri}')
        if iri in seen:
            raise ValueError(f'Duplicate observation for {iri}')
        seen.add(iri)
        for target in row['alternatives']:
            if target not in rows:
                raise ValueError(f'Unknown alternative {target} for {iri}')
        for key, value in row.items():
            if value != rows[iri][key]:
                raise ValueError(f'{key} differs from all.rdf for {iri}')
    missing = sorted(rows.keys() - seen)
    if missing:
        raise ValueError(f'Missing {len(missing)} observations including {missing[0]}')


def gaps(rows):
    return [(iri, label) for iri, row in sorted(rows.items())
            for label, key, supplied in SEMANTICS
            if row[key] == 'negative' and not row[supplied]]


def report(cases, rows):
    counts = Counter(r['status'] for r in rows.values())
    links = [(r['iri'], t) for r in rows.values() for t in r['alternatives']]
    pairs = {frozenset(edge) for edge in links}
    print(f'OWL 2 applicability  {len(rows)} cases, {len(links)} asserted links, '
          f'{len(pairs)} linked pairs')
    print('Cases  ' + ', '.join(f'{s} {counts[s]}' for s in (*STATUS, 'other')))
    signed = Counter((r['direct'], r['rdfBased']) for r in rows.values())
    print(f"Both {signed['positive', 'positive']}, Direct only {signed['positive', 'negative']}, "
          f"RDF-Based only {signed['negative', 'positive']}, neither {signed['negative', 'negative']}")
    for label, key, dl in [('Direct', 'direct', False), ('Direct DL', 'direct', True),
                           ('RDF-Based', 'rdfBased', False)]:
        selected = [i for i, r in rows.items() if r[key] == 'positive'
                    and (not dl or 'DL' in cases[i]['species'])]
        tasks = Counter(rows[i]['status'] for i in selected for _ in cases[i]['units'])
        approved, extra = tasks['Approved'], tasks['Extracredit']
        print(f'{label}  {len(selected)} cases, {sum(tasks.values())} tasks, '
              f'Approved {approved}, Extracredit {extra}, WG-approved {approved + extra}')
    print('Probe subsets  ' + ', '.join(
        f"{k} {sum(len(cases[i]['units']) for i, r in rows.items() if r[k])}" for k in SAMPLES))
    absent = gaps(rows)
    print(f'Explicit alternative evidence missing for {len(absent)} exclusions '
          f'in {len({i for i, _ in absent})} cases')
    for iri, label in absent:
        print(f"  {cases[iri]['id']} ({rows[iri]['status']}) lacks a linked {label} case")
    return absent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log', type=argparse.FileType('r', encoding='utf-8'), required=True)
    parser.add_argument('--strict', action='store_true',
                        help='Require linked evidence in the export for every exclusion')
    args = parser.parse_args()
    try:
        census = CATALOGUE['audit'](DEFAULT)
        if census['errors']:
            raise ValueError(' | '.join(census['errors']))
        cases = census['cases']
        rows = inventory(cases, read_links(DEFAULT / 'all.rdf'))
        reconcile(rows, args.log.read())
        absent = report(cases, rows)
        if args.strict and absent:
            raise ValueError('Some exclusions lack an explicit alternative')
    except (ET.ParseError, OSError, KeyError, ValueError) as exc:
        print(f'ERROR  {exc}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
