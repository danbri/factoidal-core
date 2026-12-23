#!/usr/bin/env python3
"""Count RDF-Based inconsistency proofs from OWL 2 Mapping to RDF Graphs §2.

Lean proves contradictions for the mapped graphs given the parsed
structural inputs. The audit checks the task inventory and labels.
It keeps the original graph replay, exact documents and supplied imports
separate from the additional evidence.
Repeating a reserved prefix can require a tolerant Functional Syntax reader.
The printed RDF-Based Table 5.7 can yield contradictions even on expected
consistency tasks. Report those as disagreements, or withhold that evidence
with --omit-forward-facets. This option changes only the forward replay.
"""
import argparse
import json
import runpy
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

IMPORTS = runpy.run_path(str(Path(__file__).with_name('owl-import-audit.py')))
PLAIN = IMPORTS['BASE']
TABLE = PLAIN['RESULTS'] / 'owl-rdf-forward.tsv'
PREFIX_MODES = ('strict', 'tolerant')
EXPECTED = {'ConsistencyTest': 'consistent', 'InconsistencyTest': 'inconsistent'}
FACETS = 'printed Table 5.7'
CLASHES = ('functional values', 'range conflict', 'incompatible fillers', 'excluded class',
           'enumeration outside range', 'enumeration with negative assertion', 'excluded intersection', FACETS)


def inventory():
    census, imports = PLAIN['inventory']()
    inputs = {k: PLAIN[k.upper()].read_text(encoding='utf-8') for k in ('plain', 'rules', 'joint')}
    first, chains = [(PLAIN['RESULTS'] / f'owl-rdf-{stem}.tsv').read_text(encoding='utf-8')
                     for stem in ('imports', 'import-chains')]
    return dict(census=census, imports=imports, first=first, chains=chains, **inputs)


def validated_rows(census, imports, table):
    """Check the whole reader exclusion before taking any profile slice."""
    if census['errors']:
        raise ValueError(' | '.join(census['errors']))
    expected = {}
    for iri, case in census['cases'].items():
        if 'RDF-BASED' not in case['semantics'] or 'RDFXML' in case['normativeSyntax'] or not case['units']:
            continue
        if iri in imports:
            raise ValueError(f'Forward mapping requires a premise without imports for {iri}')
        # The catalogue audit checks one original fsPremiseOntology and
        # each required target before recording their header diagnostics.
        headers = case.get('fsHeaders', [])
        goals = {'PositiveEntailmentTest', 'NegativeEntailmentTest'}.intersection(case['units'])
        if (case['normativeSyntax'] != ['FUNCTIONAL'] or len(headers) != 1 + len(goals)
                or set(headers) - {'strict', 'tolerant'}):
            raise ValueError(f'Expected normative Functional Syntax documents for {iri}')
        for task in case['units']:
            expected[iri, task] = case

    lines = table.splitlines()
    if not lines or lines[0] != PLAIN['HEADER']:
        raise ValueError('Missing or malformed forward mapping header')
    rows = {}
    for n, line in enumerate(lines[1:], 2):
        fields = line.split('\t')
        if len(fields) != 6:
            raise ValueError(f'Malformed forward mapping row {n}')
        ident, task, status, outcome, evidence, iri = fields
        key = iri, task
        if key not in expected or key in rows:
            raise ValueError(f'Unexpected or duplicate forward mapping task {key}')
        case = expected[key]
        if ident != case['id'] or [status] != (case['status'] or ['other']):
            raise ValueError(f'Wrong forward mapping metadata for {key}')
        clash = task in EXPECTED and outcome == 'inconsistent' and evidence in CLASHES
        if not clash and (outcome, evidence) != ('unknown', 'no proof'):
            raise ValueError(f'Invalid forward mapping outcome or evidence for {key}')
        rows[key] = dict(id=ident, type=task, status=status, outcome=outcome, evidence=evidence,
                         prefix=case['fsHeaders'][0])
    if rows.keys() != expected.keys():
        raise ValueError(f'Missing forward mapping tasks {sorted(expected.keys() - rows.keys())}')
    return rows


def verdict(row, prefix_mode, *, omit_forward_facets=False):
    """Apply the reader and evidence policies before comparing with the catalogue."""
    if prefix_mode not in PREFIX_MODES:
        raise ValueError(f'Unknown prefix mode {prefix_mode}')
    if (row['outcome'] == 'unknown' or (prefix_mode == 'strict' and row['prefix'] != 'strict')
            or (omit_forward_facets and row['evidence'] == FACETS)):
        return 'unknown'
    return 'match' if row['outcome'] == EXPECTED[row['type']] else 'disagreement'


def reconcile(census, imports, table, plain, rules, joint, first, chains, *, prefix_mode='strict',
              omit_forward_facets=False):
    # Both projected readers must record "no normative RDF/XML" and
    # unknown on precisely these tasks. The exact reader checks the same
    # exclusion on positive tests. Imported premises cannot enter this set.
    base = PLAIN['reconcile'](census, imports, plain, rules, joint)
    if base['errors']:
        raise ValueError(' | '.join(base['errors']))
    documents = base['documents']
    exclusions = IMPORTS['excluded_tasks'](imports, joint)
    selected = IMPORTS['reconcile'](documents, exclusions, first, chains)['selected']
    rows = validated_rows(census, imports, table)
    report = {}
    for group, doc in documents.items():
        subset = [r for r in rows.values() if group == 'all' or r['status'] == 'Approved']
        proved = [r for r in subset if r['outcome'] == 'inconsistent']
        strict = sum(r['prefix'] == 'strict' for r in proved)
        used = [(r, verdict(r, prefix_mode, omit_forward_facets=omit_forward_facets)) for r in subset]
        counted = [(r, v) for r, v in used if v != 'unknown']
        matches = sum(v == 'match' for _, v in counted)
        disagreements = len(counted) - matches
        previous = selected[group]
        report[group] = dict(prefixMode=prefix_mode, omitForwardFacets=omit_forward_facets,
                             forwardTasks=len(subset), proved=len(proved), strictPrefixes=strict,
                             facetProofs=sum(r['evidence'] == FACETS for r in proved),
                             facetCounted=sum(r['evidence'] == FACETS for r, _ in counted),
                             counted=len(counted), forwardMatches=matches, forwardDisagreements=disagreements,
                             total=doc['total'], projected=doc['projected'], withExact=doc['covered'],
                             withSelected=previous['covered'], covered=previous['covered'] + matches,
                             disagreements=previous['disagreements'] + disagreements, unpaired=doc['unpaired'],
                             unknown=previous['unknown'] - len(counted))
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table', type=Path, default=TABLE)
    parser.add_argument('--prefix-mode', choices=PREFIX_MODES, default='strict',
                        help='Count only strict headers by default. Tolerant also admits coherent repetitions.')
    parser.add_argument('--omit-forward-facets', action='store_true',
                        help='Withhold forward proofs relying on the printed Table 5.7')
    parser.add_argument('--json', action='store_true')
    parser.add_argument('--strict', action='store_true', help='Require coverage of every RDF-Based task')
    args = parser.parse_args()
    try:
        report = reconcile(**inventory(), table=args.table.read_text(encoding='utf-8'),
                           prefix_mode=args.prefix_mode, omit_forward_facets=args.omit_forward_facets)
    except (ET.ParseError, OSError, KeyError, ValueError) as exc:
        print(f'ERROR  {exc}', file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        for group, r in report.items():
            print(f"Functional Syntax only, {group}  {r['proved']}/{r['forwardTasks']} proved with "
                  f"tolerant prefixes, {r['strictPrefixes']} with strict prefixes, "
                  f"{r['counted']} counted in {r['prefixMode']} mode "
                  f"({r['forwardMatches']} matches, {r['forwardDisagreements']} disagreements)")
            policy = 'withheld' if args.omit_forward_facets else 'enabled'
            print(f"  Forward Table 5.7 {policy}, {r['facetCounted']}/{r['facetProofs']} proofs counted")
            print(f"RDF-Based {group}  {r['projected']} projected, {r['withExact']} with exact RDF/XML, "
                  f"{r['withSelected']} with selected imports, {r['covered']}/{r['total']} with forward mapping, "
                  f"{r['disagreements']} disagreements, {r['unpaired']} unpaired, {r['unknown']} unknown")
    return int(args.strict and report['all']['covered'] != report['all']['total'])


if __name__ == '__main__':
    sys.exit(main())
