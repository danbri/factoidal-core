#!/usr/bin/env python3
"""Audit the OWL 2 checked structural Direct replay against the pinned catalogue.

Check the consistency conditions of Conformance §3.1.2 using separate
model evidence on each normative form (§3.2.3). Both grammar policies
use the same joint datatype map. Universal answers hold for arbitrary
external parameters. Fragment answers assume the supplied grammar laws.
This audit checks the inventory, labels, prefix policy and scoring.
It cannot certify the readers or the grammar laws.

Use --strict to require every form of every task in each selected mode.
"""
import argparse
import json
import runpy
import sys
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
CATALOGUE = runpy.run_path(str(HERE / 'owl-catalogue-audit.py'))
TABLE = HERE.parent / 'docs/test-results/owl-checked-structural.tsv'
HEADER = 'id\ttype\tsyntax\tstatus\tprefix\tuniversal\tmodelUniversal\tfragments\tmodelFragments\tiri'
POLICIES = ('universal', 'fragments')
PREFIX_MODES = ('strict', 'tolerant')
HEADERS = (*PREFIX_MODES, 'invalid')
ENTAILMENTS = ('PositiveEntailmentTest', 'NegativeEntailmentTest')
EXPECTED = {'ConsistencyTest': 'true', 'InconsistencyTest': 'false',
            'PositiveEntailmentTest': 'true', 'NegativeEntailmentTest': 'false'}
ANSWERS = ('true', 'false', 'unknown')
PRIORITY = ('disagreements', 'unpaired', 'unknown', 'matches')


def inventory(census):
    """One entry per required (case IRI, reasoning task, normative form)."""
    if census['errors']:
        raise ValueError(' | '.join(census['errors']))
    required = {}
    for iri, case in census['cases'].items():
        if 'DIRECT' not in case['semantics'] or 'DL' not in case['species'] or not case['units']:
            continue
        syntaxes = case['normativeSyntax']
        if not syntaxes or set(syntaxes) - {'FUNCTIONAL', 'RDFXML'}:
            raise ValueError(f'Unsupported normative syntax for {iri}')
        if 'FUNCTIONAL' in syntaxes:
            # The catalogue audit reads Premise, Conclusion, NonConclusion
            # in that order. Each task needs only its own goal, if any.
            goals = [task for task in ENTAILMENTS if task in case['units']]
            headers = case.get('fsHeaders', [])
            if len(headers) != 1 + len(goals) or set(headers) - set(HEADERS):
                raise ValueError(f'Invalid Functional Syntax header inventory for {iri}')
            premise = headers[0]
            targets = dict(zip(goals, headers[1:]))
        status, = case['status'] or ['other']
        for task in case['units']:
            for syntax in syntaxes:
                prefix = 'n/a'
                if syntax == 'FUNCTIONAL':
                    prefix = max(premise, targets.get(task, premise), key=HEADERS.index)
                required[iri, task, syntax] = case['id'], status, prefix
    if Counter(k[2] for k in required) != {'RDFXML': 385, 'FUNCTIONAL': 103}:
        raise ValueError('Direct DL normative form inventory changed')
    return required


def validated_rows(required, table):
    """Validate both answer streams even if only one is selected for scoring."""
    lines = table.splitlines()
    if not lines or lines[0] != HEADER:
        raise ValueError('Missing or malformed structural replay header')
    rows = {}
    for n, line in enumerate(lines[1:], 2):
        fields = line.split('\t')
        if len(fields) != 10:
            raise ValueError(f'Malformed structural row {n}')
        ident, task, syntax, status, prefix, direct, model, extra, extra_model, iri = fields
        key = iri, task, syntax
        if key not in required or key in rows:
            raise ValueError(f'Unexpected or duplicate structural row {key}')
        if required[key] != (ident, status, prefix):
            raise ValueError(f'Wrong metadata or prefix for {key}')
        pairs = {'universal': (direct, model), 'fragments': (extra, extra_model)}
        for answer, side in pairs.values():
            needs_model = task in ENTAILMENTS and answer != 'unknown'
            if answer not in ANSWERS or side not in (ANSWERS if needs_model else ('n/a',)):
                raise ValueError(f'Invalid answer or side model for {key}')
            if prefix == 'invalid' and answer != 'unknown':
                raise ValueError(f'Definite answer on an invalid header for {key}')
        # Adding the fragment laws can discharge a missing requirement.
        # It must preserve both definite answers on the same reading.
        if direct != 'unknown' and direct != extra:
            raise ValueError(f'Fragment policy lost or changed the universal answer for {key}')
        if model in ('true', 'false') and model != extra_model:
            raise ValueError(f'Fragment policy lost or changed the universal side model for {key}')
        rows[key] = pairs
    if not rows or rows.keys() != required.keys():
        raise ValueError(f'Missing structural rows {sorted(required.keys() - rows.keys())}')
    return rows


def outcome(task, answer, model):
    # A contrary answer refutes the label. For a matching entailment,
    # the premise (positive) or non-conclusion (negative) needs a model.
    if answer == 'unknown':
        return 'unknown'
    if answer != EXPECTED[task] or model == 'false':
        return 'disagreements'
    if model == 'unknown':
        return 'unpaired'
    return 'matches'


def score(required, rows, policy, prefix_mode, approved):
    tasks, forms = defaultdict(set), defaultdict(Counter)
    for (iri, task, syntax), pairs in rows.items():
        _, status, prefix = required[iri, task, syntax]
        if approved and status != 'Approved':
            continue
        if prefix == 'invalid' or (prefix == 'tolerant' and prefix_mode == 'strict'):
            result = 'unknown'
            forms[syntax]['prefixBlocked'] += 1
        else:
            result = outcome(task, *pairs[policy])
        forms[syntax][result] += 1
        tasks[iri, task].add(result)

    # Every task contributes once. Preserve disagreements when a second
    # reading matched. The any-form count may overlap these disagreements.
    counts = Counter(min(results, key=PRIORITY.index) for results in tasks.values())
    by_syntax = {syntax: dict(total=sum(c[k] for k in PRIORITY),
                              matches=c['matches'], disagreements=c['disagreements'], unpaired=c['unpaired'],
                              unknown=c['unknown'], prefixBlocked=c['prefixBlocked'])
                 for syntax, c in forms.items()}
    return dict(total=len(tasks), every=counts['matches'], any=sum('matches' in r for r in tasks.values()),
                disagreements=counts['disagreements'], unpaired=counts['unpaired'], unknown=counts['unknown'],
                bySyntax=by_syntax)


def reconcile(required, table, *, policy=None, prefix_mode=None):
    rows = validated_rows(required, table)
    if policy is not None and policy not in POLICIES:
        raise ValueError(f'Unknown policy {policy}')
    if prefix_mode is not None and prefix_mode not in PREFIX_MODES:
        raise ValueError(f'Unknown prefix mode {prefix_mode}')
    report = {}
    for mode in POLICIES if policy is None else (policy,):
        report[mode] = {}
        for prefix in PREFIX_MODES if prefix_mode is None else (prefix_mode,):
            report[mode][prefix] = {group: score(required, rows, mode, prefix, group == 'approved')
                                    for group in ('all', 'approved')}
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table', type=Path, default=TABLE)
    parser.add_argument('--policy', choices=POLICIES, help='Select one grammar policy')
    parser.add_argument('--prefix-mode', choices=PREFIX_MODES, help='Select one prefix policy')
    parser.add_argument('--json', action='store_true')
    parser.add_argument('--strict', action='store_true', help='Require every normative form to match')
    args = parser.parse_args()
    try:
        required = inventory(CATALOGUE['audit'](CATALOGUE['DEFAULT']))
        report = reconcile(required, args.table.read_text(encoding='utf-8'),
                           policy=args.policy, prefix_mode=args.prefix_mode)
    except (ET.ParseError, OSError, KeyError, ValueError) as exc:
        print(f'ERROR  {exc}', file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        for policy, modes in report.items():
            for prefix, summary in modes.items():
                for group, r in summary.items():
                    noun = 'disagreement' if r['disagreements'] == 1 else 'disagreements'
                    print(f"Direct DL {policy}, {prefix} prefixes, {group}  "
                          f"{r['every']}/{r['total']} every form, {r['any']} at least one form, "
                          f"{r['disagreements']} {noun}, {r['unpaired']} unpaired, {r['unknown']} unknown")
    return int(args.strict and any(s['all']['every'] != s['all']['total']
                                   for modes in report.values() for s in modes.values()))


if __name__ == '__main__':
    sys.exit(main())
