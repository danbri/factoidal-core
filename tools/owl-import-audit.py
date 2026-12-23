#!/usr/bin/env python3
"""Compare three explicit premise selections for the OWL RDF-Based tests.

Lean establishes the semantic answers. This audit counts them once per
catalogue task, only where the single-document evidence left a gap.
"""
import csv
import runpy
import sys
from pathlib import Path

BASE = runpy.run_path(str(Path(__file__).with_name('owl-plain-audit.py')))
RESULTS = BASE['RESULTS']
MODES = ('rootOnly', 'withSupport', 'selected')
EXPECTED = {'ConsistencyTest': 'consistent', 'PositiveEntailmentTest': 'entailment',
            'NegativeEntailmentTest': 'non-entailment'}


def inventory():
    census, imports = BASE['inventory']()
    joint = BASE['JOINT'].read_text(encoding='utf-8')
    verified = BASE['reconcile'](census, imports, BASE['PLAIN'].read_text(encoding='utf-8'),
                                 BASE['RULES'].read_text(encoding='utf-8'), joint)
    if census['errors'] or verified['errors']:
        raise ValueError(' | '.join(census['errors'] + verified['errors']))
    return verified['documents'], excluded_tasks(imports, joint)


def excluded_tasks(imports, joint):
    exclusions = {}
    for unit in csv.DictReader(joint.splitlines(), delimiter='\t'):
        if unit['evidence'] != 'import context':
            continue
        if unit['iri'] not in imports or unit['outcome'] != 'unknown':
            raise ValueError('Import comparison overlaps main evidence')
        exclusions[unit['iri'], unit['type']] = unit['id'], unit['status']
    return exclusions


def read(text, columns, expected):
    rows = csv.DictReader(text.splitlines(), delimiter='\t')
    if rows.fieldnames != ['id', 'type', 'status', *columns, 'iri']:
        raise ValueError('Unexpected import table header')
    result = {}
    for row in rows:
        key = row['iri'], row['type']
        if None in row or key in result or expected.get(key) != (row['id'], row['status']):
            raise ValueError(f'Unexpected, duplicate or mislabelled import task {key}')
        result[key] = {mode: row[mode] for mode in columns}
    if result.keys() != expected.keys():
        raise ValueError('Missing import tasks')
    return result


def validated_rows(exclusions, first, chains):
    """Check identities, non-overlap and model witnesses before any slice or tally."""
    rows = read(first, MODES[:2], exclusions)
    proposed = {k: v for k, v in exclusions.items() if v[1] == 'Proposed'}
    extra = read(chains, MODES, proposed)
    for key, row in rows.items():
        if key in extra:
            if set(row.values()) != {'unknown'}:
                raise ValueError('Overlapping comparisons')
            rows[key] = extra[key]
        else:
            # selected11 proves equality with the supplied pair for the
            # sole example answered by the first comparison.
            if exclusions[key][0] != 'WebOnt-imports-011' and set(row.values()) != {'unknown'}:
                raise ValueError('No selection proof for this task')
            row['selected'] = row['withSupport']

    for (iri, task), row in rows.items():
        if set(row.values()) == {'unknown'}:
            continue
        if task not in EXPECTED or rows.get((iri, 'ConsistencyTest')) != dict.fromkeys(MODES, 'consistent'):
            raise ValueError(f'Missing consistency witness for {iri}')
        for verdict in row.values():
            choices = {'consistent'} if task == 'ConsistencyTest' else {'entailment', 'non-entailment'}
            if verdict not in choices:
                raise ValueError(f'Invalid import verdict for {iri}')
    return rows


def reconcile(documents, exclusions, first, chains):
    rows = validated_rows(exclusions, first, chains)
    counts = {mode: {group: dict(covered=d['covered'], disagreements=d['disagreements'],
                                 unknown=d['unknown']) for group, d in documents.items()}
              for mode in MODES}
    for (iri, task), row in rows.items():
        for mode, verdict in row.items():
            if verdict == 'unknown':
                continue
            for group, count in counts[mode].items():
                if group == 'approved' and exclusions[iri, task][1] != 'Approved':
                    continue
                count['unknown'] -= 1
                count['covered' if verdict == EXPECTED[task] else 'disagreements'] += 1
    return counts


def main():
    counts = reconcile(*inventory(), (RESULTS / 'owl-rdf-imports.tsv').read_text(encoding='utf-8'),
                       (RESULTS / 'owl-rdf-import-chains.tsv').read_text(encoding='utf-8'))
    for mode, groups in counts.items():
        for group, count in groups.items():
            print(f"{mode} {group}  {count['covered']} matches, "
                  f"{count['disagreements']} disagreements, {count['unknown']} unknown")


if __name__ == '__main__':
    try:
        main()
    except (OSError, KeyError, ValueError) as exc:
        sys.exit(str(exc))
