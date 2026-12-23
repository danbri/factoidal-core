#!/usr/bin/env python3
"""Exercise catalogue identity, the two model obligations and policy selection."""
import csv
import io
import json
import runpy
import sys
import unittest
from collections import Counter
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

audit = runpy.run_path(str(Path(__file__).with_name('owl-structural-audit.py')))
catalogue = audit['CATALOGUE']


def fixture(required, changes=None):
    """An unknown answer for each row unless explicitly supplied by a test."""
    lines = [audit['HEADER']]
    for key, (ident, status, prefix) in required.items():
        iri, task, form = key
        cells = (changes or {}).get(key, ('unknown', 'n/a') * 2)
        lines.append('\t'.join([ident, task, form, status, prefix, *cells, iri]))
    return '\n'.join(lines)


class StructuralAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.census = catalogue['audit'](catalogue['DEFAULT'])
        cls.required = audit['inventory'](cls.census)
        cls.table = fixture(cls.required)

    def key(self, task, form='RDFXML', name=None):
        return next(k for k, (ident, _, _) in self.required.items()
                    if k[1:] == (task, form) and name in (None, ident))

    def report(self, changes=None, **options):
        return audit['reconcile'](self.required, fixture(self.required, changes), **options)

    def test_stored_replay(self):
        table = audit['TABLE'].read_text(encoding='utf-8')
        report = audit['reconcile'](self.required, table)
        # Count each task once, including the model against the label
        # of WebOnt-description-logic-909 under both grammar policies.
        expected = {
            ('universal', 'strict'): (336, 362, 298, 314),
            ('universal', 'tolerant'): (381, 387, 332, 337),
            ('fragments', 'strict'): (339, 365, 301, 317),
            ('fragments', 'tolerant'): (385, 391, 335, 340),
        }
        for (policy, prefix), counts in expected.items():
            groups = report[policy][prefix]
            full, approved = groups['all'], groups['approved']
            with self.subTest(policy=policy, prefix=prefix):
                self.assertEqual((full['every'], full['any'], approved['every'], approved['any']), counts)
                self.assertEqual((full['disagreements'], approved['disagreements']), (1, 0))
                for r in groups.values():
                    self.assertEqual(r['unpaired'], 0)
                    self.assertEqual(r['every'] + r['disagreements'] + r['unknown'], r['total'])
        rows = audit['validated_rows'](self.required, table)
        dissent = self.key('InconsistencyTest', name='WebOnt-description-logic-909')
        self.assertEqual(set(rows[dissent].values()), {('true', 'n/a')})
        extra = {self.required[k][0] for k, row in rows.items() if row['universal'] != row['fragments']}
        self.assertEqual(extra, {'Inconsistent String Pattern with Disjoint Dataproperties',
                                 'WebOnt-miscellaneous-202', 'WebOnt-miscellaneous-203',
                                 'WebOnt-miscellaneous-204'})

    def test_census(self):
        self.assertEqual(Counter(meta[2] for meta in self.required.values()),
                         {'n/a': 385, 'strict': 50, 'tolerant': 52, 'invalid': 1})
        key = self.key('ConsistencyTest', 'FUNCTIONAL', 'New-Feature-DataQCR-001')
        self.assertEqual(self.required[key][2], 'strict')
        self.assertEqual(self.required[key[0], 'PositiveEntailmentTest', key[2]][2], 'tolerant')
        for change in (dict(fsHeaders=['strict']), dict(fsHeaders=['strict', 'other']),
                       dict(normativeSyntax=[]), dict(normativeSyntax=['other'])):
            cases = self.census['cases'].copy()
            cases[key[0]] = dict(cases[key[0]], **change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                audit['inventory'](dict(self.census, cases=cases))
        with self.assertRaisesRegex(ValueError, 'catalogue error'):
            audit['inventory'](dict(self.census, errors=['catalogue error']))

    def test_unknowns_are_counted(self):
        report = self.report()
        self.assertEqual(set(report), {'universal', 'fragments'})
        for policies in report.values():
            self.assertEqual(set(policies), {'strict', 'tolerant'})
            for prefix, groups in policies.items():
                for group, total in [('all', 411), ('approved', 350)]:
                    s = groups[group]
                    self.assertEqual((s['total'], s['unknown'], s['any'], s['every']), (total, total, 0, 0))
                forms = groups['all']['bySyntax']
                self.assertEqual(forms['RDFXML']['total'], 385)
                self.assertEqual(forms['FUNCTIONAL']['prefixBlocked'], 53 if prefix == 'strict' else 1)

    def test_exact_inventory_and_metadata(self):
        header, row, *rest = self.table.splitlines()
        for bad in ('', self.table.replace('status', 'type', 1), '\n'.join([header, *rest]),
                    self.table + '\n' + row, self.table.replace(row, row + '\t'),
                    self.table.replace('Approved', 'Proposed', 1),
                    self.table.replace('functionality-clash', 'unknown-case', 1),
                    self.table.replace('http://owl.semanticweb.org', 'urn:other', 1),
                    self.table.replace('\tstrict\t', '\ttolerant\t', 1),
                    self.table.replace('\tRDFXML\t', '\tFUNCTIONAL\t', 1),
                    self.table.replace('\tConsistencyTest\t', '\tInconsistencyTest\t', 1)):
            with self.subTest(bad=bad[:90]), self.assertRaises(ValueError):
                audit['reconcile'](self.required, bad)
        reordered = '\n'.join([header, *reversed(rest), row])
        self.assertEqual(audit['reconcile'](self.required, reordered), self.report())

    def test_stored_readings_against_family_membership(self):
        # Different replay of the same families. Count each required
        # form once even when both its documents are unavailable.
        path = audit['TABLE']
        rows = audit['validated_rows'](self.required, path.read_text(encoding='utf-8'))
        with path.with_name('owl-direct-membership.tsv').open(encoding='utf-8') as stream:
            membership = {(r['iri'], r['syntax'], r['role']): r['DL']
                          for r in csv.DictReader(stream, delimiter='\t')}
        reasons = Counter()
        goals = dict(zip(audit['ENTAILMENTS'], ('conclusion', 'nonConclusion')))
        for key, pair in rows.items():
            iri, task, form = key
            roles = ['premise'] + ([goals[task]] if task in goals else [])
            states = {membership[iri, form, role] for role in roles}
            self.assertLessEqual(states, {'certified', 'excluded', 'unavailable'})
            reason = ('invalid' if self.required[key][2] == 'invalid' else
                      'unavailable' if 'unavailable' in states else
                      'excluded' if 'excluded' in states else 'answered')
            reasons[reason] += 1
            self.assertEqual(pair['fragments'][0] == 'unknown', reason != 'answered', key)
        self.assertEqual(reasons, dict(invalid=1, unavailable=20, excluded=8, answered=459))

    def test_answer_shape_and_policy_conflicts(self):
        one = self.key('ConsistencyTest')
        two = self.key('NegativeEntailmentTest')
        invalid = self.key('ConsistencyTest', 'FUNCTIONAL', 'FS2RDF-no-builtin-prefixes-ar')
        for key, cells in [(one, ('yes', 'n/a') * 2), (one, ('true', 'unknown') * 2),
                           (two, ('unknown', 'true') * 2), (two, ('false', 'n/a') * 2),
                           (two, ('false', 'true', 'false', 'false')),
                           (one, ('true', 'n/a', 'false', 'n/a')),
                           (invalid, ('unknown', 'n/a', 'true', 'n/a'))]:
            with self.subTest(cells=cells), self.assertRaises(ValueError):
                self.report({key: cells}, policy='universal', prefix_mode='strict')

    def test_fragments_preserve_definite_evidence(self):
        key = self.key('PositiveEntailmentTest')
        for value in ('true', 'false'):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, 'universal answer'):
                self.report({key: (value, 'true', 'unknown', 'n/a')})
            with self.subTest(model=value), self.assertRaisesRegex(ValueError, 'universal side model'):
                self.report({key: ('true', value, 'true', 'unknown')})
        groups = self.report({key: ('true', 'unknown', 'true', 'true')})
        self.assertEqual(groups['universal']['strict']['all']['unpaired'], 1)
        self.assertEqual(groups['fragments']['strict']['all']['any'], 1)

    def test_model_evidence_on_both_polarities(self):
        for task, expected in [('PositiveEntailmentTest', 'true'), ('NegativeEntailmentTest', 'false')]:
            key = self.key(task)
            for side, field in [('unknown', 'unpaired'), ('true', 'any'), ('false', 'disagreements')]:
                with self.subTest(task=task, side=side):
                    summary = self.report({key: (expected, side) * 2})['universal']['strict']['all']
                    self.assertEqual(summary[field], 1)
                    if side != 'true':
                        self.assertEqual(summary['any'], 0)
            contrary = 'true' if expected == 'false' else 'false'
            summary = self.report({key: (contrary, 'unknown') * 2})['universal']['strict']['all']
            self.assertEqual(summary['disagreements'], 1)

    def test_consistency_polarities_and_status(self):
        for task, answer in [('ConsistencyTest', 'true'), ('InconsistencyTest', 'false')]:
            key = next(k for k, (_, status, _) in self.required.items()
                       if k[1:] == (task, 'RDFXML') and status != 'Approved')
            groups = self.report({key: (answer, 'n/a') * 2})['universal']['strict']
            self.assertEqual(groups['all']['any'], 1)
            self.assertEqual(groups['approved']['any'], 0)
            contrary = 'true' if answer == 'false' else 'false'
            groups = self.report({key: (contrary, 'n/a') * 2})['universal']['strict']
            self.assertEqual(groups['all']['disagreements'], 1)

    def test_each_form_and_header_independently(self):
        key = self.key('PositiveEntailmentTest', 'FUNCTIONAL', 'New-Feature-DataQCR-001')
        rdf = (*key[:2], 'RDFXML')
        results = {key: ('unknown', 'n/a', 'true', 'true'), rdf: ('true', 'true') * 2}
        replay = self.report(results)
        for mode, summaries in replay.items():
            for prefix, groups in summaries.items():
                for r in groups.values():
                    self.assertEqual(r['any'], 1)
                    self.assertEqual(r['every'], int(mode == 'fragments' and prefix == 'tolerant'))
                    self.assertEqual(r['every'] + r['unknown'], r['total'])
        results[key] = ('false', 'true') * 2
        r = self.report(results)['universal']['tolerant']['all']
        self.assertEqual((r['any'], r['every'], r['disagreements']), (1, 0, 1))

    def test_selected_strict_gate(self):
        # Simulate a complete fragment run with one non-strict prefix.
        name = 'functionality-clash'
        cases = {iri: dict(c, fsHeaders=['tolerant' if c['id'] == name else 'strict'] *
                           len(c.get('fsHeaders', []))) for iri, c in self.census['cases'].items()}
        census = dict(self.census, cases=cases)
        data = {k: ('unknown', 'n/a', audit['EXPECTED'][k[1]],
                    'true' if k[1] in audit['ENTAILMENTS'] else 'n/a') for k in self.required}
        table = fixture(audit['inventory'](census), data)
        for policy in (None, 'universal', 'fragments'):
            for prefix in (None, 'strict', 'tolerant'):
                args = ['audit', '--json', '--strict']
                if prefix:
                    args.extend(['--prefix-mode', prefix])
                if policy:
                    args.extend(['--policy', policy])
                output = io.StringIO()
                with patch.dict(catalogue, audit=lambda _: census), patch.object(sys, 'argv', args), \
                        patch.object(Path, 'read_text', return_value=table), redirect_stdout(output):
                    code = audit['main']()
                self.assertEqual(code, int(policy != 'fragments' or prefix != 'tolerant'))
                report = json.loads(output.getvalue())
                self.assertEqual(set(report), {policy} if policy else {'universal', 'fragments'})
                for modes in report.values():
                    self.assertEqual(set(modes), {prefix} if prefix else {'strict', 'tolerant'})


if __name__ == '__main__':
    unittest.main()
