#!/usr/bin/env python3
"""Negative controls for the OWL catalogue audit. Requires a built l4owl-probe."""
import json
import runpy
import subprocess
import unittest
from pathlib import Path

gate = runpy.run_path(str(Path(__file__).with_name('check-owl-compatibility.py')))
audit = gate['INVENTORY']


class StructuralCatalogue(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.census = audit['audit'](audit['DEFAULT'])
        cls.lines = []
        for iri, case in cls.census['cases'].items():
            if ('FUNCTIONAL' in case['normativeSyntax'] and 'DIRECT' in case['semantics']
                    and 'DL' in case['species']):
                for task in case['units']:
                    label = str(task in ('ConsistencyTest', 'PositiveEntailmentTest')).lower()
                    cls.lines.append(f'STRUCTURAL {iri} {task} '
                                     'L4Factoidal.OWL.StructuralCheck.Evidence.unknown '
                                     f'expected={label}')
        cls.summary = 'OWL structural examples 0/103, 103 unknown, 0 wrong'

    def errors(self, lines):
        report = audit['reconcile_structural'](self.census, '\n'.join(lines))
        return '\n'.join(report['errors'])

    def test_enumeration(self):
        self.assertEqual(self.errors([*reversed(self.lines), self.summary]), '')
        repeated = self.errors([self.lines[1], *self.lines[1:], self.summary])
        self.assertIn('duplicate structural unit', repeated)
        self.assertIn('Missing structural unit', repeated)
        self.assertIn('summary', self.errors(self.lines))
        self.assertIn('Malformed', self.errors([*self.lines, 'STRUCTURAL', self.summary]))

    def test_datatype_evidence_requires_the_correct_client(self):
        lines = self.lines.copy()
        i = next(i for i, line in enumerate(lines) if ' InconsistencyTest ' in line)
        lines[i] = lines[i].replace('StructuralCheck.Evidence.unknown',
                                    'DatatypeCheck.Evidence.numericClash')
        summary = 'OWL structural examples 1/103, 102 unknown, 0 wrong'
        report = audit['reconcile_structural'](self.census, '\n'.join([*lines, summary]))
        self.assertEqual(report['errors'], [])
        self.assertEqual(report['correctByRequiredMap'], {'real-family': 1})
        self.assertEqual(report['units'][i]['requiredMap'], 'real-family')
        for forged in ('StructuralCheck.Evidence.numericClash', 'DatatypeCheck.Evidence.clash',
                       'DatatypeCheck.Evidence.numericModel', 'DatatypeCheck.Evidence.booleanClash'):
            with self.subTest(forged=forged):
                altered = lines.copy()
                altered[i] = altered[i].replace('DatatypeCheck.Evidence.numericClash', forged)
                self.assertIn('Wrong structural evidence', self.errors([*altered, summary]))

    def test_time_evidence_is_polarity_specific(self):
        lines = self.lines.copy()
        for task, kind in [('ConsistencyTest', 'Model'), ('InconsistencyTest', 'Clash')]:
            i = next(i for i, line in enumerate(lines) if f' {task} ' in line)
            lines[i] = lines[i].replace('StructuralCheck.Evidence.unknown',
                                        'DatatypeCheck.Evidence.time' + kind)
        summary = 'OWL structural examples 2/103, 101 unknown, 0 wrong'
        report = audit['reconcile_structural'](self.census, '\n'.join([*lines, summary]))
        self.assertEqual(report['errors'], [])
        self.assertEqual(report['correctByRequiredMap'], {'time-instants': 2})
        lines[i] = lines[i].replace('timeClash', 'timeModel')
        self.assertIn('evidence', self.errors([*lines, summary]))

    def test_pattern_requires_its_own_facet_laws(self):
        lines = self.lines.copy()
        i = next(i for i, line in enumerate(lines) if ' InconsistencyTest ' in line)
        lines[i] = lines[i].replace('StructuralCheck.Evidence.unknown',
                                    'DatatypeCheck.Evidence.patternClash')
        summary = 'OWL structural examples 1/103, 102 unknown, 0 wrong'
        report = audit['reconcile_structural'](self.census, '\n'.join([*lines, summary]))
        self.assertEqual(report['errors'], [])
        self.assertEqual(report['correctByRequiredMap'], {'finite-pattern': 1})
        for forged in ('StructuralCheck.Evidence.patternClash', 'DatatypeCheck.Evidence.patternModel'):
            altered = lines.copy()
            altered[i] = altered[i].replace('DatatypeCheck.Evidence.patternClash', forged)
            self.assertIn('evidence', self.errors([*altered, summary]))

    def test_floating_rule_is_visible(self):
        lines = self.lines.copy()
        i = next(i for i, line in enumerate(lines) if ' InconsistencyTest ' in line)
        lines[i] = lines[i].replace('StructuralCheck.Evidence.unknown',
                                    'DatatypeCheck.Evidence.floatingClash')
        summary = 'OWL structural examples 1/103, 102 unknown, 0 wrong'
        report = audit['reconcile_structural'](self.census, '\n'.join([*lines, summary]))
        self.assertEqual(report['errors'], [])
        self.assertEqual(report['correctByRequiredMap'], {'reference-floating': 1})
        self.assertEqual(report['units'][i]['requiredMap'], 'reference-floating')
        lines[i] = lines[i].replace('DatatypeCheck', 'StructuralCheck')
        self.assertIn('Wrong structural evidence', self.errors([*lines, summary]))

    def test_wrong_evidence(self):
        lines = self.lines.copy()
        i = next(i for i, line in enumerate(lines) if ' NegativeEntailmentTest ' in line)
        lines[i] = lines[i].replace('unknown', 'consequence').replace('false', 'true')
        errors = self.errors([*lines, self.summary])
        self.assertIn('polarity', errors)
        self.assertIn('Wrong structural evidence', errors)


class CheckedCatalogue(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.census = audit['audit'](audit['DEFAULT'])
        r = subprocess.run([gate['PROBE'], *gate['JOBS']['checked']], cwd=gate['LEAN'],
                           capture_output=True, text=True)
        if r.returncode not in (0, 1):
            raise RuntimeError(r.stderr)
        cls.lines = r.stdout.splitlines()
        cls.rows = [(i, json.loads(line.removeprefix('CHECKED-UNIT ')))
                    for i, line in enumerate(cls.lines) if line.startswith('CHECKED-UNIT ')]

    def score(self, lines):
        return audit['reconcile_checked'](self.census, '\n'.join(lines))

    def modify(self, i, row):
        lines = self.lines.copy()
        lines[i] = 'CHECKED-UNIT ' + json.dumps(row)
        return self.score(lines)

    def test_order(self):
        self.assertEqual(self.score(self.lines)['errors'], [])
        self.assertEqual(self.score(reversed(self.lines))['errors'], [])

    def test_duplicate_cannot_replace_missing(self):
        (i, _), (_, second) = self.rows[:2]
        errors = '\n'.join(self.modify(i, second)['errors'])
        self.assertIn('Duplicate checked unit', errors)
        self.assertIn('Missing checked unit', errors)

    def test_malformed_metadata_and_invalid_fields(self):
        i, first = self.rows[0]
        for key, value in dict(id='wrong', profiles=['DL'], status='invalid', iri='urn:bad',
                               catalogue='syntax-dl.rdf', expected=1, answer=1).items():
            with self.subTest(key=key):
                self.assertTrue(self.modify(i, {**first, key: value})['errors'])
        for extra in ['CHECKED-UNIT {invalid', 'CHECKED-UNIT {"id":"a","id":"b"}']:
            self.assertTrue(self.score(self.lines + [extra])['errors'])

    def test_polarity_is_independent_of_the_result(self):
        for task in audit['TYPES'].values():
            with self.subTest(task=task):
                i, row = next(pair for pair in self.rows if pair[1]['type'] == task)
                opposite = not row['expected']
                bad = self.modify(i, dict(row, expected=opposite, answer=str(opposite).lower()))
                self.assertEqual(bad['byType'][task]['wrong'], 1)
                self.assertIn('polarity', '\n'.join(bad['errors']))
                self.assertIn('Wrong checked answer', '\n'.join(bad['errors']))
                error = self.modify(i, dict(row, answer='error'))
                self.assertEqual(error['all']['error'], 1)
                self.assertEqual(error['all']['total'], len(self.rows))

    def test_summaries(self):
        for summary in (s for s in self.lines if s.startswith('CHECKED DIRECT DL')):
            self.assertTrue(self.score(self.lines + [summary])['errors'])
            self.assertTrue(self.score([s for s in self.lines if s != summary])['errors'])


if __name__ == '__main__':
    unittest.main()
