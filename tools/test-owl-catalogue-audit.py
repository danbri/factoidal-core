#!/usr/bin/env python3
"""Negative controls for the OWL catalogue audit. Requires a built l4owl-probe."""
import json
import runpy
import subprocess
import unittest
from pathlib import Path

gate = runpy.run_path(str(Path(__file__).with_name('check-owl-compatibility.py')))
audit = gate['INVENTORY']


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
