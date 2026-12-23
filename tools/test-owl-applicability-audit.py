#!/usr/bin/env python3
"""Controls for OWL 2 applicability evidence on the pinned export."""
import copy
import io
import json
import runpy
import sys
import unittest
from collections import Counter
from contextlib import redirect_stdout, redirect_stderr
from pathlib import Path
from unittest.mock import patch

audit = runpy.run_path(str(Path(__file__).with_name('owl-applicability-audit.py')))
catalogue = audit['CATALOGUE']
inventory, reconcile = audit['inventory'], audit['reconcile']
direct, rdf = 'DIRECT', 'RDF-BASED'


def observation(row):
    return 'APPLICABILITY ' + json.dumps(row)


class Inventory(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.census = catalogue['audit'](audit['DEFAULT'])
        cls.cases = cls.census['cases']
        cls.links = audit['read_links'](audit['DEFAULT'] / 'all.rdf')
        cls.rows = inventory(cls.cases, cls.links)
        cls.lines = [observation(r) for r in cls.rows.values()]

    def test_pinned(self):
        self.assertEqual(self.census['errors'], [])
        self.assertEqual(len(self.rows), 489)
        self.assertEqual(sum(map(len, self.links.values())), 12)
        labels = Counter((r['direct'], r['rdfBased']) for r in self.rows.values())
        self.assertEqual(labels, {('positive', 'positive'): 475, ('positive', 'negative'): 6,
                                  ('negative', 'positive'): 7, ('negative', 'negative'): 1})
        self.assertEqual({(self.cases[i]['id'], label) for i, label in audit['gaps'](self.rows)},
                         {('RoleChainViolationLumen', direct), ('RoleChainViolationLumen', rdf),
                          ('WebOnt-I4.6-003', direct)})
        pairs = Counter((r['status'], self.rows[t]['status']) for r in self.rows.values()
                        for t in r['alternatives'] if r['direct'] == 'positive')
        self.assertEqual(pairs, {('Approved', 'Proposed'): 4, ('Proposed', 'Proposed'): 2})

    def test_mixed_log(self):
        reconcile(self.rows, '\n'.join(['other harness output', *reversed(self.lines)]))

    def test_probe_subsets(self):
        for k in audit['SAMPLES']:
            i, row = next((i, r) for i, r in enumerate(self.rows.values()) if r[k])
            for wrong in (False, 1):
                lines = self.lines.copy()
                lines[i] = observation(dict(row, **{k: wrong}))
                with self.assertRaises(ValueError):
                    reconcile(self.rows, '\n'.join(lines))

    def test_direct_only_does_not_enter_rdf_sample(self):
        rows = [r for r in self.rows.values() if r['status'] == 'Approved' and r['rdfBased'] == 'negative']
        self.assertEqual(len(rows), 4)
        self.assertTrue(all(not r['rdfSample'] and not r['rlSample'] for r in rows))

    def test_missing_and_repeated_cases(self):
        for bad in [[], self.lines[1:], [*self.lines, self.lines[0]],
                    self.lines[1:] + self.lines[1:2]]:
            with self.subTest(count=len(bad)), self.assertRaises(ValueError):
                reconcile(self.rows, '\n'.join(bad))

    def test_protocol(self):
        row = next(iter(self.rows.values()))
        bad = ['APPLICABILITY', 'APPLICABILITY [', 'APPLICABILITY []', 'APPLICABILITY {}',
               'APPLICABILITY {"iri":"dup",' + json.dumps(row)[1:],
               observation(dict(row, extra=True)), ' ' + observation(row),
               observation({k: v for k, v in row.items() if k != 'suppliedDirect'})]
        for line in bad:
            with self.subTest(line=line), self.assertRaises(ValueError):
                reconcile(self.rows, '\n'.join([line, *self.lines[1:]]))

    def test_changed_observation(self):
        index, row = next((n, r) for n, r in enumerate(self.rows.values())
                          if r['alternatives'] and r['status'] == 'Approved')
        self.assertEqual((row['direct'], row['rdfBased']), ('positive', 'negative'))
        self.assertIs(row['suppliedDirect'], False)
        self.assertIs(row['suppliedRdfBased'], True)
        for field, value in [('status', 'Extracredit'), ('iri', self.cases[row['iri']]['id']),
                             ('direct', 'conflict'), ('direct', 'negative'), ('rdfBased', 'missing'),
                             ('suppliedDirect', 0), ('suppliedRdfBased', 1),
                             ('suppliedDirect', True), ('suppliedRdfBased', False),
                             ('alternatives', []), ('alternatives', [row['iri']]),
                             ('alternatives', ['urn:unknown']), ('alternatives', [None]),
                             ('alternatives', row['alternatives'] * 2),
                             ('alternatives', row['alternatives'][0])]:
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                lines = self.lines.copy()
                lines[index] = observation(dict(row, **{field: value}))
                reconcile(self.rows, '\n'.join(lines))

    def test_cli(self):
        for strict in [False, True]:
            args = ['audit', '--log', '-'] + (['--strict'] if strict else [])
            out, err = io.StringIO(), io.StringIO()
            with patch.object(sys, 'argv', args), patch.object(sys, 'stdin', io.StringIO(
                    '\n'.join(self.lines))), patch.dict(catalogue, audit=lambda _: self.census), \
                    redirect_stdout(out), redirect_stderr(err):
                self.assertEqual(audit['main'](), int(strict))
            self.assertIn('Approved 350, Extracredit 31, WG-approved 381', out.getvalue())
            self.assertIn('Approved 500, Extracredit 31, WG-approved 531', out.getvalue())
            self.assertEqual('ERROR' in err.getvalue(), strict)


class Relation(unittest.TestCase):
    def setUp(self):
        self.cases = {
            'urn:a': dict(status=[], semantics=[direct], negative={'semantics': [rdf]}),
            'urn:b': dict(status=['Rejected'], semantics=[rdf], negative={'semantics': [direct]}),
            'urn:c': dict(status=['Extracredit'], semantics=[rdf, direct], negative={})}
        self.links = {'urn:a': {'urn:b'}, 'urn:b': set(), 'urn:c': set()}

    def test_symmetric_closure(self):
        rows = inventory(self.cases, self.links)
        self.assertEqual(rows['urn:b']['alternatives'], [])
        self.assertTrue(rows['urn:b']['suppliedDirect'])
        self.assertTrue(rows['urn:a']['suppliedRdfBased'])
        self.assertEqual(rows['urn:a']['status'], 'other')
        self.assertEqual(audit['gaps'](rows), [])

    def test_supplied_does_not_depend_on_source_polarity(self):
        self.links['urn:a'] = {'urn:c'}
        rows = inventory(self.cases, self.links)
        self.assertTrue(rows['urn:a']['suppliedDirect'])
        self.assertTrue(rows['urn:a']['suppliedRdfBased'])
        self.assertTrue(rows['urn:c']['suppliedDirect'])
        self.assertFalse(rows['urn:c']['suppliedRdfBased'])
        self.assertEqual(audit['gaps'](rows), [('urn:b', direct)])

    def test_missing_is_neither_polarity(self):
        self.cases['urn:b']['semantics'] = []
        rows = inventory(self.cases, self.links)
        self.assertEqual(rows['urn:b']['rdfBased'], 'missing')
        self.assertEqual(audit['gaps'](rows), [('urn:a', rdf)])

    def test_incoming_and_outgoing(self):
        for source, target in [('urn:c', 'urn:b'), ('urn:b', 'urn:c'), ('urn:a', 'urn:c')]:
            links = copy.deepcopy(self.links)
            links[source].add(target)
            with self.subTest(source=source, target=target), self.assertRaisesRegex(
                    ValueError, 'Nonfunctional'):
                inventory(self.cases, links)

    def test_unknown_target(self):
        self.links['urn:b'].add('urn:unknown')
        with self.assertRaisesRegex(ValueError, 'Unknown alternative'):
            inventory(self.cases, self.links)

    def test_shared_negative(self):
        self.cases['urn:b'] = self.cases['urn:a']
        with self.assertRaisesRegex(ValueError, 'Shared negative'):
            inventory(self.cases, self.links)

    def test_conflict(self):
        self.cases['urn:a']['semantics'].append(rdf)
        with self.assertRaisesRegex(ValueError, 'Conflicting'):
            inventory(self.cases, self.links)


if __name__ == '__main__':
    unittest.main()
