#!/usr/bin/env python3
"""Synthetic mixed-log controls on the actual OWL 2 family catalogue."""
import json
import runpy
import unittest
import xml.etree.ElementTree as ET
from pathlib import Path

family = runpy.run_path(str(Path(__file__).with_name('owl-family-audit.py')))
catalogue = family['CATALOGUE']
default = catalogue['DEFAULT']
R, O, T = (family[k] for k in ('R', 'O', 'T'))
IMPORT = 'WebOnt-imports-011'
PLAIN = 'bnode2somevaluesfrom'
SYNTAX = 'FS2RDF-literals-ar'
POSITIVE = 'PositiveEntailmentTest'
CONSISTENCY = 'ConsistencyTest'


class Catalogue(unittest.TestCase):
    def test_locations(self):
        wrappers, links, details = family['inventory'](default)
        self.assertEqual(len(wrappers), 14)
        self.assertEqual(len(details), 14)
        by_case = {iri.split('-2D')[-1]: d for (iri, _), d in details.items()
                   if 'WebOnt-2Dimports-' in iri}
        self.assertEqual(len(by_case['003']['imports']), 2)
        self.assertEqual(by_case['013']['includes'],
                         ['http://www.w3.org/2002/03owlt/imports/imports013'])
        self.assertEqual(by_case['014']['unresolved'],
                         ['http://www.w3.org/2002/03owlt/imports/imports014.rdf'])
        cycle = next(d for (i, _), d in details.items() if i.endswith('miscellaneous-2D011'))
        self.assertEqual(len(cycle['imports']), 2)
        self.assertFalse(cycle['unresolved'])
        no_import = next(i for i in links if i.endswith('WebOnt-2Dimports-2D002'))
        self.assertTrue(links[no_import])
        self.assertNotIn((no_import, 'premise'), details)

    def test_wrapper_corruption(self):
        root = ET.parse(default / 'all.rdf')
        first = root.find(O + 'Thing')
        syntax = first.find(T + 'normativeSyntax')
        syntax.set(R + 'resource', family['BASE'] + 'FUNCTIONAL')
        with self.assertRaisesRegex(ValueError, 'normative RDF/XML'):
            family['_wrappers'](root)
        syntax.set(R + 'resource', family['BASE'] + 'RDFXML')
        repeated = root.findall(O + 'Thing')[-1]
        repeated.find(T + 'rdfXmlInputOntology').text = '<different/>'
        with self.assertRaisesRegex(ValueError, 'Conflicting'):
            family['_wrappers'](root)


class Family(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.census = catalogue['audit'](default)
        cases = cls.census['cases']
        inputs, _ = catalogue['_mapping_inputs'](default)
        _, links, details = family['inventory'](default)
        cls.lines = ['unrelated build output']
        cls.idx = {}

        def emit(marker, data):
            key = data['id'], data.get('type', data.get('role'))
            cls.idx[(marker, *key)] = len(cls.lines)
            cls.lines.append(marker + ' ' + json.dumps(data))

        zero = dict.fromkeys(catalogue['_ANNOTATIONS'], 0)
        available = {(PLAIN, 'premise'), (IMPORT, 'conclusion')}
        imported = {'005': (2, 3), '006': (2, 2), '007': (2, 4), '011': (2, 4), '013': (1, 1)}
        for iri, role in sorted(inputs):
            ident = cases[iri]['id']
            syntax = (ident, role) == (SYNTAX, 'premise')
            success = (ident, role) in available
            result = dict(axioms=1, profiles=[True] * 3, annotations=zero) if success else None
            emit('MAPPING-UNIT', dict(iri=iri, id=ident, role=role, mapped=result,
                 status='syntax' if syntax else 'candidate', reason='parse failure' if syntax else None,
                 old=None if syntax else zero, oldError=None, annotations=None if syntax else zero,
                 profiles=None if syntax else [True] * 3))
            route = 'syntax' if syntax else 'standalone'
            counts = (1, 1) if success else (None, None)
            if (iri, role) in details:
                route = 'imports'
                if ident.startswith('WebOnt-imports-'):
                    counts = imported.get(ident[-3:], (None, None))
            emit('FAMILY-UNIT', dict(iri=iri, id=ident, role=role, route=route, keys=counts[0],
                 axioms=counts[1], reason='unavailable' if counts[0] is None else None,
                 wrappers=links[iri]))
        cls.lines.append('MAPPING-SUMMARY ' + json.dumps(dict(
            inputs=692, mapped=2, syntax=1, error=0, candidate=691, oldCandidates=691,
            mappedAnnotations=zero, annotations=zero, old=zero)))
        for iri, c in cases.items():
            if 'DIRECT' not in c['semantics'] or 'DL' not in c['species']:
                continue
            for task in c['units']:
                for marker in ('MAPPING-DIRECT', 'FAMILY-DIRECT'):
                    ident = c['id']
                    positive = task in (CONSISTENCY, POSITIVE)
                    mapped = False
                    answer = None
                    if 'RDFXML' not in c['normativeSyntax']:
                        evidence = 'no normative RDF/XML'
                    elif links[iri] and marker == 'MAPPING-DIRECT':
                        evidence = 'requires imports'
                    elif ident == IMPORT and task == POSITIVE:
                        mapped = answer = True
                        evidence = 'L4Factoidal.OWL.Mapping.Inheritance.check'
                    elif ident == IMPORT or (ident == PLAIN and task == CONSISTENCY):
                        mapped = True
                        evidence = 'L4Factoidal.OWL.StructuralCheck.Evidence.unknown'
                    elif ident == PLAIN:
                        evidence = 'goal outside mapping fragment'
                    else:
                        evidence = 'premise outside mapping fragment'
                    emit(marker, dict(id=ident, iri=iri, type=task, status=next(iter(c['status']), 'other'),
                                      expected=positive, answer=answer, evidence=evidence, mapped=mapped))
        cls.lines += [
            'Mapping available for 1/411 Direct DL tasks',
            'MAPPED DIRECT DL: 0 correct, 0 wrong, 411 unknown, 0 error (out of 411)',
            'MAPPED DIRECT DL Approved: 0 correct, 0 wrong, 350 unknown, 0 error (out of 350)',
            'Checked mapping for 5/14 import-bearing documents',
            'Family mapping available for 3/411 Direct DL tasks',
            'FAMILY DIRECT DL: 1 correct, 0 wrong, 410 unknown, 0 error (out of 411)',
            'FAMILY DIRECT DL Approved: 1 correct, 0 wrong, 349 unknown, 0 error (out of 350)']

    def review(self, lines):
        return family['reconcile_family'](self.census, '\n'.join(lines))

    def alter(self, ident, role, **changes):
        marker = 'FAMILY-UNIT' if role in family['ROLES'] else 'FAMILY-DIRECT'
        lines = self.lines.copy()
        i = self.idx[marker, ident, role]
        row = json.loads(lines[i].split(' ', 1)[1])
        lines[i] = marker + ' ' + json.dumps(dict(row, **changes))
        return '\n'.join(self.review(lines)['errors'])

    def test_mixed_stream(self):
        report = self.review(reversed(self.lines))
        self.assertEqual(report['errors'], [])
        self.assertEqual(report['documentSummary'], dict(inputs=692, mapped=7, mappedImports=5,
                         routes=dict(standalone=677, syntax=1, imports=14)))
        self.assertEqual(len(report['importDocuments']), 14)
        self.assertEqual(len(report['importUnits']), 6)
        self.assertEqual(report['correctByRequiredMap'], {'arbitrary': 1})
        self.assertEqual(report['approved']['unknown'], 349)
        self.assertEqual(report['mapped'], 3)

    def test_row_and_score_integrity(self):
        for marker, task in [('FAMILY-UNIT', 'premise'), ('FAMILY-DIRECT', POSITIVE),
                             ('MAPPING-UNIT', 'premise'), ('MAPPING-DIRECT', POSITIVE)]:
            i = self.idx[marker, IMPORT, task]
            self.assertTrue(self.review(self.lines[:i] + self.lines[i+1:])['errors'])
            self.assertTrue(self.review([*self.lines, self.lines[i]])['errors'])
        for extra in ('FAMILY-UNIT {"iri":"x","iri":"y"}', 'FAMILY-DIRECT []',
                      'FAMILY-OTHER {}', *self.lines[-4:]):
            self.assertTrue(self.review([*self.lines, extra])['errors'])
        self.assertTrue(self.review(self.lines[:-1])['errors'])

    def test_import_summary(self):
        lines = [s.replace('5/14 import-bearing', '6/14 import-bearing') for s in self.lines]
        self.assertTrue(self.review(lines)['errors'])
        self.assertIn('scores', self.alter('WebOnt-imports-013', 'input', keys=None,
                                           axioms=None, reason='unexpected refusal'))

    def test_documents(self):
        for changes in (dict(id='wrong'), dict(wrappers=[]), dict(keys=True), dict(keys=1),
                        dict(axioms=-1), dict(axioms=5), dict(reason='refused'), dict(route='standalone')):
            with self.subTest(changes=changes):
                self.assertTrue(self.alter(IMPORT, 'premise', **changes))
        self.assertIn('Standalone', self.alter(PLAIN, 'premise', axioms=2))
        self.assertIn('syntax', self.alter(SYNTAX, 'premise', route='standalone'))
        self.assertIn('refusal', self.alter(SYNTAX, 'premise', reason=' '))
        self.assertIn('Wrapper', self.alter(IMPORT, 'conclusion', wrappers=[]))
        self.assertIn('Reachable', self.alter('WebOnt-imports-013', 'input', keys=2))
        bad_alias = self.alter('WebOnt-imports-014', 'input', keys=2, axioms=0, reason=None)
        self.assertIn('Reachable', bad_alias)
        self.assertIn('standalone', self.alter('WebOnt-imports-002', 'premise', route='imports'))

    def test_direct(self):
        for changes in (dict(expected=1), dict(status='other'), dict(mapped=1), dict(answer=1),
                        dict(answer=False), dict(answer=None), dict(evidence='requires imports'),
                        dict(evidence='L4Factoidal.OWL.DatatypeCheck.Evidence.numericModel')):
            with self.subTest(changes=changes):
                self.assertTrue(self.alter(IMPORT, POSITIVE, **changes))
        self.assertIn('evidence', self.alter(IMPORT, CONSISTENCY, evidence=family['PATH_EVIDENCE'],
                                            answer=True))
        self.assertIn('evidence', self.alter(PLAIN, POSITIVE, evidence='premise outside mapping fragment'))


if __name__ == '__main__':
    unittest.main()
