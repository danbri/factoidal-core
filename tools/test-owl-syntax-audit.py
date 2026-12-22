#!/usr/bin/env python3
"""Protocol controls for the syntax audit, with the two answer audits mocked."""
import io
import json
import runpy
import unittest
from pathlib import Path
from unittest.mock import patch

audit = runpy.run_path(str(Path(__file__).with_name('owl-syntax-audit.py')))
RDF, FS = 'RDFXML', 'FUNCTIONAL'
CONS, POS, NEG = 'ConsistencyTest', 'PositiveEntailmentTest', 'NegativeEntailmentTest'


def line(marker, row):
    return marker + ' ' + json.dumps(row)


class Syntax(unittest.TestCase):
    def setUp(self):
        self.cases, self.rdf, self.fs, self.mapping, self.docs = {}, [], [], [], []
        # a shares one premise across two tasks. b has just one task but
        # needs two documents. c has a non-normative RDF/XML placeholder.
        for iri, forms, tasks in [('a', [RDF, FS], [CONS, POS]), ('b', [FS, RDF], [NEG]),
                                  ('c', [FS], [CONS]), ('d', [RDF], [CONS]), ('e', [RDF], [CONS])]:
            status = 'Extracredit' if iri == 'd' else 'Approved'
            self.cases[iri] = dict(id=iri.upper(), units=tasks, normativeSyntax=forms,
                                   species=['DL'], semantics=['DIRECT'], status=[status])
            for task in tasks:
                base = dict(iri=iri, type=task, id=iri.upper(), expected=task != NEG, status=status)
                outcome = {'a': 'correct', 'd': 'wrong'}.get(iri, 'unknown')
                self.rdf.append(dict(base, mapped=iri not in 'bc', outcome=outcome,
                                     requiredMap=None if outcome == 'unknown' else 'arbitrary'))
                if FS in forms:
                    self.fs.append(dict(base, outcome='correct',
                                        requiredMap='real-family' if task == POS else 'arbitrary'))
        for iri, role, result in [('a', 'premise', 'sameAxioms'), ('a', 'conclusion', 'unproved'),
                                  ('b', 'premise', 'sameLogical'), ('b', 'nonConclusion', 'rdfUnavailable')]:
            key = dict(iri=iri, role=role, id=iri.upper())
            self.mapping.append(line('MAPPING-UNIT', dict(key, mapped=None if result == 'rdfUnavailable' else {})))
            self.mapping.append(line('FAMILY-UNIT', dict(key, wrappers=[], route='standalone')))
            self.docs.append(dict(key, comparison=result))
        self.census = dict(cases=self.cases)
        self.witness = dict(errors=[], units=self.rdf, config=audit['WITNESS']['CONFIG'])
        self.structural = dict(errors=[], units=self.fs)
        self.enterContext(patch.dict(audit['WITNESS'], reconcile_witness=lambda *_: self.witness))
        self.enterContext(patch.dict(audit['CATALOGUE'], reconcile_structural=lambda *_: self.structural,
                                     audit=lambda _: self.census))

    def log(self):
        return '\n'.join([*(line('ALIGNMENT-UNIT', d) for d in reversed(self.docs)),
                          'other build lines', *self.mapping])

    def review(self, extra=''):
        return audit['reconcile_syntax'](self.census, self.log() + '\n' + extra)

    def test_validity(self):
        general = 'L4Factoidal.OWL.StructuralCheck.Evidence.'
        negative = f'NONCONCLUSION FUNCTIONAL b {general}singletonModel -'
        missing = 'NONCONCLUSION RDFXML b unavailable -'
        raw = [negative, missing]
        units = self.review()['units']

        def check(*lines):
            return audit['validity'](units, '\n'.join(lines))

        report = check(*raw)
        self.assertEqual(report['errors'], [])
        rows = {(r['iri'], r['type'], r['syntax']): r for r in report['readings']}
        self.assertEqual(rows['b', NEG, FS]['sideRole'], 'nonConclusion')
        self.assertEqual(rows['b', NEG, FS]['verdict'], 'supported')
        self.assertEqual(rows['b', NEG, RDF]['verdict'], 'open')
        self.assertEqual(rows['d', CONS, RDF]['verdict'], 'rejected')
        self.assertEqual(rows['a', POS, FS]['sideRole'], 'premise')
        self.assertEqual(rows['a', POS, FS]['requiredMap'], 'real-family')
        self.assertEqual(rows['a', POS, FS]['side']['requiredMap'], 'arbitrary')
        # Keep the positive answer and the other form's valid premise.
        # Neither can take the place of evidence for this premise.
        a = next(u for u in units if u['iri'] == 'a' and u['type'] == CONS)
        for result, verdict in [('unknown', 'open'), ('wrong', 'rejected')]:
            a['functional']['outcome'] = result
            changed = check(*raw)['readings']
            self.assertEqual(next(r['verdict'] for r in changed if r['syntax'] == FS
                                  and r['type'] == POS), verdict)
        for term, verdict in [('clash', 'rejected'), ('unknown', 'open')]:
            changed = check(negative.replace('singletonModel', term), missing)['readings']
            self.assertEqual(next(r['verdict'] for r in changed if r['syntax'] == FS
                                  and r['type'] == NEG), verdict)

    def test_nonconclusion_protocol(self):
        general = 'L4Factoidal.OWL.StructuralCheck.Evidence.'
        model = 'L4Factoidal.OWL.Finite.model'
        fs = f'NONCONCLUSION FUNCTIONAL b {general}singletonModel -'
        rdf = 'NONCONCLUSION RDFXML b unavailable -'
        units = self.review()['units']
        for lines in [(rdf,), (fs,), (fs, fs, rdf), (rdf, fs.replace(' b ', ' a ')),
                      (rdf, fs.replace('FUNCTIONAL', 'RDFXML')),
                      (rdf, fs.replace('singletonModel', 'countermodel')),
                      (rdf, fs.replace('singletonModel', 'consequence')),
                      (rdf, fs.replace(' -', ' 1')), (fs, rdf.replace('unavailable', general + 'singletonModel')),
                      (rdf, f'NONCONCLUSION FUNCTIONAL b {model} 1')]:
            self.assertTrue(audit['validity'](units, '\n'.join(lines))['errors'], lines)
        check = audit['_nonconclusion']
        self.assertEqual(check(model, '2', RDF)['objects'], 2)
        for size in ['-', '0', '11', 'false']:
            with self.assertRaises(ValueError):
                check(model, size, RDF)

    def test_distinct_denominators(self):
        report = self.review()
        self.assertEqual(report['errors'], [])
        s = report['all']
        self.assertEqual((s['cases'], s['comparisons']['total'], s['paired']['total']), (5, 4, 3))
        self.assertEqual(s['bySyntax']['FUNCTIONAL + RDFXML']['cases'], 2)
        for k, total, correct in [('obligations', 9, 6), ('rdfXml', 5, 2), ('functional', 4, 4),
                                  ('rdfFirst', 6, 3), ('allNormative', 6, 3), ('anyNormative', 6, 4)]:
            self.assertEqual((s[k]['total'], s[k]['correct']), (total, correct))
        self.assertEqual(s['rdfXml']['unknownByStage'], {'reasoning': 1, 'input': 1})
        self.assertEqual(s['bySyntax'][RDF]['rdfXml']['unknownByStage'], {'reasoning': 1})
        self.assertEqual(s['anyNormative']['unknown'], 1)
        self.assertEqual(s['obligations']['correctByRequiredMap'], {'arbitrary': 5, 'real-family': 1})
        self.assertEqual(s['paired']['sameRequiredMap'], {'arbitrary': 1})
        self.assertEqual(s['paired']['differentRequiredMap'], 1)
        self.assertEqual(s['paired']['functionalOnlyCorrect'], 1)
        self.assertEqual([d['iri'] for d in report['disagreements']], ['d'])
        self.assertEqual(report['approved']['obligations']['wrong'], 0)
        self.assertEqual(report['approved']['anyNormative']['total'], 5)

    def test_alignment_independent_of_answer(self):
        paired = self.review()['all']['paired']
        self.assertEqual((paired['sameAxioms'], paired['equivalent'], paired['bothCorrect']), (1, 1, 2))
        self.docs[1]['comparison'] = 'sameLogical'
        paired = self.review()['all']['paired']
        self.assertEqual((paired['sameAxioms'], paired['equivalent'], paired['bothCorrect']), (1, 2, 2))
        self.fs[1].update(outcome='unknown', requiredMap=None)
        paired = self.review()['all']['paired']
        self.assertEqual((paired['equivalent'], paired['equivalentBothCorrect']), (2, 1))
        self.docs[0]['comparison'] = 'unproved'
        self.assertEqual(self.review()['all']['paired']['equivalent'], 0)

    def test_agreement_assumptions(self):
        self.docs[0]['comparison'] = 'sameChain'
        self.docs[1]['comparison'] = 'sameStrings'
        paired = self.review()['all']['paired']
        self.assertEqual((paired['arbitraryMap'], paired['stringLaws'], paired['equivalent']), (1, 1, 2))
        self.docs[0]['comparison'] = 'countermodel'
        report = self.review()
        self.assertFalse(report['errors'])
        self.assertEqual(report['counterexamples'], self.docs[:1])
        paired = report['all']['paired']
        self.assertEqual((paired['bothCorrect'], paired['equivalent'], paired['inequivalentInput']), (2, 0, 2))

    def test_shape(self):
        for extra in ['ALIGNMENT {}', 'ALIGNMENT-UNIT []', 'ALIGNMENT-UNIT {"id":1,"id":1}',
                      line('ALIGNMENT-UNIT', self.docs[0])]:
            self.assertTrue(self.review(extra)['errors'])
        removed = self.docs.pop()
        self.assertTrue(self.review()['errors'])
        for change in [dict(role='conclusion'), dict(role='input'), dict(id='a'), dict(iri='c'),
                       dict(extra=False), dict(iri=[]), dict(comparison='different')]:
            self.assertTrue(self.review(line('ALIGNMENT-UNIT', dict(removed, **change)))['errors'])

    def test_mismatched_availability(self):
        for value in ['rdfUnavailable', 'functionalUnavailable', 'unresolvedImports']:
            self.docs[0]['comparison'] = value
            self.assertTrue(self.review()['errors'])
        self.docs[0]['comparison'] = 'sameLogical'
        self.docs[-1]['comparison'] = 'sameAxioms'
        self.assertTrue(self.review()['errors'])
        self.docs[-1]['comparison'] = 'rdfUnavailable'
        self.docs[1]['comparison'] = 'functionalUnavailable'
        self.assertTrue(self.review()['errors'])
        self.fs[1].update(outcome='unknown', requiredMap=None)
        result = self.review()
        self.assertFalse(result['errors'])
        self.assertEqual(result['all']['allNormative']['correct'], 2)
        self.assertEqual(result['all']['rdfFirst']['correct'], 3)

    def test_reject_conflicts_and_upstream_failures(self):
        self.rdf[0]['outcome'] = 'wrong'
        result = self.review()
        self.assertIn('Conflicting answers', ' '.join(result['errors']))
        self.assertEqual(len(result['disagreements']), 2)
        self.witness['errors'].append('bad witness')
        self.structural['errors'].append('bad structural')
        self.assertEqual(self.review()['errors'], ['bad witness', 'bad structural'])

    def test_catalogue_and_imports(self):
        self.fs[2].update(outcome='unknown', requiredMap=None)
        self.mapping[5] = self.mapping[5].replace('[]', '["urn:import"]')
        self.assertTrue(self.review()['errors'])
        self.docs[2]['comparison'] = 'unresolvedImports'
        self.assertEqual(self.review()['errors'], [])
        self.cases['d']['normativeSyntax'] = ['other']
        self.assertTrue(self.review()['errors'])

    def test_document_table(self):
        out = io.StringIO()
        audit['write_documents'](self.review(), out)
        rows = out.getvalue().splitlines()
        self.assertEqual(rows[0], 'iri\tid\trole\tcomparison')
        self.assertEqual(len(rows), 5)
        self.assertEqual(rows.count('a\tA\tpremise\tsameAxioms'), 1)
        self.assertIn('b\tB\tnonConclusion\trdfUnavailable', rows)

    def test_stdin(self):
        for args, status in [([], 0), (['--strict'], 1),
                             (['--min-equivalent', '1'], 0), (['--min-equivalent', '2'], 1)]:
            with patch('sys.argv', ['audit', '--log', '-', '--json', *args]), \
                 patch('sys.stdin', io.StringIO(self.log())), patch('sys.stdout', io.StringIO()) as out:
                self.assertEqual(audit['main'](), status)
                report = json.loads(out.getvalue())
                self.assertEqual(report['all']['anyNormative']['correct'], 4)
                if args == ['--min-equivalent', '2']:
                    self.assertIn('Equivalent tasks', ' '.join(report['errors']))


if __name__ == '__main__':
    unittest.main()
