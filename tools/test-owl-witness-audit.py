#!/usr/bin/env python3
"""Synthetic controls for the witness stream, including a mock family audit."""
import csv
import io
import json
import runpy
import unittest
from pathlib import Path
from unittest.mock import patch

audit = runpy.run_path(str(Path(__file__).with_name('owl-witness-audit.py')))
PREFIX = 'L4Factoidal.OWL.'
UNKNOWN = PREFIX + 'StructuralCheck.Evidence.unknown'
CONSISTENT, INCONSISTENT = 'ConsistencyTest', 'InconsistencyTest'
POSITIVE, NEGATIVE = 'PositiveEntailmentTest', 'NegativeEntailmentTest'
MODEL, COUNTER = PREFIX + 'Finite.model', PREFIX + 'Finite.countermodel'
CLASH = PREFIX + 'ImpliedClash.check'
RANGE, DIFFERENT = PREFIX + 'RangeCheck.check', PREFIX + 'DifferentCheck.check'


def line(marker, row):
    return marker + ' ' + json.dumps(row)


def list_check(keys):
    result = dict(table5First='anyObject', excludedIriOrBlank=True, jointMapScope=True, dlSourceAndClosure=True,
                  consistency=True, positiveEntailment=True, standaloneScored=False)
    return dict(keys, reversedAndRepeatedInputsAgree=True, result=result)


class Witness(unittest.TestCase):
    def setUp(self):
        # Six possible additions, one conditional answer, one unavailable
        # input and enough open tasks to exercise the full protocol.
        additions = [(CONSISTENT, MODEL, True, 3), (NEGATIVE, COUNTER, False, 2),
                     (INCONSISTENT, CLASH, False, None), (POSITIVE, RANGE, True, None),
                     (POSITIVE, DIFFERENT, True, None), (INCONSISTENT, MODEL, True, 1)]
        self.prior = {'units': [], 'errors': []}
        self.config = line('WITNESS-CONFIG', audit['CONFIG'])
        self.base, self.rows = [], []
        for i in range(411):
            task = additions[i][0] if i < len(additions) else CONSISTENT
            row = dict(iri=f'urn:case:{i}', id=str(i), type=task, status='Approved',
                       expected=task in (CONSISTENT, POSITIVE), mapped=True,
                       answer=None, evidence=UNKNOWN)
            if i == 5:
                row.update(iri=audit['DISPUTED'][0], id='WebOnt-description-logic-909',
                           status='Extracredit')
            elif i == 6:
                row.update(answer=True, evidence=PREFIX + 'DatatypeCheck.Evidence.numericModel')
            elif i == 7:
                row.update(mapped=False, evidence='no normative RDF/XML')
            self.prior['units'].append(dict(row, evidence=row['evidence'].rsplit('.', 1)[-1],
                outcome='correct' if i == 6 else 'unknown', requiredMap='real-family' if i == 6 else None))
            self.base.append(line('FAMILY-DIRECT', row))
            new = dict(row, objects=None)
            if i < len(additions):
                _, new['evidence'], new['answer'], new['objects'] = additions[i]
            self.rows.append(line('WITNESS-DIRECT', new))
        self.scores = [
            'WITNESS DIRECT DL: 6 correct, 1 wrong, 404 unknown, 0 error (out of 411)',
            'WITNESS DIRECT DL Approved: 6 correct, 0 wrong, 404 unknown, 0 error (out of 410)']
        self.enterContext(patch.dict(audit['FAMILY'], reconcile_family=lambda *_: self.prior))

    def census(self):
        return {'cases': {u['iri']: {'profile': ['EL', 'QL'] if u['id'] == '0' else []}
                          for u in self.prior['units']}}

    def review(self, rows=None, scores=None, strict=False):
        lines = [self.config, *(self.scores if scores is None else scores), *self.base, 'other build output',
                 *(self.rows if rows is None else rows)]
        return audit['reconcile_witness'](self.census(), '\n'.join(reversed(lines)), strict=strict)

    def change(self, i, **changes):
        rows = self.rows.copy()
        rows[i] = line('WITNESS-DIRECT', dict(json.loads(rows[i].partition(' ')[2]), **changes))
        return self.review(rows)

    def test_scores(self):
        result = self.review()
        self.assertEqual(result['errors'], [])
        self.assertEqual(result['all'], dict(correct=6, wrong=1, unknown=404, error=0, total=411))
        self.assertEqual(result['approved']['wrong'], 0)
        self.assertEqual(result['mapped'], 410)
        self.assertEqual(result['mappedScore'], dict(correct=6, wrong=1, unknown=403, error=0, total=410))
        self.assertEqual(result['mappedApproved'], dict(correct=6, wrong=0, unknown=403, error=0, total=409))
        self.assertEqual(result['correctByRequiredMap'], {'arbitrary': 5, 'real-family': 1})
        self.assertEqual(len(result['gains']), 5)
        self.assertEqual([u['objects'] for u in result['gains']], [3, 2, None, None, None])
        self.assertEqual([u['id'] for u in result['disagreements']], ['WebOnt-description-logic-909'])
        self.assertFalse(result['disagreements'][0]['expected'])
        self.assertTrue(result['disagreements'][0]['answer'])
        self.assertTrue(self.review(strict=True)['errors'])

    def test_table5_comparison(self):
        check = audit['reconcile_list_reading']
        keys = dict(iri='urn:case:example', id='typed list')
        units = [dict(keys, type=t, mapped=False, answer=None, expected=True, status='Approved')
                 for t in (CONSISTENT, POSITIVE)]
        roles = [dict(keys, type=u['type'], role='premise') for u in units]
        report = dict(units=units, inputFindings=[dict(r, reason='list') for r in roles])
        pair = list_check(keys)
        records = [line('TABLE5-REVIEW', r) for r in roles]
        observation = line('LIST-READING', pair)
        before = json.dumps(report)
        self.assertEqual(check(report, [observation, *reversed(records)]), pair)
        self.assertEqual(json.dumps(report), before)
        for bad in [records, records[:1] + [observation], records + [observation] * 2,
                    [observation, records[0], records[0]],
                    records + [line('LIST-READING', dict(pair, iri='urn:wrong'))]]:
            with self.assertRaises(ValueError):
                check(report, bad)
        for fields in [dict(table5First='iriOrBlank'), dict(standaloneScored=True),
                       dict(consistency=1), dict(jointMapScope=False), dict(dlSourceAndClosure=False),
                       dict(excludedIriOrBlank=False)]:
            changed = dict(pair, result=dict(pair['result'], **fields))
            with self.assertRaises(ValueError):
                check(report, records + [line('LIST-READING', changed)])
        for fields in [dict(mapped=True), dict(answer=False), dict(expected=False), dict(status='Proposed')]:
            changed = dict(report, units=[units[0], dict(units[1], **fields)])
            with self.assertRaises(ValueError):
                check(changed, records + [observation])

    def test_input_diagnostics(self):
        report = self.review()
        unit = report['units'][1]
        docs = [dict(iri=unit['iri'], role='premise', route='standalone', reason=None),
                dict(iri=unit['iri'], role='nonConclusion', route='standalone', reason='unavailable')]

        def check(result, rows):
            return audit['reconcile_inputs'](result, rows, docs)

        unit.update(mapped=False, answer=None, outcome='unknown', evidence='goal outside mapping fragment')
        row = dict(iri=unit['iri'], id=unit['id'], type=NEGATIVE, role='nonConclusion', reason='assignment')
        record = line('UNMAPPED-INPUT', row)
        self.assertEqual(check(report, [record]), [row])
        for fields in [dict(role='premise'), dict(type=POSITIVE), dict(id='other'),
                       dict(reason='unknown'), dict(answer=False), dict(iri='urn:case:7')]:
            with self.assertRaises(ValueError):
                check(report, [line('UNMAPPED-INPUT', dict(row, **fields))])
        for rows in [[], [record, record], [record, 'UNMAPPED-INPUT {}']]:
            with self.assertRaises(ValueError):
                check(report, rows)
        unit.update(evidence='premise outside mapping fragment')
        pre = dict(row, role='premise', reason='syntax')
        docs[0].update(reason='parser', route='syntax')
        self.assertEqual(check(report, [line('UNMAPPED-INPUT', pre), record]), [pre, row])
        with self.assertRaises(ValueError):
            check(report, [line('UNMAPPED-INPUT', pre)])
        docs[1].update(reason=None)
        self.assertEqual(check(report, [line('UNMAPPED-INPUT', pre)]), [pre])
        with self.assertRaises(ValueError):
            check(report, [line('UNMAPPED-INPUT', dict(pre, reason='list'))])
        unit.update(answer=False)
        with self.assertRaises(ValueError):
            check(report, [line('UNMAPPED-INPUT', pre)])

    def test_shape_and_coverage(self):
        for extra in ['WITNESS-UNIT {}', 'WITNESS-DIRECT []', 'WITNESS-DIRECT {"id":1,"id":1}',
                      self.rows[1], self.rows[1].replace('urn:case:1', 'urn:unknown')]:
            self.assertTrue(self.review([*self.rows, extra])['errors'])
        self.assertTrue(self.review(self.rows[1:])['errors'])
        self.assertTrue(self.review(scores=self.scores[:1])['errors'])
        self.assertTrue(self.review(scores=self.scores * 2)['errors'])
        self.assertTrue(self.review(scores=[s.replace('6 correct', '7 correct') for s in self.scores])['errors'])
        self.prior['errors'].append('prior audit failed')
        self.assertIn('prior audit failed', self.review()['errors'])

    def test_overlapping_labels(self):
        report = self.review()
        self.assertEqual(report['byProfileLabel']['EL']['correct'], 1)
        self.assertEqual(report['byProfileLabel']['QL']['correct'], 1)
        self.assertEqual(report['byProfileLabel']['RL']['total'], 0)
        self.assertEqual(report['byTask'][INCONSISTENT]['wrong'], 1)
        self.assertEqual(sum(g['total'] for g in report['byTask'].values()), 411)
        self.assertEqual(report['unknownByStage'], {'input': 1, 'reasoning': 403})

    def test_positive_evidence(self):
        for checker in ('CardinalBoundsCheck', 'BooleanClassCheck', 'SuccessorPathCheck',
                        'DisjointBoundsCheck', 'NominalRelationCheck', 'FunctionalEquivalenceCheck',
                        'MembershipCheck', 'ChainAssertionCheck'):
            evidence = PREFIX + checker + '.check'
            self.assertFalse(self.change(3, evidence=evidence)['errors'])
            self.assertTrue(self.change(3, evidence=evidence, objects=2)['errors'])
            self.assertTrue(self.change(3, evidence=evidence, answer=False)['errors'])
            self.assertTrue(self.change(0, evidence=evidence, objects=None)['errors'])

    def test_negative_evidence(self):
        proof = PREFIX + 'DisjointBoundsWitness.check'
        self.assertFalse(self.change(1, evidence=proof, objects=None)['errors'])
        self.assertTrue(self.change(1, evidence=proof, objects=2)['errors'])
        self.assertTrue(self.change(1, evidence=proof, answer=True, objects=None)['errors'])
        self.assertTrue(self.change(2, evidence=proof)['errors'])

    def test_inconsistency_evidence(self):
        for checker in ('ObjectBoundClash', 'SharedSuccessorClash', 'EdgeClash',
                        'UnionClash', 'NominalClauseClash', 'DomainBoundCheck', 'InverseTransferClash',
                        'FiniteInclusionClash', 'DisjointFillersCheck', 'WitnessTransferCheck',
                        'ComplementCoverCheck', 'XmlLiteralCheck'):
            evidence = PREFIX + checker + '.check'
            self.assertFalse(self.change(2, evidence=evidence)['errors'])
            self.assertTrue(self.change(2, evidence=evidence, objects=1)['errors'])
            self.assertTrue(self.change(2, evidence=evidence, answer=True)['errors'])
            self.assertTrue(self.change(1, evidence=evidence, objects=None)['errors'])

    def test_cardinality_and_xml(self):
        for i, term in [(0, 'ProductCardinalityCheck.consistent'),
                        (2, 'ProductCardinalityCheck.inconsistent'),
                        (3, 'FiniteInclusionClash.checkEntails')]:
            proof = PREFIX + term
            self.assertFalse(self.change(i, evidence=proof, objects=None)['errors'])
            self.assertTrue(self.change(i, evidence=proof, objects=2)['errors'])
            self.assertTrue(self.change(i, evidence=proof, objects=None, answer=(i == 2))['errors'])
            self.assertTrue(self.change(1, evidence=proof, objects=None)['errors'])
        result = self.change(2, evidence=PREFIX + 'XmlLiteralCheck.check')
        self.assertEqual(result['correctByRequiredMap']['rdf-2004-xml-injective'], 1)

    def test_filler_proposal(self):
        proof = PREFIX + 'Finite.FillerProposal.model'
        for n in (1, 5, 6, 24):
            self.assertFalse(self.change(0, evidence=proof, objects=n)['errors'])
        for bad in (None, 0, True, False, 25, '6', 6.0):
            self.assertTrue(self.change(0, evidence=proof, objects=bad)['errors'])
        self.assertTrue(self.change(1, evidence=proof, objects=6)['errors'])
        self.assertTrue(self.change(0, evidence=proof, objects=6, answer=False)['errors'])

    def test_configuration(self):
        self.assertEqual(self.review()['config'], audit['CONFIG'])
        self.assertTrue(self.review([*self.rows, self.config])['errors'])
        self.config = ''
        self.assertTrue(self.review()['errors'])
        for changed in [dict(language='Full'), dict(support='complete'), dict(edition='2009'),
                        dict(xmlLiteralMode='legacy'),
                        dict(witnessTransfer=dict(audit['CONFIG']['witnessTransfer'], rounds=3)),
                        dict(inverseTransfer=dict(audit['CONFIG']['inverseTransfer'], maxRoots=10)),
                        dict(finiteInclusion=dict(audit['CONFIG']['finiteInclusion'], maxDepth=3)),
                        dict(fillerProposal=dict(audit['CONFIG']['fillerProposal'], maxTerms=0)),
                        dict(edgeProposal=dict(audit['CONFIG']['edgeProposal'], maxObjects=25)),
                        dict(edgeProposal=dict(audit['CONFIG']['edgeProposal'], maxSteps=0)),
                        dict(membership=dict(audit['CONFIG']['membership'], maxRounds=9)),
                        dict(membership=dict(audit['CONFIG']['membership'], maxIndividuals=12)),
                        dict(booleanClass=dict(audit['CONFIG']['booleanClass'], maxAtoms=8)),
                        dict(maxAxioms=128), dict(maxPairs=18), dict(maxProposalSteps=0), dict(maxProposalTerms=2048),
                        dict(maxBits=6.0), dict(objectSizes=[True, 2, 3, 4]), dict(maxDepth=7)]:
            self.config = line('WITNESS-CONFIG', dict(audit['CONFIG'], **changed))
            self.assertTrue(self.review()['errors'])

    def test_metadata(self):
        for changes in [dict(id='wrong'), dict(status='other'), dict(expected=1), dict(answer=1),
                        dict(type=INCONSISTENT), dict(mapped=1), dict(mapped=False), dict(extra=1),
                        dict(evidence='Finite.model'), dict(evidence=[MODEL]), dict(answer=False)]:
            with self.subTest(changes=changes):
                self.assertTrue(self.change(0, **changes)['errors'])

    def test_sizes(self):
        for i in [0, 1]:
            for size in [None, True, False, 0, -1, 5, 1.0, '2']:
                self.assertTrue(self.change(i, objects=size)['errors'])
        for i in [2, 3, 4, 6, 7, 8]:
            self.assertTrue(self.change(i, objects=1)['errors'])

    def test_edge_proposal(self):
        for i, term in [(0, 'model'), (1, 'countermodel')]:
            proof = PREFIX + 'Finite.EdgeProposal.' + term
            for n in (1, 14, 24):
                self.assertFalse(self.change(i, evidence=proof, objects=n)['errors'])
            for bad in (False, True, None, 0, -1, 1.0, '14', 25):
                self.assertTrue(self.change(i, evidence=proof, objects=bad)['errors'])
            self.assertTrue(self.change(1 - i, evidence=proof, objects=14)['errors'])
            self.assertTrue(self.change(i, evidence=proof, objects=14, answer=bool(i))['errors'])
        self.assertTrue(self.change(5, evidence=PREFIX + 'Finite.EdgeProposal.model')['errors'])

    def test_preserve_existing(self):
        for i, changes in [(6, dict(evidence=MODEL, objects=1)), (6, dict(evidence=UNKNOWN, answer=None)),
                           (6, dict(evidence='other.numericModel')), (7, dict(evidence=UNKNOWN)),
                           (7, dict(answer=True, evidence=MODEL, objects=1)), (8, dict(evidence='unknown'))]:
            self.assertTrue(self.change(i, **changes)['errors'])

    def test_task_and_disagreement(self):
        for i, evidence in [(0, RANGE), (0, DIFFERENT), (1, CLASH), (3, MODEL)]:
            self.assertTrue(self.change(i, evidence=evidence, objects=1 if evidence == MODEL else None)['errors'])
        # The 909 exception cannot hide a second conflict, even with a
        # valid certificate of the opposite polarity for that task.
        for i, changes in [(0, dict(answer=False, evidence=CLASH, objects=None)),
                           (1, dict(answer=True, evidence=RANGE, objects=None)),
                           (2, dict(answer=True, evidence=MODEL, objects=1)),
                           (3, dict(answer=False, evidence=COUNTER, objects=2))]:
            result = self.change(i, **changes)
            self.assertEqual(result['all']['wrong'], 2)
            self.assertEqual(len(result['disagreements']), 2)
            self.assertIn('Unexpected witness disagreement', ' '.join(result['errors']))

    def test_self_and_successor(self):
        for i, name in ((2, 'SelfClash.check'), (3, 'SuccessorCheck.check')):
            ok = self.change(i, evidence=PREFIX + name)
            self.assertFalse(ok['errors'])
            self.assertIn(name, [g['evidence'] for g in ok['gains']])
            self.assertTrue(self.change(5 - i, evidence=PREFIX + name)['errors'])

    def test_singleton_model(self):
        for changes in [dict(objects=2), dict(answer=None, objects=None, evidence=UNKNOWN)]:
            self.assertIn('singleton model', ' '.join(self.change(5, **changes)['errors']))

    def test_strict_boundary(self):
        # Use independent mock names here, with no disputed case.
        self.base.clear()
        self.rows.clear()
        self.prior['units'].clear()
        for i in range(411):
            raw = dict(id=str(i), iri=f'urn:mock:{i}', type=CONSISTENT, status='Approved',
                       expected=True, mapped=True, answer=None, evidence=UNKNOWN)
            self.base.append(line('FAMILY-DIRECT', raw))
            self.prior['units'].append(dict(raw, evidence='unknown', outcome='unknown', requiredMap=None))
            self.rows.append(line('WITNESS-DIRECT', dict(raw, answer=True, evidence=MODEL, objects=1)))
        self.scores = [f'WITNESS DIRECT DL{suffix}: 411 correct, 0 wrong, 0 unknown, 0 error (out of 411)'
                       for suffix in ('', ' Approved')]
        self.assertEqual(self.review(strict=True)['errors'], [])
        self.rows[-1] = line('WITNESS-DIRECT', dict(raw, objects=None))
        self.scores = [s.replace('411 correct', '410 correct').replace('0 unknown', '1 unknown')
                       for s in self.scores]
        self.assertEqual(self.review()['errors'], [])
        self.assertIn('Strict witness audit', ' '.join(self.review(strict=True)['errors']))

    def test_review_table(self):
        result = self.review()
        out = io.StringIO()
        audit['write_table'](result, out)
        table = out.getvalue()
        self.assertEqual(len(table.splitlines()), 412)
        audit['preserve'](result, io.StringIO(table))
        self.assertFalse(result['errors'])
        lines = table.splitlines(keepends=True)
        for bad in [table + lines[1], ''.join(lines[:-1]), table.replace('Approved', 'other', 1),
                    table.replace('correct', 'invalid', 1), table.replace('expected', 'answer', 1)]:
            with self.assertRaises(ValueError):
                audit['preserve'](self.review(), io.StringIO(bad))
        # A different match can keep the score steady while hiding a loss.
        for changes in [dict(outcome='unknown'), dict(requiredMap='real-family')]:
            result = self.review()
            next(u for u in result['units'] if u['id'] == '1').update(changes)
            next(u for u in result['units'] if u['id'] == '9').update(outcome='correct')
            audit['preserve'](result, io.StringIO(table))
            self.assertTrue(result['errors'])

    def test_cli_strict(self):
        log = '\n'.join([self.config, *self.base, *self.rows, *self.scores])
        for extra, code in [([], 0), (['--strict'], 1),
                            (['--min-correct', '6', '--min-approved', '6'], 0),
                            (['--min-correct', '7'], 1), (['--min-approved', '7'], 1)]:
            with patch.dict(audit['CATALOGUE'], audit=lambda _: self.census()), \
                 patch('sys.argv', ['audit', '--log', '-', '--json', *extra]), \
                 patch('sys.stdin', io.StringIO(log)), patch('sys.stdout', io.StringIO()) as out:
                self.assertEqual(audit['main'](), code)
                self.assertEqual(json.loads(out.getvalue())['all']['wrong'], 1)

    def test_cli_table5(self):
        # Reuse two unavailable answers on a single standalone premise.
        keys = dict(iri='urn:case:list', id='alternative')
        inputs = [line('LIST-READING', list_check(keys))]
        for i, task in [(8, CONSISTENT), (9, POSITIVE)]:
            raw = dict(keys, type=task, status='Approved', expected=True, mapped=False,
                       answer=None, evidence='premise outside mapping fragment')
            self.prior['units'][i].update(raw)
            self.base[i] = line('FAMILY-DIRECT', raw)
            self.rows[i] = line('WITNESS-DIRECT', dict(raw, objects=None))
            review = dict(keys, type=task, role='premise')
            inputs += [line('UNMAPPED-INPUT', dict(review, reason='list')), line('TABLE5-REVIEW', review)]
        docs = {}
        for u in self.prior['units']:
            if u['evidence'] == 'no normative RDF/XML':
                continue
            for role in ['premise', {NEGATIVE: 'nonConclusion', POSITIVE: 'conclusion'}.get(u['type'])]:
                if role:
                    unavailable = u['iri'] == keys['iri'] and role == 'premise'
                    docs[u['iri'], role] = dict(iri=u['iri'], id=u['id'], role=role, route='standalone',
                                                wrappers=[], reason='unavailable' if unavailable else None)
        self.prior['documents'] = list(docs.values())
        inputs.extend(line('TABLE5-FAMILY', dict(iri=d['iri'], id=d['id'], role=d['role'], route=d['route'],
                                                 agreement=d['reason'] is None)) for d in docs.values())
        log = '\n'.join([self.config, *self.base, *self.rows, *self.scores])

        def invoke(*flags, rows=inputs, code=0):
            with patch.dict(audit['CATALOGUE'], audit=lambda _: self.census()), \
                 patch('sys.argv', ['audit', '--log', '-', '--input-log', 'input', *flags]), \
                 patch('builtins.open', return_value=io.StringIO('\n'.join(rows))), \
                 patch('sys.stdin', io.StringIO(log)), patch('sys.stderr', io.StringIO()), \
                 patch('sys.stdout', io.StringIO()) as out:
                self.assertEqual(audit['main'](), code)
                return out.getvalue()

        report = json.loads(invoke('--json'))
        self.assertEqual(report['all']['correct'], 6)
        self.assertEqual(report['table5Alternative']['all']['correct'], 8)
        self.assertIn('Table 5 anyObject (all)  8/411', invoke())
        table = list(csv.DictReader(io.StringIO(invoke('--table5-tsv')), delimiter='\t'))
        self.assertEqual(len(table), 411)
        self.assertTrue(all(r['table5First'] == 'anyObject' for r in table))
        self.assertEqual({r['evidence'] for r in table if r['source'] == 'listReading'},
                         {'LIST-READING.consistency', 'LIST-READING.positiveEntailment'})
        # No partial alternative table or promotion past the baseline gate.
        self.assertEqual(invoke('--table5-tsv', rows=inputs[:-1], code=1), '')
        self.assertEqual(invoke('--table5-tsv', '--strict', code=1), '')
        self.assertEqual(invoke('--table5-tsv', '--min-correct', '7', code=1), '')
        with patch('sys.argv', ['audit', '--log', '-', '--table5-tsv']), \
             patch('sys.stderr', io.StringIO()), self.assertRaises(SystemExit) as err:
            audit['main']()
        self.assertEqual(err.exception.code, 2)


class Table5Families(unittest.TestCase):
    def setUp(self):
        self.docs, self.records, self.units = [], [], []
        for iri, role, route, refused, agreement in [
                ('list', 'premise', 'standalone', True, False),
                ('list', 'conclusion', 'standalone', False, True),
                ('both', 'premise', 'imports', False, True),
                ('both', 'nonConclusion', 'standalone', False, True),
                ('bad', 'premise', 'syntax', True, False),
                ('blocked', 'premise', 'imports', True, True),
                ('other', 'premise', 'standalone', False, True)]:
            row = dict(iri='urn:' + iri, id=iri, role=role, route=route)
            self.docs.append(dict(row, reason='refusal' if refused else None,
                                  wrappers=['urn:source'] if route == 'imports' else []))
            self.records.append(dict(row, agreement=agreement))
        for name, task, outcome in [('list', CONSISTENT, 'unknown'), ('list', POSITIVE, 'unknown'),
                                    ('both', NEGATIVE, 'correct'), ('bad', CONSISTENT, 'unknown'),
                                    ('blocked', INCONSISTENT, 'unknown'), ('other', INCONSISTENT, 'wrong'),
                                    ('elsewhere', CONSISTENT, 'unknown')]:
            self.units.append(dict(iri='urn:' + name, id=name, type=task, outcome=outcome,
                                   expected=task in (CONSISTENT, POSITIVE), mapped=outcome != 'unknown',
                                   status='Proposed' if name == 'other' else 'Approved',
                                   evidence='no normative RDF/XML' if name == 'elsewhere' else 'existing'))
        self.report = dict(units=self.units, listReading=list_check(dict(iri='urn:list', id='list')))

    def compare(self, rows):
        return audit['reconcile_table5'](self.report, [line('TABLE5-FAMILY', r) for r in rows], self.docs)

    def test_separate_tallies(self):
        before = json.dumps(self.report)
        alt = self.compare(reversed(self.records))
        self.assertEqual(json.dumps(self.report), before)
        self.assertEqual(alt['all'], dict(correct=3, wrong=1, unknown=3, error=0, total=7))
        self.assertEqual(alt['approved'], dict(correct=3, wrong=0, unknown=3, error=0, total=6))
        self.assertEqual(alt['normative'], dict(correct=3, wrong=1, unknown=2, error=0, total=6))
        self.assertEqual(alt['normativeApproved'], dict(correct=3, wrong=0, unknown=2, error=0, total=5))
        self.assertEqual(alt['sources'], dict(listReading=2, agreement=2, unmapped=2, noNormativeRdfXml=1))
        self.assertEqual((alt['roleUses'], alt['families'], alt['agreements']), (8, 7, 5))
        self.assertEqual(alt['roles'], dict(premise=5, conclusion=1, nonConclusion=1))
        self.assertEqual(alt['routes'], dict(standalone=4, imports=2, syntax=1))
        for u in alt['units'][:2]:
            self.assertEqual((u['answer'], u['mapped'], u['requiredMap']), (True, True, 'joint'))

    def test_exact_coverage_and_agreement(self):
        for i, row in enumerate(self.records):
            others = self.records[:i] + self.records[i + 1:]
            # Syntax, imports and both goal roles are all mandatory.
            for bad in [others, self.records + [row], others + [dict(row, agreement=not row['agreement'])]]:
                with self.assertRaises(ValueError):
                    self.compare(bad)
        for fields in [dict(role='conclusion'), dict(id='different'), dict(iri='urn:elsewhere'),
                       dict(route='standalone'), dict(extra=False), dict(agreement=1), dict(role=[])]:
            rows = self.records.copy()
            rows[2] = dict(rows[2], **fields)
            with self.assertRaises(ValueError):
                self.compare(rows)
        for extra in ['TABLE5-FAMILY []', 'TABLE5-FAMILY {"agreement":true,"agreement":false}']:
            with self.assertRaises(ValueError):
                audit['reconcile_table5'](self.report, [extra], self.docs)

    def test_standalone_pair(self):
        for i in (0, 1):
            self.docs[i]['wrappers'] = ['urn:wrapper']
            with self.assertRaises(ValueError):
                self.compare(self.records)
            self.docs[i]['wrappers'] = []
        self.docs[1]['reason'] = 'unavailable'
        with self.assertRaises(ValueError):
            self.compare(self.records)


if __name__ == '__main__':
    unittest.main()
