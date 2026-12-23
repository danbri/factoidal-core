#!/usr/bin/env python3
"""Protocol tests for profile decisions on independently selected inputs."""
import csv
import io
import json
import runpy
import unittest
from pathlib import Path

HERE = Path(__file__).parent
audit = runpy.run_path(str(HERE / 'owl-profile-family-audit.py'))
scope = runpy.run_path(str(HERE / 'test-owl-scope-audit.py'))
RDF, FS = 'RDFXML', 'FUNCTIONAL'
CASES = {'x': dict(id='X', profile=['EL'], negative={'profile': ['QL']}, status=['Approved'])}


def entry(role='premise', form=RDF, **opts):
    row = json.loads(scope['record'](form=form, role=role, **opts).split(' ', 1)[1])
    del row['iri']
    return row


def result(*inputs, **verdicts):
    record = dict.fromkeys(audit['LANGUAGES'], 'certified')
    return 'PROFILE-FAMILY ' + json.dumps(dict(record, iri='x', inputs=list(inputs), **verdicts))


def header(names=True, tolerant=True):
    return 'PROFILE-PREFIX ' + json.dumps(dict(iri='x', role='premise',
                                               checks=dict(names=names, strict=names, tolerant=tolerant)))


def obstruction(role='premise', reason=None, both=None, route='standalone', agreement=True):
    return 'PROFILE-OBSTRUCTION ' + json.dumps(dict(iri='x', role=role, route=route, reason=reason,
                                                    both=both, agreement=agreement))


def check(text, roles=((RDF, 'premise'),), direct=None, absent=(), strict=False, prefix=None,
          evidence=None):
    family = {('x', r): dict(axioms=None if r in absent else 1, keys=None if r in absent else 1,
                              route='standalone')
              for form, r in roles if form == RDF}
    if evidence is None:
        evidence = '\n'.join(obstruction(role) for _, role in family)
    text += '\n' + evidence
    cases = CASES
    if any(f == FS for f, _ in roles):
        cases = {'x': dict(CASES['x'], fsHeaders=[prefix or 'strict'])}
        if prefix is None:
            text += '\n' + header()
    return audit['reconcile'](text, cases, {'x': set(roles)}, family, direct or {}, strict)


class Identification(unittest.TestCase):
    def test_direct_header_counts_respect_roles_and_all_forms(self):
        d = entry()['reading']
        cases = [dict(iri='x', prefixes={'premise': 'strict', 'conclusion': 'tolerant'})]
        rows = [dict(iri='x', type='positive', syntax=form, grammarCredited=True,
                     inputs={'premise': d, 'conclusion': d}) for form in (RDF, FS)]
        rows.append(dict(iri='x', type='consistency', syntax=FS, grammarCredited=True,
                         inputs={'premise': d}))
        self.assertEqual(audit['direct_summary'](rows, cases),
                         dict(inputs=4, checked=3, tasks=2, everyForm=1, supported=1))

    def test_absent_label_is_neither_a_failure_nor_a_match(self):
        text = result(entry(excluded=['QL']), QL='excluded')
        r = check(text, strict=True)
        self.assertFalse(r['errors'])
        self.assertEqual(r['labels'], {'agree': 2, 'unlabelled': 1})
        self.assertEqual(r['approved']['RL'], {'unlabelled': 1})
        self.assertEqual(r['extraReviewed']['RL'], {})
        self.assertEqual(r['byLabel']['unlabelled']['RL'], {'certified': 1})

    def test_positive_and_negative_disagreements(self):
        text = result(entry(excluded=['EL']), EL='excluded')
        self.assertEqual(check(text)['labels']['disagree'], 2)
        self.assertTrue(check(text, strict=True)['errors'])

    def test_missing_sibling_and_one_exclusion(self):
        roles = ((RDF, 'premise'), (RDF, 'conclusion'))
        text = result(entry(count=None), entry('conclusion', excluded=['QL']),
                      DL='pending', EL='pending', QL='excluded', RL='pending')
        r = check(text, roles, absent=['premise'])
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['QL'], {'agree': 1})
        self.assertEqual(r['all']['EL'], {'pending': 1})
        self.assertTrue(check(text, roles, absent=['premise'], strict=True)['errors'])
        self.assertTrue(check(text.replace('"EL": "pending"', '"EL": "certified"'),
                              roles, absent=['premise'])['errors'])

    def test_empty_missing_and_duplicate_inputs(self):
        for text in ('', result(), result(entry('conclusion')), result(entry(), entry()),
                     result(entry()) + '\n' + result(entry())):
            self.assertTrue(check(text)['errors'])

    def test_bare_input_and_serialisation_specific_goal(self):
        self.assertFalse(check(result(entry('input')), ((RDF, 'input'),))['errors'])
        roles = ((RDF, 'premise'), (RDF, 'nonConclusion'))
        r = check(result(entry(), entry('nonConclusion', excluded=['EL']), EL='excluded'), roles)
        self.assertFalse(r['errors'])
        self.assertEqual(r['labels']['disagree'], 2)
        self.assertEqual(r['tests'], 1)
        stream = io.StringIO()
        audit['write_tsv'](r, stream)
        row, = csv.DictReader(io.StringIO(stream.getvalue()), delimiter='\t')
        self.assertEqual(json.loads(row['inputs'])['RDFXML/nonConclusion']['EL'], 'excluded')

    def test_all_forms_use_the_same_readings_as_direct(self):
        roles = ((RDF, 'premise'), (FS, 'premise'))
        fs = entry(form=FS)
        direct = {('x', FS, 'premise'): dict(fs['reading'], keys=1)}
        self.assertFalse(check(result(entry(), fs), roles, direct)['errors'])
        changed = entry(form=FS, excluded=['RL'])
        self.assertTrue(check(result(entry(), changed, RL='excluded'), roles, direct)['errors'])
        self.assertTrue(check(result(entry()), roles, direct)['errors'])

    def test_reject_invalid_protocol_or_wrong_provenance(self):
        ok = result(entry())
        for line in (ok.replace('"iri": "x"', '"iri": "x", "iri": "x"'),
                     ok.replace('"iri": "x"', '"iri": "y"'),
                     ok.replace('"EL": "certified"', '"EL": "excluded"'),
                     ok.replace('"DL": "certified"', '"DL": true'),
                     ok.replace('PROFILE-FAMILY', 'PROFILE-FAMILY-extra'),
                     result(entry(count=2)), result(entry(count=None)), result(None),
                     'PROFILE-FAMILY []', 'PROFILE-FAMILY null'):
            self.assertTrue(check(line)['errors'])

    def test_order_independent_and_no_borrowing_other_task_labels(self):
        rows = [entry(), entry('conclusion', excluded=['QL'])]
        roles = ((RDF, 'conclusion'), (RDF, 'premise'))
        a = check(result(*rows, QL='excluded'), roles)
        b = check(result(*reversed(rows), QL='excluded'), roles)
        self.assertFalse(a['errors'])
        self.assertEqual(a, b)
        self.assertEqual(a['labels']['agree'], 2)

    def test_header_violation_loses_positive_credit_without_changing_family(self):
        fs = entry(form=FS, excluded=['QL'])
        direct = {('x', FS, 'premise'): dict(fs['reading'], keys=1)}
        roles = ((FS, 'premise'),)
        for policy, tolerant in [('tolerant', True), ('invalid', False)]:
            text = result(fs, QL='excluded') + '\n' + header(False, tolerant)
            r = check(text, roles, direct, prefix=policy)
            self.assertFalse(r['errors'])
            self.assertEqual(r['headerExcluded'], 1)
            self.assertEqual(r['labels']['agree'], 2)
            self.assertEqual(r['labelsWithHeaders'], {'agree': 1, 'disagree': 1, 'unlabelled': 1})
            self.assertEqual(r['cases'][0]['EL'], 'certified')
            self.assertTrue(check(text, roles, direct, prefix=policy, strict=True)['errors'])

    def test_prefix_inventory_rejects_missing_or_inconsistent_records(self):
        fs = entry(form=FS)
        direct = {('x', FS, 'premise'): dict(fs['reading'], keys=1)}
        for extra in ('', header(False), header(1), header() + '\n' + header(),
                      'PROFILE-PREFIX null', header().replace('"names": true', '"names": false')):
            r = check(result(fs) + '\n' + extra, ((FS, 'premise'),), direct, prefix='strict')
            self.assertTrue(r['errors'])

    def test_obstruction_refutes_even_when_a_reading_is_absent(self):
        unknown = dict.fromkeys(audit['LANGUAGES'], 'pending')
        log = result(entry(count=None), **unknown)
        r = check(log, absent=['premise'], evidence=obstruction(reason='assignment', both=True))
        self.assertFalse(r['errors'])
        self.assertEqual(r['labels']['pending'], 2)
        self.assertEqual(r['labelsReviewed'], {'disagree': 1, 'agree': 1, 'unlabelled': 1})
        self.assertEqual(r['reviewed']['EL'], {'disagree': 1})
        self.assertEqual(r['reviewed']['QL'], {'agree': 1})
        self.assertEqual(r['obstructions'], {'assignment': 1})
        self.assertEqual(check(log, absent=['premise'])['labelsReviewed']['pending'], 2)

    def test_alternative_table_five_coverage_is_preserved(self):
        log = result(entry(count=None), **dict.fromkeys(audit['LANGUAGES'], 'pending'))
        row = obstruction(reason='list', both=False, agreement=False)
        r = check(log, absent=['premise'], evidence=row)
        self.assertFalse(r['errors'])
        self.assertIs(r['cases'][0]['obstructions']['premise']['both'], False)
        self.assertEqual(r['blockedTests'], 1)

    def test_shared_input_must_have_the_same_reason_on_every_task(self):
        direct = {('x', RDF, 'premise'): None}
        text = result(entry(count=None), **dict.fromkeys(audit['LANGUAGES'], 'pending'))
        family = 'TABLE5-FAMILY ' + json.dumps(dict(iri='x', role='premise', agreement=True))

        def reason(task, why):
            return 'UNMAPPED-INPUT ' + json.dumps(dict(iri='x', role='premise', type=task, reason=why))

        def errors(profile, other='assignment'):
            log = '\n'.join([text, family, reason('ConsistencyTest', 'assignment'),
                             reason('PositiveEntailmentTest', other)])
            return check(log, direct=direct, absent=['premise'], evidence=profile)['errors']

        same = obstruction(reason='assignment', both=True)
        self.assertFalse(errors(same))
        self.assertTrue(errors(same, 'blankNode'))
        self.assertTrue(errors(obstruction()))
        self.assertTrue(errors(obstruction(reason='missingHeader', both=True)))
        self.assertTrue(errors(obstruction(reason='assignment', both=False, agreement=False)))

    def test_mapped_overlap_requires_matching_table_five_evidence(self):
        direct = {('x', RDF, 'premise'): dict(entry()['reading'], keys=1)}
        family = 'TABLE5-FAMILY ' + json.dumps(dict(iri='x', role='premise', agreement=True))
        log = result(entry()) + '\n' + family
        self.assertFalse(check(log, direct=direct)['errors'])
        self.assertTrue(check(log, direct=direct, evidence=obstruction(agreement=False))['errors'])
        self.assertTrue(check(result(entry()), direct=direct)['errors'])
        self.assertTrue(check(log + '\n' + family, direct=direct)['errors'])

    def test_known_type_failures_need_no_other_exclusion(self):
        log = result(entry(count=None), **dict.fromkeys(audit['LANGUAGES'], 'pending'))
        for reason in ('classAssignment', 'anonymousPropertyType'):
            r = check(log, absent=['premise'], evidence=obstruction(reason=reason, both=True))
            self.assertFalse(r['errors'])
            self.assertEqual(r['inputExcluded'], 1)
            self.assertEqual(r['excludedLabels']['QL'], {'agree': 1})
            self.assertEqual(r['excludedLabels']['EL'], {'disagree': 1})
            self.assertEqual(r['excludedLabels']['RL'], {'unlabelled': 1})

    def test_reject_malformed_and_contradictory_findings(self):
        for evidence in ('', obstruction() + '\n' + obstruction(), 'PROFILE-OBSTRUCTION []',
                         obstruction(reason='assignment', both=True), obstruction(both=False),
                         obstruction(role='input'), obstruction(route='imports')):
            self.assertTrue(check(result(entry()), evidence=evidence)['errors'])
        log = result(entry(count=None), **dict.fromkeys(audit['LANGUAGES'], 'pending'))
        for evidence in (obstruction(reason='syntax', both=True), obstruction(reason='unknown', both=True),
                         obstruction(reason='list', both=False), obstruction(reason='assignment', both=1),
                         obstruction(reason='missingHeader', both=True, agreement=False)):
            self.assertTrue(check(log, absent=['premise'], evidence=evidence)['errors'])


if __name__ == '__main__':
    unittest.main()
