#!/usr/bin/env python3
"""Protocol controls after syntax reconciliation. No fixture identifiers are needed."""
import csv
import io
import json
import runpy
import unittest
from pathlib import Path

audit = runpy.run_path(str(Path(__file__).with_name('owl-scope-audit.py')))
RDF, FS = 'RDFXML', 'FUNCTIONAL'
CONS, POS, NEG = 'ConsistencyTest', 'PositiveEntailmentTest', 'NegativeEntailmentTest'


def unit(task=CONS, form=FS, outcome='correct', required='arbitrary', mapped=True):
    result = dict(iri='x', type=task, id='X', status='Approved', evidence='sample',
                  outcome=outcome, requiredMap=required, mapped=mapped)
    return dict(result, normativeSyntax=[form], rdfXml=result if form == RDF else None,
                functional=result if form == FS else None)


def typing(covered=True, compatible=True, consistent=True):
    return dict(typed=covered and compatible, covered=covered, compatible=compatible, consistent=consistent)


def family(**fields):
    result = dict.fromkeys(audit['STRUCTURE'], True)
    result.update(fields)
    for group, terms in audit['CHECKS'].items():
        result[group] = all(result[k] for k in terms)
    return result


def record(needs=(), bad=(), role='premise', form=FS, count=1, grammar=None, checks=None, structure=None,
           annotations=(), annotation_grammar=True, excluded=()):
    if grammar is None:
        grammar = all(n == 'patterns' for n in needs)
    if checks is None:
        checks = typing()
    if structure is None:
        structure = family(typing=checks.get('typed', False))
    dl = ('excluded' if not structure.get('mandatory') or bad else
          'certified' if grammar and annotation_grammar else 'pending')
    m = dict(annotations=list(annotations), annotationGrammar=annotation_grammar, DL=dl)
    for p in ('EL', 'QL', 'RL'):
        m[p] = dict(restrictions=p not in excluded, status='excluded' if p in excluded else dl)
    reading = None if count is None else dict(
        axioms=count, requires=list(needs), rejectedXml=list(bad), grammar=grammar, typing=checks,
        family=structure, membership=m)
    return 'DIRECT-SCOPE ' + json.dumps(dict(iri='x', syntax=form, role=role, reading=reading))


class Scope(unittest.TestCase):
    def check(self, logs, units=None, strict=False):
        return audit['reconcile'](units or [unit()], '\n'.join(logs), strict)

    def test_empty_logical_input_can_have_annotation_obligations(self):
        log = record(count=0, annotations=[{'langtag': 'en'}], annotation_grammar=False, excluded=['QL'])
        r = self.check([log], strict=True)
        self.assertFalse(r['errors'])
        self.assertEqual(r['membership'][FS]['DL'], {'pending': 1})
        self.assertEqual(r['membership'][FS]['QL'], {'excluded': 1})
        self.assertEqual(r['all']['membership']['DL']['everyForm'], 0)
        self.assertTrue(audit['reconcile']([unit()], log, strict_dl=True)['errors'])

    def test_dl_and_profile_require_same_premise_and_goal(self):
        logs = [record(excluded=['RL']), record(role='conclusion', excluded=['EL'])]
        r = audit['reconcile']([unit(), unit(POS)], '\n'.join(logs), strict_dl=True)
        self.assertFalse(r['errors'])
        self.assertEqual({k: v['everyForm'] for k, v in r['all']['membership'].items()},
                         {'DL': 2, 'EL': 1, 'QL': 2, 'RL': 0})
        self.assertEqual(r['membership'][FS]['DL'], {'certified': 2})

    def test_positive_label_does_not_discharge_restrictions(self):
        cases = {'x': dict(profile=['EL'], negative={'profile': ['RL']})}
        r = audit['reconcile']([unit()], record(excluded=['EL']), cases=cases)
        self.assertFalse(r['errors'])
        self.assertEqual(r['byProfileLabel']['EL']['membership']['EL']['everyForm'], 0)
        self.assertEqual(r['membership'][FS]['RL'], {'certified': 1})

    def test_unsupported_annotations_leave_membership_open(self):
        logs = [record(annotations=['unsupported'], annotation_grammar=False),
                record(role='conclusion', structure=family(regular=False))]
        r = self.check(logs, [unit(POS)])
        self.assertFalse(r['errors'])
        self.assertEqual(r['membership'][FS]['DL'], {'pending': 1, 'excluded': 1})
        output = io.StringIO()
        audit['write_membership'](r, output)
        rows = list(csv.DictReader(io.StringIO(output.getvalue()), delimiter='\t'))
        self.assertEqual([(x['role'], x['DL'], x['QLRestrictions']) for x in rows],
                         [('conclusion', 'excluded', 'True'), ('premise', 'pending', 'True')])

    def test_xml_exclusion_is_distinct_from_pending(self):
        xml = '<a/>'
        rejected = record([{'xml': xml}], [xml])
        pending = record([{'xml': xml}])
        for log, result in [(rejected, 'excluded'), (pending, 'pending')]:
            r = self.check([log])
            self.assertFalse(r['errors'])
            self.assertEqual(r['membership'][FS]['DL'], {result: 1})

    def test_fail_closed_on_inconsistent_membership(self):
        line = record()
        for log in (line.replace('"DL": "certified"', '"DL": "excluded"'),
                    line.replace('"EL"', '"unknownProfile"'),
                    line.replace('"restrictions": true', '"restrictions": 1'),
                    line.replace('"status": "certified"', '"status": "pending"'),
                    line.replace('"annotationGrammar": true', '"annotationGrammar": false'),
                    record(annotations=[{'langtag': 'en'}]), record(annotations=['patterns']),
                    record(annotations=['unsupported', 'unsupported'], annotation_grammar=False)):
            self.assertTrue(self.check([log])['errors'], log)

    def test_labelled_profiles_overlap_and_omission_is_distinct(self):
        cases = {'x': dict(profile=['EL', 'QL'], negative={'profile': ['RL']})}
        r = audit['reconcile']([unit()], record(), cases=cases)
        self.assertFalse(r['errors'])
        self.assertEqual(r['readings'][0]['profiles'], {'EL': 'in', 'QL': 'in', 'RL': 'out'})
        self.assertEqual(r['byProfileLabel']['EL']['total'], 1)
        self.assertEqual(r['byProfileLabel']['QL']['total'], 1)
        self.assertEqual(r['all']['total'], 1)
        self.assertEqual(audit['profile_labels'](dict(profile=[], negative={}))['RL'], 'unlabelled')

    def test_premise_shared_across_tasks(self):
        r = self.check([record(), record(role='conclusion')], [unit(), unit(POS)], True)
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['credited'], 2)
        self.assertEqual(r['documents'], {'checked': 2})

    def test_typing_and_logical_scope_are_separate(self):
        logs = [record(checks=typing(False, False, False)), record(role='conclusion')]
        units = [unit(), unit(POS)]
        r = self.check(logs, units, True)
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['credited'], 2)
        self.assertEqual(r['typing'][FS], dict(total=2, unavailable=0, typed=1, covered=1,
                                               compatible=1, consistent=1))
        self.assertTrue(audit['reconcile'](units, '\n'.join(logs), strict_typing=True)['errors'])
        output = io.StringIO()
        audit['write_typing'](r, output)
        rows = list(csv.DictReader(io.StringIO(output.getvalue()), delimiter='\t'))
        self.assertEqual([(x['role'], x['typed']) for x in rows], [('conclusion', 'True'), ('premise', 'False')])

    def test_untyped_nonconclusion_affects_only_its_own_task(self):
        counter = 'NONCONCLUSION FUNCTIONAL x L4Factoidal.OWL.StructuralCheck.Evidence.singletonModel -'
        r = self.check([record(), record(role='nonConclusion', checks=typing(False, True, False)), counter],
                       [unit(), unit(NEG)])
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['typing'], dict(readings=1, everyForm=1, withGrammarAndLabel=1))

    def test_optional_declarations(self):
        r = audit['reconcile']([unit()], record(checks=typing(consistent=False)), strict_typing=True)
        self.assertFalse(r['errors'])
        self.assertEqual(r['typing'][FS]['consistent'], 0)
        # Declaring every property does not resolve an incompatible pair.
        r = self.check([record(checks=typing(compatible=False))])
        self.assertFalse(r['errors'])
        self.assertEqual(r['typing'][FS]['consistent'], 1)
        self.assertEqual(r['typing'][FS]['typed'], 0)

    def test_typing_protocol(self):
        for bad in (record(checks={}), record(checks=typing(False)), record(checks=typing(1)),
                    record(checks=dict(typing(), typed=False)), record(count=0, checks=typing(consistent=False)),
                    record().replace('"typing"', '"wrong"')):
            self.assertTrue(self.check([bad])['errors'])
        r = self.check([record(count=None)], [unit(outcome='unknown')])
        self.assertFalse(r['errors'])
        self.assertEqual(r['typing'][FS]['unavailable'], 1)
        output = io.StringIO()
        audit['write_typing'](r, output)
        row, = csv.DictReader(io.StringIO(output.getvalue()), delimiter='\t')
        self.assertEqual((row['typed'], row['compatible']), ('unavailable', ''))

    def test_missing_or_wrong_role(self):
        for logs in ([], [record(), record()], [record(), record(role='nonConclusion')],
                     [record(), record(role='conclusion', form=RDF)]):
            self.assertTrue(self.check(logs, [unit(), unit(POS)])['errors'])

    def test_recommendations_are_independent(self):
        s = family(uniqueNames=False, compatibleVersions=False)
        r = audit['reconcile']([unit()], record(structure=s), strict_structure=True)
        self.assertFalse(r['errors'])
        self.assertEqual(r['structure'][FS]['mandatory'], 1)
        self.assertEqual(r['structure'][FS]['uniqueNames'], 0)
        self.assertEqual(r['structure'][FS]['compatibleVersions'], 0)

    def test_family_protocol(self):
        for bad in ({}, family(headers=1), family(extra=True), dict(family(), mandatory=False),
                    dict(family(definitions=False), mandatory=True), family(typing=False)):
            with self.subTest(structure=bad):
                self.assertTrue(self.check([record(structure=bad)])['errors'])
        self.assertTrue(self.check([record(checks=typing(compatible=False), structure=family())])['errors'])

    def test_typed_root_with_untyped_import(self):
        row = unit(form=RDF)
        log = record(form=RDF, structure=family(typing=False))
        pair = 'FAMILY-UNIT ' + json.dumps(dict(iri='x', role='premise', keys=2, axioms=1))
        r = audit['reconcile']([row], pair + '\n' + log, strict_typing=True)
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['typing']['everyForm'], 1)
        self.assertEqual(r['all']['structure']['everyForm'], 0)
        self.assertEqual(r['structure'][RDF]['multipleSources'], 1)
        self.assertTrue(audit['reconcile']([row], pair + '\n' + log, strict_structure=True)['errors'])
        for keys in (1, True, 0, None):
            self.assertTrue(self.check([pair.replace('2', json.dumps(keys)), log], [row])['errors'])
        self.assertTrue(self.check([pair, pair, log], [row])['errors'])

    def test_family_all_roles_and_forms(self):
        for k in ('headers', 'annotationNames', 'entities', 'arity', 'ordering', 'topData', 'definitions'):
            logs = [record(), record(role='conclusion', structure=family(**{k: False}))]
            r = self.check(logs, [unit(), unit(POS)], True)
            self.assertFalse(r['errors'])
            self.assertEqual(r['all']['structure'], dict(readings=1, everyForm=1, withGrammarAndLabel=1))
            output = io.StringIO()
            audit['write_structure'](r, output)
            rows = list(csv.DictReader(io.StringIO(output.getvalue()), delimiter='\t'))
            self.assertEqual([(x['role'], x[k]) for x in rows], [('conclusion', 'False'), ('premise', 'True')])
        both = dict(unit(), normativeSyntax=[FS, RDF], rdfXml=unit(form=RDF)['rdfXml'])
        mapping = 'FAMILY-UNIT ' + json.dumps(dict(iri='x', role='premise', keys=1, axioms=1))
        r = self.check([mapping, record(form=RDF), record(structure=family(arity=False))], [both])
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['structure'], dict(readings=1, everyForm=0, withGrammarAndLabel=0))

    def test_structure_unavailable(self):
        units = [unit(outcome='unknown')]
        r = audit['reconcile'](units, record(count=None), strict_structure=True)
        self.assertEqual(len(r['errors']), 1)
        output = io.StringIO()
        audit['write_structure'](r, output)
        row, = csv.DictReader(io.StringIO(output.getvalue()), delimiter='\t')
        self.assertEqual((row['mandatory'], row['arity'], row['keys']), ('unavailable', '', ''))
        for k in ('global', 'closures', 'basic'):
            self.assertEqual(row[k], 'unavailable')

    def test_global_fields_and_conjunctions(self):
        for field in ('simple', 'regular', 'anonymous', 'topData', 'definitions', 'ordering'):
            s = family(**{field: False})
            result = audit['reconcile']([unit()], record(structure=s), strict_global=True,
                                        strict_closures=True, strict_structure=True)
            self.assertEqual(len(result['errors']), 3)
            self.assertEqual(result['all']['credited'], 1)
            self.assertEqual(result['all']['globals']['everyForm'], 0)
            self.assertEqual(result['all']['closures']['everyForm'], 0)
            self.assertEqual(result['all']['basic']['everyForm'], int(field in ('simple', 'regular', 'anonymous')))
            for k in ('global', 'closures', 'mandatory'):
                self.assertTrue(self.check([record(structure=dict(s, **{k: True}))])['errors'])

    def test_global_and_source_duties(self):
        s = family(arity=False, compatibleVersions=False)
        r = audit['reconcile']([unit()], record(structure=s), strict_global=True, strict_closures=True)
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['closures']['everyForm'], 1)
        self.assertEqual(r['all']['structure']['everyForm'], 0)
        for field in ('entities', 'typing'):
            t = typing(compatible=field != 'typing')
            r = audit['reconcile']([unit()], record(checks=t, structure=family(**{field: False})),
                                   strict_global=True, strict_closures=True)
            self.assertEqual(len(r['errors']), 1)
            self.assertEqual(r['all']['globals']['everyForm'], 1)
            self.assertEqual(r['all']['closures']['everyForm'], 0)

    def test_empty_and_unavailable_closures(self):
        self.assertFalse(self.check([record(count=0, structure=family(headers=False))])['errors'])
        for field in ('regular', 'arity', 'anonymous', 'entities'):
            self.assertTrue(self.check([record(count=0, structure=family(**{field: False}))])['errors'])
        r = audit['reconcile']([unit(outcome='unknown')], record(count=None),
                               strict_global=True, strict_closures=True)
        self.assertEqual(len(r['errors']), 2)

    def test_global_intersects_roles_and_forms(self):
        both = dict(unit(), normativeSyntax=[FS, RDF], rdfXml=unit(form=RDF)['rdfXml'])
        mapping = 'FAMILY-UNIT ' + json.dumps(dict(iri='x', role='premise', keys=1, axioms=1))
        r = self.check([mapping, record(form=RDF), record(structure=family(regular=False))], [both])
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['globals'], dict(readings=1, everyForm=0, withGrammarAndLabel=0))
        r = self.check([record(), record(role='conclusion', structure=family(anonymous=False))], [unit(), unit(POS)])
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['globals'], dict(readings=1, everyForm=1, withGrammarAndLabel=1))

    def test_malformed(self):
        line = record()
        for bad in (line.replace('DIRECT-SCOPE', 'DIRECT-SCOPE-BIS'), line.replace('"iri"', '"iri":"x","iri"'),
                    line.replace('"reading"', '"extra"'), line.replace('"requires": []', '"requires": {}'),
                    'DIRECT-SCOPE null', record(count=True), record(count=-1), record(['patterns'], count=0),
                    record(['unrecognised']), record(['patterns'] * 2), record([{'xml': 1}]),
                    record([{'langtag': ''}]), record([{'langtag': 'en', 'xml': 'x'}]),
                    record(bad=['<a/>']), record([{'xml': '<a/>'}], ['<a/>'] * 2)):
            with self.subTest(log=bad):
                self.assertTrue(self.check([bad])['errors'])

    def test_rejection_precedes_requirements(self):
        xml = '<a\n x="b"></a> '
        log = record([{'langtag': 'en'}, {'xml': xml}], [xml])
        r = self.check([log])
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['scope']['outside'], 1)
        self.assertEqual(r['all']['labelSupported'], 1)
        self.assertEqual(r['all']['credited'], 0)
        self.assertTrue(self.check([log], strict=True)['errors'])
        stream = io.StringIO()
        audit['write_tsv'](r, stream)
        stream.seek(0)
        row, = csv.DictReader(stream, delimiter='\t')
        self.assertEqual(json.loads(row['inputs'])['premise']['rejectedXml'], [xml])

    def test_condition_on_either_role(self):
        for role in ('premise', 'conclusion'):
            logs = [record(['patterns'] if s == role else [], role=s) for s in ('premise', 'conclusion')]
            r = self.check(logs, [unit(), unit(POS)])
            self.assertFalse(r['errors'])
            self.assertEqual(r['all']['credited'], int(role == 'conclusion'))
            self.assertEqual(r['documents'], {'checked': 1, 'conditional': 1})

    def test_conditions_from_certificates(self):
        for task in (CONS, POS):
            rows = [unit(t, required='finite-pattern' if task == t else 'arbitrary') for t in (CONS, POS)]
            r = self.check([record(), record(role='conclusion')], rows)
            self.assertFalse(r['errors'])
            self.assertEqual(r['all']['scope']['conditional'], 2 if task == CONS else 1)

    def test_scope_alone_never_supplies_label(self):
        for outcome, verdict in (('unknown', 'open'), ('wrong', 'rejected')):
            r = self.check([record()], [unit(outcome=outcome)])
            self.assertFalse(r['errors'])
            self.assertEqual(r['readings'][0]['verdict'], verdict)
            self.assertEqual(r['all']['credited'], 0)
        negative = [record(), record(role='nonConclusion'), 'NONCONCLUSION FUNCTIONAL x unavailable -']
        r = self.check(negative, [unit(NEG)])
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['credited'], 0)

    def test_unsupported_is_inconclusive(self):
        r = self.check([record(['unsupported'])])
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['scope']['unsupported'], 1)
        self.assertEqual(r['all']['credited'], 0)

    def test_grammar_support_requires_all_roles(self):
        # The premise is shared. Its support cannot fill a gap in the conclusion.
        units = [unit(), unit(POS)]
        for ok in (True, False):
            logs = [record(['patterns']), record([{'xml': '<a></a>'}], role='conclusion', grammar=ok)]
            r = audit['reconcile'](units, '\n'.join(logs), strict_grammars=True)
            self.assertEqual(bool(r['errors']), not ok)
            self.assertEqual(r['all']['credited'], 0)
            self.assertEqual(r['all']['grammars']['credited'], 1 + int(ok))
            self.assertEqual(r['all']['grammars']['allNormative'], 1 + int(ok))

    def test_incompatible_grammar_observations(self):
        for bad in (record(grammar=1), record(grammar=False), record(['patterns'], grammar=False),
                    record(['unsupported'], grammar=True), record([{'langtag': 'en'}], grammar=True),
                    record([{'xml': '<a/>'}], ['<a/>'], grammar=True),
                    record().replace('"grammar"', '"another"')):
            with self.subTest(row=bad):
                self.assertTrue(self.check([bad])['errors'])

    def test_checked_scope_cannot_fix_a_wrong_answer_or_missing_side(self):
        for units, logs in (([unit(outcome='wrong')], [record(['patterns'])]),
                            ([unit(POS)], [record(['patterns']), record(role='conclusion')])):
            r = self.check(logs, units)
            self.assertFalse(r['errors'])
            self.assertEqual(r['all']['grammars']['scope']['checked'], 1)
            self.assertEqual(r['all']['grammars']['credited'], 0)

    def test_grammar_side_certificate(self):
        r = self.check([record(), record(role='conclusion')],
                       [unit(required='finite-pattern'), unit(POS)])
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['grammars']['credited'], 2)
        self.assertEqual(r['all']['credited'], 0)
        stream = io.StringIO()
        audit['write_grammars'](r, stream)
        stream.seek(0)
        rows = list(csv.DictReader(stream, delimiter='\t'))
        self.assertEqual(len(rows), 2)
        self.assertTrue(all(json.loads(x['certificateNeeds']) == ['patterns'] for x in rows))

    def test_absent_inputs(self):
        self.assertTrue(self.check([record(count=None)])['errors'])
        logs = [record(count=None), record(role='conclusion')]
        self.assertTrue(self.check(logs, [unit(), unit(POS, outcome='unknown')])['errors'])

    def test_mapping_crosscheck(self):
        row = unit(form=RDF, outcome='unknown', mapped=False)
        family = 'FAMILY-UNIT ' + json.dumps(dict(iri='x', role='premise', keys=None, axioms=None))
        success = family.replace('null', '1')
        absent = record(form=RDF, count=None)
        r = self.check([family, absent], [row])
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['scope']['unavailable'], 1)
        for logs in ([absent], [success, absent], [success, record(form=RDF)],
                     [success, record(form=RDF, count=2)]):
            self.assertTrue(self.check(logs, [row])['errors'])

    def test_two_normative_forms(self):
        both = dict(unit(), normativeSyntax=[FS, RDF], rdfXml=unit(form=RDF)['rdfXml'])
        family = 'FAMILY-UNIT ' + json.dumps(dict(iri='x', role='premise', keys=1, axioms=1))
        r = self.check([record(['patterns']), record(form=RDF), family], [both])
        self.assertFalse(r['errors'])
        self.assertEqual(r['all']['tasks'], 1)
        self.assertEqual(r['all']['total'], 2)
        self.assertEqual(r['all']['anyNormative'], 1)
        self.assertEqual(r['all']['allNormative'], 0)
        self.assertEqual(r['all']['grammars']['allNormative'], 1)


if __name__ == '__main__':
    unittest.main()
