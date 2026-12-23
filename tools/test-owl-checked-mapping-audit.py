#!/usr/bin/env python3
"""Regression checks for the two independent Table 5 readings."""
import io
import json
import runpy
import sys
import unittest
import xml.etree.ElementTree as ET
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

audit = runpy.run_path(str(Path(__file__).with_name('owl-checked-mapping-audit.py')))
structural = audit['STRUCTURAL']
catalogue = audit['CATALOGUE']


def change(table, ident, task, reading, **updates):
    """Mutate a specific task in the checked mapping replay."""
    header, *rows = table.splitlines()
    fields = header.split('\t')
    for index, row in enumerate(rows):
        cells = row.split('\t')
        if (cells[0], cells[1], cells[3]) == (ident, task, reading):
            for column, value in updates.items():
                cells[fields.index(column)] = value
            rows[index] = '\t'.join(cells)
            return '\n'.join([header, *rows])
    raise AssertionError(f'Missing test row for {ident} {task} {reading}')


class CheckedMappingAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.census = catalogue['audit'](catalogue['DEFAULT'])
        cls.required = structural['inventory'](cls.census)
        cls.table, cls.baseline, cls.membership, cls.blocked = (
            audit[key].read_text(encoding='utf-8') for key in ('TABLE', 'BASELINE', 'MEMBERSHIP', 'BLOCKED'))
        cls.evidence = audit['document_evidence'](cls.required, cls.membership)
        cls.arity = audit['arity_documents'](ET.parse(catalogue['DEFAULT'] / 'all.rdf'))
        cls.states = audit['source_states'](cls.required, cls.evidence, cls.blocked, cls.arity)
        cls.pairs = structural['validated_rows'](cls.required, cls.baseline)

    def validate(self, table):
        return audit['validated_rows'](self.required, table, self.pairs, self.states)

    def test_stored_scores(self):
        report = audit['reconcile'](self.required, self.table, self.baseline, self.membership, self.blocked)
        self.assertEqual(set(report), {'iriOrBlank', 'anyObject'})
        expected = {
            ('universal', 'strict'): (336, 362, 298, 314),
            ('universal', 'tolerant'): (381, 387, 332, 337),
            ('fragments', 'strict'): (339, 365, 301, 317),
            ('fragments', 'tolerant'): (385, 391, 335, 340),
        }
        for reading, policies in report.items():
            recovered = 2 if reading == 'anyObject' else 0
            for (policy, prefix), counts in expected.items():
                groups = policies[policy][prefix]
                with self.subTest(reading=reading, policy=policy, prefix=prefix):
                    values = tuple(groups[g][k] for g in ('all', 'approved') for k in ('every', 'any'))
                    self.assertEqual(values, tuple(x + recovered for x in counts))
                    for group, total, errors, dissent in [('all', 411, 23, 1), ('approved', 350, 13, 0)]:
                        r = groups[group]
                        self.assertEqual((r['total'], r['errors']), (total, errors - recovered))
                        self.assertEqual((r['disagreements'], r['unpaired']), (dissent, 0))
                        self.assertEqual(r['every'] + r['errors'] + dissent + r['unknown'], total)
                        self.assertEqual(r['bySyntax']['RDFXML']['errors'], r['errors'])
                        self.assertEqual(r['bySyntax']['FUNCTIONAL']['errors'], 0)
                    forms = groups['all']['bySyntax']
                    self.assertEqual((forms['RDFXML']['total'], forms['FUNCTIONAL']['total']), (385, 103))
                    self.assertEqual(forms['FUNCTIONAL']['prefixBlocked'], 53 if prefix == 'strict' else 1)
                    self.assertEqual(forms['RDFXML']['unknown'], 3 if policy == 'universal' else 0)

    def test_arity_errors_are_role_specific(self):
        by_id = {(self.required[k][0], k[1], reading): roles
                 for (k, reading), roles in self.states.items() if 'mappedArity' in roles}
        expected = {
            ('WebOnt-I5.26-009', 'PositiveEntailmentTest'): ('mapped', 'mappedArity'),
            ('WebOnt-description-logic-206', 'ConsistencyTest'): ('mappedArity', 'n/a'),
            ('WebOnt-description-logic-206', 'PositiveEntailmentTest'): ('mappedArity', 'mapped'),
        }
        self.assertEqual(by_id, {(*task, r): roles for task, roles in expected.items() for r in audit['READINGS']})
        for (name, task, reading), (premise, goal) in by_id.items():
            role = 'goal' if goal == 'mappedArity' else 'premise'
            for bad in [{role: 'mapped'}, {role: 'list'}, dict(premise=goal, goal=premise),
                        dict(universal='unknown'), dict(fragments='false'),
                        dict(modelUniversal='true'), dict(modelFragments='unknown')]:
                with self.subTest(name=name, task=task, reading=reading, bad=bad), self.assertRaises(ValueError):
                    self.validate(change(self.table, name, task, reading, **bad))
        for reading in audit['READINGS']:
            with self.assertRaises(ValueError):
                self.validate(change(self.table, 'WebOnt-I5.26-009', 'ConsistencyTest', reading,
                                     premise='mappedArity', universal='error', fragments='error'))

    def test_arity_requires_xml_and_excluded_dl_source(self):
        # The old DL exclusion on its own leaves a mapped source.
        no_proof = audit['source_states'](self.required, self.evidence, self.blocked, set())
        for key, roles in self.states.items():
            self.assertEqual(no_proof[key], tuple('mapped' if r == 'mappedArity' else r for r in roles))
        for iri, role in self.arity:
            for label in ('certified', 'unavailable'):
                evidence = {**self.evidence, (iri, 'RDFXML', role): label}
                with self.subTest(iri=iri, label=label), self.assertRaisesRegex(ValueError, 'arity'):
                    audit['source_states'](self.required, evidence, self.blocked, self.arity)
            tree = ET.parse(catalogue['DEFAULT'] / 'all.rdf')
            case = next(n for n in tree.findall(catalogue['T'] + 'TestCase')
                        if n.get(catalogue['R'] + 'about') == iri)
            doc = case.find(catalogue['T'] + 'rdfXml' + role.capitalize() + 'Ontology')
            # Break one self-reference or one of the six repeated pairs.
            xml = ET.fromstring(doc.text)
            owl, rdf = catalogue['O'], catalogue['R']
            if role == 'conclusion':
                next(xml.iter(owl + 'equivalentClass')).set(rdf + 'nodeID', 'other')
            else:
                c40 = next(node for node in xml.findall(owl + 'Class')
                           if node.get(rdf + 'about') == 'http://oiled.man.example.net/test#C40')
                next(c40.iter(owl + 'intersectionOf'))[0].set(rdf + 'about', 'urn:other')
            doc.text = ET.tostring(xml, encoding='unicode')
            with self.subTest(iri=iri), self.assertRaisesRegex(ValueError, 'arity'):
                audit['arity_documents'](tree)

    def test_outstanding_by_role_and_form(self):
        report = audit['reconcile'](self.required, self.table, self.baseline, self.membership, self.blocked)
        group = report['anyObject']['fragments']['tolerant']['all']
        remaining = {(r['id'], r['type']): r for r in group['outstanding']}
        self.assertEqual(len(remaining), 24)
        self.assertEqual(len(remaining), len(group['outstanding']))
        keys = remaining['New-Feature-Keys-007', 'NegativeEntailmentTest']
        self.assertEqual(keys['forms'], {'RDFXML': 'matches', 'FUNCTIONAL': 'unknown'})
        self.assertEqual(keys['baselineDL']['FUNCTIONAL']['nonConclusion'], 'excluded')
        self.assertEqual(keys['mapping'], {'premise': 'mapped', 'nonConclusion': 'mapped'})
        conflict = remaining['FS2RDF-no-builtin-prefixes-ar', 'ConsistencyTest']
        self.assertEqual(conflict['prefix'], 'invalid')
        blocked = remaining['WebOnt-I5.5-005', 'PositiveEntailmentTest']
        self.assertEqual(blocked['mapping'], {'premise': 'missingHeader', 'conclusion': 'missingHeader'})
        arity = remaining['WebOnt-I5.26-009', 'PositiveEntailmentTest']
        self.assertEqual(arity['mapping'], {'premise': 'mapped', 'conclusion': 'mappedArity'})
        self.assertEqual(arity['baselineDL']['RDFXML']['conclusion'], 'excluded')
        self.assertEqual(arity['forms'], {'RDFXML': 'errors'})
        self.assertNotIn(('WebOnt-oneOf-004', 'ConsistencyTest'), remaining)
        for policies in report.values():
            for modes in policies.values():
                for groups in modes.values():
                    for group in groups.values():
                        self.assertEqual(len(group['outstanding']), group['total'] - group['every'])

    def test_inventory_and_metadata(self):
        header, row, *rest = self.table.splitlines()
        for bad in ('', self.table.replace('goal', 'conclusion', 1), '\n'.join([header, *rest]),
                    self.table + '\n' + row, self.table.replace(row, row + '\t'),
                    self.table.replace('Approved', 'Proposed', 1),
                    self.table.replace('WebOnt-oneOf-004', 'WebOnt-oneOf-003', 1),
                    self.table.replace('http://owl.semanticweb.org', 'urn:wrong', 1),
                    self.table.replace('\tConsistencyTest\t', '\tInconsistencyTest\t', 1),
                    self.table.replace('\tanyObject\t', '\tiriOrBlank\t', 1),
                    self.table.replace('\tiriOrBlank\t', '\tother\t', 1)):
            with self.subTest(bad=bad[:80]), self.assertRaises(ValueError):
                self.validate(bad)
        reordered = '\n'.join([header, *reversed(rest), row])
        self.assertEqual(self.validate(reordered), self.validate(self.table))

    def test_preserve_both_roles_and_list_obstructions(self):
        for reading in audit['READINGS']:
            for name, task, changes in [
                    ('WebOnt-I5.5-005', 'PositiveEntailmentTest', dict(goal='mapped')),
                    ('WebOnt-I5.5-005', 'PositiveEntailmentTest', dict(premise='unknown')),
                    ('WebOnt-I5.5-005', 'ConsistencyTest', dict(goal='missingHeader')),
                    ('New-Feature-ObjectPropertyChain-001', 'PositiveEntailmentTest',
                     dict(premise='assignment', goal='mapped')),
                    ('New-Feature-Rational-002', 'InconsistencyTest', dict(premise='list')),
                    ('New-Feature-Rational-003', 'ConsistencyTest', dict(premise='mapped')),
                    ('New-Feature-Rational-003', 'ConsistencyTest', dict(universal='unknown')),
                    ('New-Feature-Rational-003', 'ConsistencyTest', dict(fragments='true')),
                    ('New-Feature-Rational-003', 'ConsistencyTest', dict(modelUniversal='false')),
                    ('New-Feature-Rational-003', 'ConsistencyTest', dict(modelFragments='unknown'))]:
                with self.subTest(reading=reading, name=name, changes=changes), self.assertRaises(ValueError):
                    self.validate(change(self.table, name, task, reading, **changes))

    def test_sensitivity_of_oneof_premise(self):
        for task in ('ConsistencyTest', 'PositiveEntailmentTest'):
            for reading, bad in [('iriOrBlank', dict(premise='mapped')), ('anyObject', dict(premise='list')),
                                 ('anyObject', dict(fragments='unknown')), ('anyObject', dict(universal='error')),
                                 ('anyObject', dict(modelUniversal='false')),
                                 ('anyObject', dict(modelFragments='unknown'))]:
                with self.subTest(task=task, reading=reading, bad=bad), self.assertRaises(ValueError):
                    self.validate(change(self.table, 'WebOnt-oneOf-004', task, reading, **bad))

    def test_mapped_roles_preserve_raw_answers_and_models(self):
        for reading in audit['READINGS']:
            for column in ('universal', 'fragments', 'modelUniversal', 'modelFragments'):
                with self.subTest(reading=reading, column=column), self.assertRaises(ValueError):
                    self.validate(change(self.table, 'bnode2somevaluesfrom', 'PositiveEntailmentTest',
                                         reading, **{column: 'false'}))
            for value in ('error', 'false', 'unknown'):
                with self.subTest(reading=reading, value=value), self.assertRaises(ValueError):
                    self.validate(change(self.table, 'WebOnt-description-logic-909', 'InconsistencyTest',
                                         reading, universal=value, fragments=value))

    def test_obstruction_inputs(self):
        # Enforce the non-conclusion column separately from the conclusion.
        header, first, *rest = self.blocked.splitlines()
        for bad in (self.blocked + '\n' + first, '\n'.join([header, *rest]),
                    self.blocked.replace('nonConclusion', 'conclusion'),
                    self.blocked.replace('\t\tassignment\t\t', '\t\t\tassignment\t', 1),
                    self.blocked.replace('\tmissingHeader\tmissingHeader\t', '\tmissingHeader\t\t', 1),
                    self.blocked.replace('\tlistNoSequence\t', '\tlist\t', 1),
                    self.blocked.replace('\tlistNoSequence\t', '\tmappedArity\t', 1),
                    self.blocked.replace('\tblocked\tcorrect\t\t', '\tblocked\tblocked\t\t', 1)):
            with self.subTest(bad=bad[:80]), self.assertRaises(ValueError):
                audit['source_states'](self.required, self.evidence, bad, self.arity)
        bad = self.membership.replace('\t\tunavailable\t', '\t1\tcertified\t', 1)
        with self.assertRaises(ValueError):
            audit['source_states'](self.required, audit['document_evidence'](self.required, bad),
                                   self.blocked, self.arity)

    def test_missing_source_without_an_obstruction_is_unknown(self):
        task = 'PositiveEntailmentTest'
        name = 'WebOnt-I5.26-009'
        # The stored excluded reading has a source. An independent reader
        # might fail to find it without establishing an obstruction.
        before = f'{name}\tRDFXML\tconclusion\tApproved\t1\texcluded'
        after = f'{name}\tRDFXML\tconclusion\tApproved\t\tunavailable'
        evidence = audit['document_evidence'](self.required, self.membership.replace(before, after))
        without_goal = {(iri, role) for iri, role in self.arity if role != 'conclusion'}
        states = audit['source_states'](self.required, evidence, self.blocked, without_goal)
        table = self.table
        for reading in audit['READINGS']:
            with self.assertRaises(ValueError):
                self.validate(change(self.table, name, task, reading, goal='unknown'))
            table = change(table, name, task, reading, goal='unknown', universal='unknown', fragments='unknown')
        audit['validated_rows'](self.required, table, self.pairs, states)
        for answer, model in [('true', 'true'), ('error', 'n/a')]:
            bad = change(table, name, task, 'anyObject', universal=answer, modelUniversal=model)
            with self.assertRaisesRegex(ValueError, 'without a mapped source'):
                audit['validated_rows'](self.required, bad, self.pairs, states)

    def test_error_and_other_form_match(self):
        # Any-form matches can overlap errors, whereas every-form matches cannot.
        iri, task = 'urn:example', 'ConsistencyTest'
        rdf, fs = (iri, task, 'RDFXML'), (iri, task, 'FUNCTIONAL')
        required = {rdf: ('demo', 'Approved', 'n/a'), fs: ('demo', 'Approved', 'strict')}
        rows = {rdf: {'universal': ('error', 'n/a')}, fs: {'universal': ('true', 'n/a')}}
        r = audit['score'](required, rows, 'universal', 'strict', False)
        self.assertEqual((r['total'], r['any'], r['every'], r['errors'], r['unknown']), (1, 1, 0, 1, 0))

    def test_strict_gate_and_json(self):
        for strict in (False, True):
            args = ['audit', '--json', '--table', str(audit['TABLE'])]
            if strict:
                args.append('--strict')
            output = io.StringIO()
            with patch.dict(catalogue, audit=lambda _: self.census), patch.object(sys, 'argv', args), \
                    redirect_stdout(output):
                self.assertEqual(audit['main'](), int(strict))
            report = json.loads(output.getvalue())
            self.assertEqual(report['anyObject']['fragments']['tolerant']['all']['every'], 387)
        errors = io.StringIO()
        args = ['audit', '--table', str(audit['BLOCKED'])]
        with patch.dict(catalogue, audit=lambda _: self.census), patch.object(sys, 'argv', args), \
                redirect_stderr(errors):
            self.assertEqual(audit['main'](), 1)
        self.assertIn('malformed header', errors.getvalue())


if __name__ == '__main__':
    unittest.main()
