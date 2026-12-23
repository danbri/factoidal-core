#!/usr/bin/env python3
"""Negative controls for the OWL catalogue audit. Requires a built l4owl-probe."""
import contextlib
import csv
import io
import json
import tempfile
import runpy
import subprocess
import sys
import unittest
import xml.etree.ElementTree as ET
from fractions import Fraction
from pathlib import Path
from urllib.parse import urljoin

gate = runpy.run_path(str(Path(__file__).with_name('check-owl-compatibility.py')))
audit = gate['INVENTORY']


class ProbeDiagnostics(unittest.TestCase):
    def test_counts(self):
        text = 'HARNESS-DIAG-OWL TOTAL: units=10 cap_hits=4 parse_failures=0 wall_ms=320'
        self.assertEqual(gate['diagnostics'](text, 'OWL TOTAL', 10),
                         dict(units=10, cap_hits=4, parse_failures=0))
        for bad in [text + ' cap_hits=0', text + '\n' + text, text.replace('units=10', 'units=9'),
                    text.replace('4', '-1'), text.replace('parse_failures=0', ''),
                    text.replace('4', '4.5')]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                gate['diagnostics'](bad, 'OWL TOTAL', 10)

    def test_diagnostics_fail_both_modes_and_leave_results(self):
        # Isolate the diagnostics from the fixture scores.
        scores = {name: dict(total=n, **{'pass': n, 'fail': 0}) for name, n in gate['FLOORS'].items()}
        for regression in (False, True):
            for field in ('cap_hits', 'parse_failures', None):
                counts = dict(units=699, cap_hits=0, parse_failures=0)
                if field:
                    counts[field] = 1
                report = dict(scores=scores, diagnostics={'rdf': counts},
                              experimentalApprovedWithoutRequiredModel=0,
                              experimentalRefutationAll={'unchecked': 0})
                with tempfile.TemporaryDirectory() as folder, contextlib.redirect_stdout(io.StringIO()):
                    code = gate['evaluate'](Path(folder), report, regression)
                    saved = json.loads((Path(folder) / 'summary.json').read_text())
                self.assertEqual(code, int(field is not None))
                self.assertEqual(saved['scores'], scores)
                self.assertEqual(saved['diagnostics']['rdf'], counts)
                self.assertEqual(saved['regressions'], [f'rdf {field}=1'] if field else [])


class RdfRuleCatalogue(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.census = audit['audit'](audit['DEFAULT'])
        path = Path(__file__).resolve().parents[1] / 'docs/test-results/owl-rdf-rule-transfer.tsv'
        cls.lines = path.read_text(encoding='utf-8').splitlines()

    def review(self, lines):
        return audit['reconcile_rdf_rules'](self.census, '\n'.join(lines))

    def test_inventory(self):
        result = self.review([self.lines[0], *reversed(self.lines[1:])])
        self.assertEqual(result['errors'], [])
        self.assertEqual(len(result['units']), 699)
        errors = self.review([*self.lines[:1], self.lines[2], *self.lines[2:]])['errors']
        self.assertTrue(any('duplicate RDF-Based' in e for e in errors))
        self.assertTrue(any('Missing RDF-Based' in e for e in errors))

    def test_polarity_and_provenance(self):
        for task, index, value in [
                ('ConsistencyTest', 0, 'incorrect identifier'),
                ('InconsistencyTest', 2, 'incorrect status'),
                ('PositiveEntailmentTest', 5, 'urn:unknown'),
                ('PositiveEntailmentTest', 4, 'RL clash'),
                ('PositiveEntailmentTest', 4, 'membership contradiction'),
                ('InconsistencyTest', 4, 'implication'),
                ('NegativeEntailmentTest', 3, 'correct'),
                ('ConsistencyTest', 4, 'implication'),
                ('ConsistencyTest', 4, 'no normative RDF/XML')]:
            with self.subTest(task=task, index=index, value=value):
                lines = self.lines.copy()
                n = next(n for n, line in enumerate(lines)
                         if line.split('\t')[1] == task and 'no normative RDF/XML' not in line
                         and (task not in ('PositiveEntailmentTest', 'InconsistencyTest')
                              or line.split('\t')[3] == 'correct'))
                fields = lines[n].split('\t')
                fields[index] = value
                lines[n] = '\t'.join(fields)
                self.assertTrue(self.review(lines)['errors'])

    def test_paired_expectations(self):
        folder = Path(__file__).resolve().parents[1] / 'docs/test-results'
        lines = (folder / 'owl-rdf-first-omission.tsv').read_text(encoding='utf-8').splitlines()
        self.assertEqual(lines[0], 'id\tstatus\tiri')
        pairs = [line.split('\t') for line in lines[1:]]
        iris = {iri for _, _, iri in pairs}
        self.assertEqual(len(pairs), len(iris))
        self.assertEqual(len(iris), 8)
        self.assertEqual(sum(status == 'Approved' for _, status, _ in pairs), 3)
        units = self.review(self.lines)['units']
        for ident, status, iri in pairs:
            case = self.census['cases'][iri]
            self.assertEqual((ident, [status]), (case['id'], case['status']))
            self.assertIn('RDF-BASED', case['semantics'])
            self.assertIn('RDFXML', case['normativeSyntax'])
            for task in ('ConsistencyTest', 'PositiveEntailmentTest'):
                self.assertIn(task, case['units'])
                self.assertEqual([u['outcome'] for u in units
                                  if u['iri'] == iri and u['type'] == task], ['unknown'])
        examples = (folder / 'owl-rdf-example-models.tsv').read_text(encoding='utf-8')
        results = audit['reconcile_rdf_rules'](self.census, examples, examples=True)
        disagreements = {u['iri'] for u in results['units'] if u['outcome'] == 'disagreement'}
        self.assertLess(disagreements, iris)

        # Cross-check these particular documents independently. This is
        # an XML syntax check for the two list spellings in the fixtures.
        # The separate Lean theorems handle the semantic argument.
        rdf, test = audit['R'], audit['T']

        def has_list(source):
            doc = ET.fromstring(source)
            return any(node.tag == rdf + 'first' or
                       (node.get(rdf + 'parseType') == 'Collection' and len(node))
                       for node in doc.iter())

        candidates = set()
        for element in ET.parse(audit['DEFAULT'] / 'all.rdf').getroot():
            iri = element.get(rdf + 'about')
            case = self.census['cases'].get(iri)
            if not case or 'RDF-BASED' not in case['semantics'] or 'RDFXML' not in case['normativeSyntax']:
                continue
            if not {'ConsistencyTest', 'PositiveEntailmentTest'}.issubset(case['units']):
                continue
            premise = element.findtext(test + 'rdfXmlPremiseOntology')
            conclusion = element.findtext(test + 'rdfXmlConclusionOntology')
            if not has_list(premise) and has_list(conclusion):
                candidates.add(iri)
        self.assertEqual(candidates, iris)

    def test_float_restriction_fixture(self):
        # Check the XML behind the graph in FloatingFacetTests.lean.
        # This guards the transcription, independently of graph parsing.
        rdf, test = audit['R'], audit['T']
        owl = '{http://www.w3.org/2002/07/owl#}'
        rdfs = '{http://www.w3.org/2000/01/rdf-schema#}'
        xsd = 'http://www.w3.org/2001/XMLSchema#'
        dt = {rdf + 'datatype': xsd + 'float'}
        documents = []
        for element in ET.parse(audit['DEFAULT'] / 'all.rdf').getroot():
            case = self.census['cases'].get(element.get(rdf + 'about'))
            if not case or 'RDF-BASED' not in case['semantics'] or 'RDFXML' not in case['normativeSyntax']:
                continue
            for field in ('rdfXmlPremiseOntology', 'rdfXmlConclusionOntology'):
                source = element.findtext(test + field)
                if source and 'withRestrictions' in source:
                    doc = ET.fromstring(source)
                    if doc.find('.//' + owl + 'withRestrictions') is not None:
                        documents.append((case, field, doc))
        (case, field, root), = documents
        self.assertEqual((case['id'], case['status'], case['units'], field),
                         ('Datatype-Float-Discrete-001', ['Approved'], ['InconsistencyTest'],
                          'rdfXmlPremiseOntology'))
        self.assertEqual([(node.tag, node.attrib, len(node), (node.text or '').strip())
                          for node in root.iter()], [
            (rdf + 'RDF', {'{http://www.w3.org/XML/1998/namespace}base':
                           'http://example.org/ontology/'}, 3, ''),
            (owl + 'Ontology', {}, 0, ''),
            (owl + 'DatatypeProperty', {rdf + 'about': 'dp'}, 0, ''),
            (rdf + 'Description', {rdf + 'about': 'a'}, 1, ''),
            (rdf + 'type', {}, 1, ''),
            (owl + 'Restriction', {}, 2, ''),
            (owl + 'onProperty', {rdf + 'resource': 'dp'}, 0, ''),
            (owl + 'someValuesFrom', {}, 1, ''),
            (rdfs + 'Datatype', {}, 2, ''),
            (owl + 'onDatatype', {rdf + 'resource': xsd + 'float'}, 0, ''),
            (owl + 'withRestrictions', {rdf + 'parseType': 'Collection'}, 2, ''),
            (rdf + 'Description', {}, 1, ''),
            ('{' + xsd + '}minExclusive', dt, 0, '0.0'),
            (rdf + 'Description', {}, 1, ''),
            ('{' + xsd + '}maxExclusive', dt, 0, '1.401298464324817e-45'),
        ])
        # Leading or trailing whitespace is significant for a literal.
        for bound in root.iter():
            if bound.attrib == dt:
                self.assertEqual(bound.text, bound.text.strip())

    def test_example_map_is_separate(self):
        path = Path(__file__).resolve().parents[1] / 'docs/test-results/owl-rdf-example-models.tsv'
        table = path.read_text(encoding='utf-8')
        review = audit['reconcile_rdf_rules']
        examples = review(self.census, table, examples=True)
        self.assertEqual(examples['errors'], [])
        self.assertEqual(examples['rdfOutcomes'], dict(example=76, disagreement=4, unknown=619))
        self.assertEqual(examples['rdfEvidence']['example model'], 74)
        self.assertEqual(examples['rdfEvidence']['example countermodel'], 6)
        self.assertTrue(review(self.census, table)['errors'])
        self.assertTrue(review(self.census, '\n'.join(self.lines), examples=True)['errors'])
        for forged in [table.replace('\texample\t', '\tcorrect\t', 1),
                       table.replace('\tdisagreement\t', '\texample\t', 1),
                       table.replace('\tdisagreement\texample countermodel\t',
                                     '\tdisagreement\texample model\t', 1),
                       table.replace('\texample\t', '\tdisagreement\t', 1),
                       table.replace('\texample model\t', '\texample countermodel\t', 1)]:
            self.assertTrue(review(self.census, forged, examples=True)['errors'])

    def test_unknown_cannot_become_proof(self):
        for task in ('ConsistencyTest', 'NegativeEntailmentTest'):
            lines = self.lines.copy()
            n = next(n for n, line in enumerate(lines) if line.split('\t')[1] == task)
            fields = lines[n].split('\t')
            fields[3:5] = ['correct', 'implication']
            lines[n] = '\t'.join(fields)
            self.assertTrue(self.review(lines)['errors'])


class RdfJointCatalogue(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.census = audit['audit'](audit['DEFAULT'])
        cls.folder = Path(__file__).resolve().parents[1] / 'docs/test-results'
        cls.rules = (cls.folder / 'owl-rdf-rule-transfer.tsv').read_text(encoding='utf-8')
        cls.examples = (cls.folder / 'owl-rdf-example-models.tsv').read_text(encoding='utf-8')
        cls.joint = (cls.folder / 'owl-rdf-joint-models.tsv').read_text(encoding='utf-8')
        # Controlled responses on real task keys, without inheriting
        # any proofs from the rule or substitute-map replay.
        wanted = {
            ('ConsistencyTest', 'Approved'): ('joint', 'joint model'),
            ('NegativeEntailmentTest', 'Proposed'): ('joint', 'joint countermodel'),
            ('InconsistencyTest', 'Proposed'): ('disagreement', 'joint model'),
            ('PositiveEntailmentTest', 'Approved'): ('disagreement', 'joint countermodel'),
        }
        lines = cls.rules.splitlines()
        cls.conflict = next(i for i, line in enumerate(lines)
                            if '\tPositiveEntailmentTest\tApproved\tcorrect\t' in line)
        for i in range(1, len(lines)):
            fields = lines[i].split('\t')
            if fields[3] == 'correct':
                fields[3:5] = ['unknown', 'no evidence']
            elif fields[4] == 'no evidence' and tuple(fields[1:3]) in wanted:
                fields[3:5] = wanted.pop(tuple(fields[1:3]))
            lines[i] = '\t'.join(fields)
        cls.lines = lines
        cls.table = '\n'.join(lines)

    def test_joint_polarity_and_provenance(self):
        check = audit['reconcile_rdf_rules']
        result = check(self.census, self.table, joint=True)
        self.assertEqual(result['errors'], [])
        self.assertTrue(result['jointMap'])
        self.assertFalse(result['exampleMap'])
        self.assertEqual(result['rdfOutcomes'], dict(joint=2, disagreement=2, unknown=695))
        self.assertEqual(result['rdfEvidence']['joint model'], 2)
        self.assertEqual(result['rdfEvidence']['joint countermodel'], 2)
        self.assertTrue(check(self.census, self.table)['errors'])
        self.assertTrue(check(self.census, self.table, examples=True)['errors'])
        with self.assertRaises(ValueError):
            check(self.census, self.table, examples=True, joint=True)
        for forged in [self.rules, self.examples, self.table.replace('\tjoint\t', '\texample\t', 1),
                       self.table.replace('joint model', 'example model', 1),
                       self.table.replace('joint countermodel', 'example countermodel', 1),
                       self.table.replace('\tjoint\t', '\tdisagreement\t', 1),
                       self.table.replace('\tdisagreement\t', '\tjoint\t', 1),
                       self.table.replace('joint model', 'joint countermodel', 1),
                       self.table.replace('disagreement\tjoint countermodel', 'disagreement\tjoint model', 1),
                       self.table.replace('\tApproved\t', '\tProposed\t', 1),
                       self.table.replace('no normative RDF/XML', 'no evidence', 1)]:
            self.assertTrue(check(self.census, forged, joint=True)['errors'])

    def test_integer_range_also_needs_a_model_of_the_goal(self):
        method = 'joint integer range countermodel'
        rows = [u for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')
                if u['evidence'] == method]
        self.assertEqual([(u['id'], u['type'], u['status'], u['outcome']) for u in rows],
                         [('WebOnt-I5.8-007', 'NegativeEntailmentTest', 'Approved', 'joint')])
        combine = audit['reconcile_rdf_combined']
        bare = combine(self.census, self.rules, self.joint.replace(method, 'joint countermodel'))
        self.assertFalse(bare['errors'])
        self.assertEqual([(u['id'], u['role']) for u in bare['rdfMissingModels']],
                         [('WebOnt-I5.8-007', 'non-conclusion')])
        wrong = self.joint.replace(method, 'joint projected countermodel')
        self.assertTrue(combine(self.census, self.rules, wrong)['errors'])

    def test_qualified_and_resource_countermodels(self):
        rows = {(u['id'], u['type']): (u['outcome'], u['evidence'])
                for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')}
        qualified = 'New-Feature-ObjectQCR-002'
        self.assertEqual(rows[qualified, 'ConsistencyTest'], ('joint', 'joint qualified model'))
        self.assertEqual(rows[qualified, 'PositiveEntailmentTest'],
                         ('disagreement', 'joint qualified countermodel'))
        self.assertNotIn('joint qualified countermodel', audit['JOINT_WITH_GOAL_MODEL'])
        for case, method in [('WebOnt-someValuesFrom-002', 'joint existential countermodel'),
                             ('WebOnt-Ontology-003', 'joint absent ontology countermodel'),
                             ('WebOnt-allValuesFrom-002', 'joint universal restriction countermodel')]:
            with self.subTest(case=case):
                self.assertEqual(rows[case, 'NegativeEntailmentTest'], ('joint', method))
                bare = self.joint.replace(method, 'joint countermodel')
                report = audit['reconcile_rdf_combined'](self.census, self.rules, bare)
                self.assertFalse(report['errors'])
                self.assertEqual([(u['id'], u['role']) for u in report['rdfMissingModels']],
                                 [(case, 'non-conclusion')])

    def test_combined_counts(self):
        lines = self.joint.splitlines()
        reversed_rows = '\n'.join([lines[0], *reversed(lines[1:])])
        report = audit['reconcile_rdf_combined'](self.census, self.rules, reversed_rows)
        self.assertEqual(report['errors'], [])
        self.assertEqual(report['rdfCombined'], dict(
            all=dict(total=699, rules=170, joint=341, intersection=0, matches=511,
                     disagreements=34, unknown=154),
            approved=dict(total=500, rules=139, joint=246, intersection=0, matches=385,
                          disagreements=23, unknown=92)))
        self.assertEqual(report['rdfObligations'], dict(
            all=dict(covered=511, unpaired=0, outstanding=188),
            approved=dict(covered=385, unpaired=0, outstanding=115)))
        self.assertEqual(report['rules']['rdfOutcomes']['correct'], 170)
        self.assertEqual(report['rdfPositive'], dict(
            all=dict(matches=132, withPremiseModel=132, unpaired=0),
            approved=dict(matches=100, withPremiseModel=100, unpaired=0)))
        self.assertEqual(report['rdfNegative'], dict(
            all=dict(matches=15, withConclusionModel=15, unpaired=0),
            approved=dict(matches=7, withConclusionModel=7, unpaired=0)))
        self.assertEqual(report['rules']['rdfEvidence']['vocabulary'], 2)
        for method, count in {'boolean class': 8, 'enumeration consequence': 3,
                              'property chain': 4, 'blank node substitution': 2,
                              'existential witness': 3, 'enumerated classes': 1,
                              'membership contradiction': 21}.items():
            self.assertEqual(report['rules']['rdfEvidence'][method], count)
        self.assertEqual(report['joint']['rdfEvidence']['joint model'], 109)
        self.assertEqual(report['joint']['rdfEvidence']['joint countermodel'], 3)
        self.assertEqual(report['joint']['rdfEvidence']['joint projected countermodel'], 1)
        self.assertEqual(report['rdfUnresolved'], {
            'non-resource term': 81, 'no evidence': 34, 'no normative RDF/XML': 26,
            'import context': 12, 'premise parse': 1,
        })
        self.assertEqual(sum(report['rdfUnresolved'].values()), report['rdfCombined']['all']['unknown'])

    def test_projected_refutations_only_discharge_their_own_inconsistency_tasks(self):
        combine = audit['reconcile_rdf_combined']
        full = combine(self.census, self.rules, self.joint)
        methods = {'joint cardinality comparison', 'joint local maximum',
                   'joint integer capacity', 'joint inverse singleton',
                   'joint disjoint requirements', 'joint asserted membership',
                   'joint functional XML', 'joint finite growth', 'joint inverse product'}
        proofs = [r for r in full['joint']['units'] if r['evidence'] in methods]
        self.assertEqual({(r['type'], r['outcome']) for r in proofs},
                         {('InconsistencyTest', 'joint')})
        self.assertEqual({r['id'] for r in proofs if r['status'] != 'Approved'},
                         {'WebOnt-I5.8-001', 'WebOnt-I5.8-003', 'WebOnt-description-logic-910',
                          'Footnote-not-about-self', 'WebOnt-disjointWith-010'})
        self.assertFalse(any(r['type'] == 'InconsistencyTest' and r['evidence'] == 'non-resource term'
                             for r in full['joint']['units']))
        altered = self.joint
        for method in methods:
            altered = altered.replace(f'\tjoint\t{method}\t', '\tunknown\tnon-resource term\t')
        prior = combine(self.census, self.rules, altered)
        self.assertEqual(prior['errors'], [])
        for scope, delta in [('all', 50), ('approved', 45)]:
            self.assertEqual(prior['rdfObligations'][scope]['covered'] + delta,
                             full['rdfObligations'][scope]['covered'])
            self.assertEqual(prior['rdfCombined'][scope]['unknown'],
                             full['rdfCombined'][scope]['unknown'] + delta)
        for field in ('rdfPositive', 'rdfNegative', 'rdfMissingModels'):
            self.assertEqual(prior[field], full[field])

    def test_membership_proofs_only_discharge_their_own_inconsistency_tasks(self):
        combine = audit['reconcile_rdf_combined']
        full = combine(self.census, self.rules, self.joint)
        self.assertEqual(full['errors'], [])
        proofs = [r for r in full['rules']['units'] if r['evidence'] == 'membership contradiction']
        self.assertEqual(len(proofs), 21)
        self.assertEqual({(r['type'], r['status'], r['outcome']) for r in proofs},
                         {('InconsistencyTest', 'Approved', 'correct')})
        altered = self.rules.replace('\tcorrect\tmembership contradiction\t',
                                     '\tunknown\tno evidence\t')
        prior = combine(self.census, altered, self.joint)
        self.assertEqual(prior['errors'], [])
        for scope in ('all', 'approved'):
            self.assertEqual(prior['rdfObligations'][scope]['covered'] + len(proofs),
                             full['rdfObligations'][scope]['covered'])
            self.assertEqual(prior['rdfCombined'][scope]['unknown'],
                             full['rdfCombined'][scope]['unknown'] + len(proofs))
        for field in ('rdfPositive', 'rdfNegative', 'rdfMissingModels'):
            self.assertEqual(prior[field], full[field])

    def test_mandatory_model_roles(self):
        combine = audit['reconcile_rdf_combined']
        report = combine(self.census, self.rules, self.joint)
        rows = report['rdfMissingModels']
        self.assertEqual(len(rows), report['rdfObligations']['all']['unpaired'])
        self.assertEqual(len({(row['iri'], row['type']) for row in rows}), len(rows))
        self.assertEqual(sum(row['status'] == 'Approved' for row in rows),
                         report['rdfObligations']['approved']['unpaired'])
        self.assertEqual(rows, [])
        # Withdraw only the model. The existing implication must
        # survive, and the premise obligation must become visible.
        lines = self.joint.splitlines()
        old, = [line for line in lines if line.startswith('WebOnt-I4.5-001\tConsistencyTest\t')]
        self.assertIn('\tjoint\tjoint singleton model\t', old)
        altered = old.replace('\tjoint\tjoint singleton model\t', '\tunknown\tno evidence\t')
        partial = self.joint.replace(old, altered)
        prior = combine(self.census, self.rules, partial)
        self.assertFalse(prior['errors'])
        unit, = prior['rdfMissingModels']
        self.assertEqual((unit['id'], unit['role'], unit['type'], unit['answerEvidence']),
                         ('WebOnt-I4.5-001', 'premise', 'PositiveEntailmentTest', 'implication'))
        for scope in ('all', 'approved'):
            self.assertEqual(prior['rdfPositive'][scope]['matches'], report['rdfPositive'][scope]['matches'])
            self.assertEqual(prior['rdfObligations'][scope]['covered'] + 2,
                             report['rdfObligations'][scope]['covered'])
        lines = partial.splitlines()
        reordered = '\n'.join([lines[0], *reversed(lines[1:])])
        self.assertEqual([unit], combine(self.census, self.rules, reordered)['rdfMissingModels'])

    def test_singleton_countermodels(self):
        table = {(u['id'], u['type']): (u['outcome'], u['evidence'])
                 for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')}
        for name in ('WebOnt-SymmetricProperty-002', 'WebOnt-TransitiveProperty-002'):
            with self.subTest(name=name):
                self.assertEqual(table[name, 'ConsistencyTest'], ('joint', 'joint singleton model'))
                self.assertEqual(table[name, 'PositiveEntailmentTest'],
                                 ('disagreement', 'joint singleton countermodel'))

    def test_singleton_documents(self):
        # Compare the XML constructs with the graph examples. The
        # Direct results are independent of the RDF-Based witnesses.
        rdf, test = audit['R'], audit['T']
        owl = '{http://www.w3.org/2002/07/owl#}'
        records = {x.get(rdf + 'about'): x
                   for x in ET.parse(audit['DEFAULT'] / 'all.rdf').getroot()}
        with (self.folder / 'owl-direct-witness-baseline.tsv').open(encoding='utf-8') as f:
            direct = {(r['iri'], r['type']): r['outcome'] for r in csv.DictReader(f, delimiter='\t')}
        models = [r for r in csv.DictReader(io.StringIO(self.joint), delimiter='\t')
                  if r['evidence'] == 'joint singleton model']
        self.assertEqual({r['id'] for r in models}, {'WebOnt-I4.5-001', 'WebOnt-SymmetricProperty-002',
                                                     'WebOnt-TransitiveProperty-002'})
        for row in models:
            iri = row['iri']
            case = self.census['cases'][iri]
            self.assertEqual(row['status'], 'Approved')
            self.assertIn('DL', case['species'])
            self.assertEqual(set(case['semantics']), {'DIRECT', 'RDF-BASED'})
            for task in ('ConsistencyTest', 'PositiveEntailmentTest'):
                self.assertEqual(direct[iri, task], 'correct')
            src = ET.fromstring(records[iri].findtext(test + 'rdfXmlPremiseOntology'))
            dst = ET.fromstring(records[iri].findtext(test + 'rdfXmlConclusionOntology'))
            members, = src.iter(owl + 'oneOf')
            self.assertEqual(members.get(rdf + 'parseType'), 'Collection')
            count = 6 if row['id'] == 'WebOnt-I4.5-001' else 2
            self.assertEqual(len(members), count)
            self.assertEqual(len({m.attrib[rdf + 'ID'] for m in members}), count)
            if count == 6:
                for tag in ('onProperty', 'inverseOf', 'someValuesFrom'):
                    self.assertIsNotNone(src.find('.//' + owl + tag))
            elif row['id'] == 'WebOnt-SymmetricProperty-002':
                goal, = dst.iter(owl + 'oneOf')
                self.assertEqual(len(goal), 3)
                self.assertTrue(goal[2].attrib[rdf + 'about'].endswith('#c'))
            else:
                self.assertIsNone(src.find('.//' + owl + 'onProperty'))
                self.assertIsNotNone(dst.find('.//' + owl + 'onProperty'))

    def test_unit_models_and_separate_negative_obligation(self):
        combine = audit['reconcile_rdf_combined']
        rows = csv.DictReader(io.StringIO(self.joint), delimiter='\t')
        methods = {'joint unit model', 'joint missing exact countermodel',
                   'joint unit countermodel', 'joint blank key model'}
        actual = {(u['id'], u['type']): (u['status'], u['outcome'], u['evidence'])
                  for u in rows if u['evidence'] in methods}
        expected = {
            ('WebOnt-I5.1-001', 'ConsistencyTest'): ('Proposed', 'joint', 'joint blank key model'),
            ('WebOnt-equivalentClass-005', 'NegativeEntailmentTest'):
                ('Approved', 'joint', 'joint unit countermodel'),
        }
        for suffix, status in [('002', 'Approved'), ('006', 'Proposed')]:
            name = 'WebOnt-cardinality-' + suffix
            expected[name, 'ConsistencyTest'] = status, 'joint', 'joint unit model'
            expected[name, 'PositiveEntailmentTest'] = (
                status, 'disagreement', 'joint missing exact countermodel')
        self.assertEqual(actual, expected)
        for bad in (
            self.joint.replace('disagreement\tjoint missing exact countermodel',
                               'joint\tjoint missing exact countermodel'),
            self.joint.replace('joint unit model', 'joint unit countermodel'),
            self.joint.replace('joint blank key model', 'joint model'),
        ):
            self.assertTrue(combine(self.census, self.rules, bad)['errors'])
        # An omitted edge alone does not establish consistency of the non-conclusion.
        bare = self.joint.replace('joint unit countermodel', 'joint missing exact countermodel')
        report = combine(self.census, self.rules, bare)
        self.assertFalse(report['errors'])
        self.assertEqual(report['rdfNegative']['approved'],
                         dict(matches=7, withConclusionModel=6, unpaired=1))
        baseline = combine(self.census, self.rules, self.joint)['rdfObligations']['all']
        self.assertEqual(report['rdfObligations']['all'],
                         dict(covered=baseline['covered'] - 1, unpaired=1, outstanding=baseline['outstanding'] + 1))

    def test_exact_model_and_missing_bounds(self):
        combine = audit['reconcile_rdf_combined']
        rows = list(csv.DictReader(io.StringIO(self.joint), delimiter='\t'))
        actual = {(u['id'], u['type']): (u['status'], u['outcome'], u['evidence'])
                  for u in rows if u['evidence'] in {'joint exact model', 'joint missing bounds countermodel'}}
        self.assertEqual(actual.pop(('WebOnt-equivalentClass-005', 'ConsistencyTest')),
                         ('Approved', 'joint', 'joint exact model'))
        self.assertEqual(actual, {
            (name, task): ('Approved', outcome, evidence)
            for name in ('WebOnt-cardinality-001', 'WebOnt-cardinality-003')
            for task, outcome, evidence in (
                ('ConsistencyTest', 'joint', 'joint exact model'),
                ('PositiveEntailmentTest', 'disagreement', 'joint missing bounds countermodel'))})
        for bad in (
            self.joint.replace('disagreement\tjoint missing bounds countermodel',
                               'joint\tjoint missing bounds countermodel'),
            self.joint.replace('joint exact model', 'joint model'),
            self.joint.replace('joint missing bounds countermodel', 'joint exact model'),
        ):
            self.assertTrue(combine(self.census, self.rules, bad)['errors'])
        prior = self.joint.replace('joint\tjoint exact model', 'unknown\tnon-resource term').replace(
            'disagreement\tjoint missing bounds countermodel', 'unknown\tnon-resource term')
        before = combine(self.census, self.rules, prior)
        after = combine(self.census, self.rules, self.joint)
        self.assertFalse(before['errors'])
        self.assertEqual(before['rdfPositive'], after['rdfPositive'])
        self.assertEqual(before['rdfNegative'], after['rdfNegative'])
        for group in ('all', 'approved'):
            a, b = (report['rdfCombined'][group] for report in (before, after))
            self.assertEqual(b['matches'], a['matches'] + 3)
            self.assertEqual(b['disagreements'], a['disagreements'] + 2)
            self.assertEqual(b['unknown'], a['unknown'] - 5)

    def test_minimum_model_obligations(self):
        combine = audit['reconcile_rdf_combined']
        rows = list(csv.DictReader(io.StringIO(self.joint), delimiter='\t'))
        self.assertEqual([(u['id'], u['type'], u['outcome']) for u in rows
                          if u['evidence'] == 'joint minimum model'],
                         [('owl2-rl-valid-mincard', 'ConsistencyTest', 'joint')])
        answers = {u['id']: (u['type'], u['outcome']) for u in rows
                   if u['evidence'] == 'joint minimum countermodel'}
        self.assertEqual(answers, {
            'WebOnt-description-logic-901': ('PositiveEntailmentTest', 'disagreement'),
            'WebOnt-description-logic-902': ('NegativeEntailmentTest', 'joint'),
            'WebOnt-description-logic-903': ('PositiveEntailmentTest', 'disagreement'),
            'WebOnt-description-logic-904': ('NegativeEntailmentTest', 'joint'),
        })
        # Retain the countermodels while withdrawing only the separate
        # consistency proofs. No positive test becomes a match.
        prior = self.joint.replace('joint minimum countermodel', 'joint projected countermodel')
        less = combine(self.census, self.rules, prior)
        full = combine(self.census, self.rules, self.joint)
        self.assertFalse(less['errors'])
        self.assertEqual(less['rdfCombined'], full['rdfCombined'])
        self.assertEqual(less['rdfPositive'], full['rdfPositive'])
        self.assertEqual({u['id'] for u in less['rdfMissingModels'] if u['role'] == 'non-conclusion'},
                         {'WebOnt-description-logic-902', 'WebOnt-description-logic-904'})
        for scope, count in [('all', 2), ('approved', 1)]:
            self.assertEqual(less['rdfObligations'][scope]['covered'] + count,
                             full['rdfObligations'][scope]['covered'])

    def test_positive_requires_its_own_premise_model(self):
        combine = audit['reconcile_rdf_combined']
        original = combine(self.census, self.rules, self.joint)
        pairs = original['rdfPositive']
        # Remove just the consistency evidence from a matched positive.
        # The successful sequent stays in the score, now unpaired.
        proved = {row[5] for row in map(lambda s: s.split('\t'), self.rules.splitlines())
                  if row[1] == 'PositiveEntailmentTest' and row[3] == 'correct'}
        rows = self.joint.splitlines()
        for i, line in enumerate(rows):
            fields = line.split('\t')
            if (fields[5] in proved and fields[1:5] ==
                    ['ConsistencyTest', 'Approved', 'joint', 'joint model']):
                fields[3:5] = ['unknown', 'no evidence']
                rows[i] = '\t'.join(fields)
                break
        else:
            self.fail('Missing a paired positive and consistency test')
        changed = combine(self.census, self.rules, '\n'.join(reversed(rows[1:])) + '\n')
        self.assertTrue(changed['errors'])
        self.assertNotIn('rdfPositive', changed)
        reviewed = combine(self.census, self.rules, '\n'.join([rows[0], *reversed(rows[1:])]))
        self.assertFalse(reviewed['errors'])
        self.assertIn((fields[5], 'premise'), {(u['iri'], u['role']) for u in reviewed['rdfMissingModels']})
        for scope in ('all', 'approved'):
            old, new = pairs[scope], reviewed['rdfPositive'][scope]
            self.assertEqual(old['matches'], new['matches'])
            self.assertEqual(old['withPremiseModel'], new['withPremiseModel'] + 1)
            self.assertEqual(old['unpaired'] + 1, new['unpaired'])

    def test_membership_witnesses_and_projected_pairs(self):
        combine = audit['reconcile_rdf_combined']
        full = combine(self.census, self.rules, self.joint)
        rows = {(u['id'], u['type']): u for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')}
        missing = {u['iri'] for u in full['rdfMissingModels']}
        cases = {'WebOnt-AllDifferent-001': 'joint distinct list model',
                 'WebOnt-differentFrom-002': 'joint distinct list model',
                 'WebOnt-distinctMembers-001': 'joint distinct list model',
                 'rdfbased-sem-restrict-maxcard-inst-obj-one': 'joint maximum model',
                 'rdfbased-sem-restrict-maxqcr-inst-obj-one': 'joint maximum model',
                 'WebOnt-I5.2-002': 'joint opposed model',
                 'WebOnt-I5.2-004': 'joint opposed model',
                 'rdfbased-sem-key-def': 'joint key model',
                 'New-Feature-Keys-001': 'joint data key model',
                 'New-Feature-Keys-003': 'joint data key model',
                 'rdfbased-sem-char-inversefunc-data': 'joint data key model',
                 'owl2-rl-rules-ifp-askey': 'joint literal alias model'}
        for name, method in cases.items():
            with self.subTest(case=name):
                model = rows[name, 'ConsistencyTest']
                self.assertEqual((model['outcome'], model['evidence']), ('joint', method))
                self.assertNotIn(model['iri'], missing)
                projected = method in audit['JOINT_PROJECTED_MODELS']
                if projected:
                    answer = rows[name, 'PositiveEntailmentTest']
                    expected = {'joint maximum model': 'joint maximum equality',
                                'joint opposed model': 'joint opposed bounds'}.get(
                                    method, 'joint shared value equality')
                    self.assertEqual(answer['evidence'], expected)
                original = '\t'.join(model.values())
                self.assertIn(original, self.joint)
                obstacle = 'non-resource term' if projected else 'no evidence'
                changed = original.replace('joint\t' + method, 'unknown\t' + obstacle)
                replay = combine(self.census, self.rules, self.joint.replace(original, changed))
                self.assertFalse(replay['errors'])
                self.assertIn((name, 'premise'), {(u['id'], u['role']) for u in replay['rdfMissingModels']})
                self.assertEqual(full['rdfObligations']['all']['covered'],
                                 replay['rdfObligations']['all']['covered'] + 2)
                if projected:
                    # A model and a positive answer can be joined only by a proved transfer.
                    old = '\t'.join(answer.values())
                    wrong = ('joint shared value equality' if method == 'joint maximum model'
                             else 'joint maximum equality')
                    replacement = old.replace(expected, wrong)
                    other = combine(self.census, self.rules, self.joint.replace(old, replacement))
                    self.assertFalse(other['errors'])
                    self.assertEqual(full['rdfCombined'], other['rdfCombined'])
                    self.assertIn(name, {u['id'] for u in other['rdfMissingModels']})

    def test_maximum_consistency_and_profile_are_independent(self):
        name = 'owl2-rl-invalid-leftside-maxcard'
        joint = list(csv.DictReader(io.StringIO(self.joint), delimiter='\t'))
        units = [u for u in joint if u['id'] == name]
        self.assertEqual([(u['type'], u['outcome'], u['evidence']) for u in units],
                         [('ConsistencyTest', 'joint', 'joint maximum model')])
        with (self.folder / 'owl-direct-witness-baseline.tsv').open(encoding='utf-8') as f:
            direct = [u for u in csv.DictReader(f, delimiter='\t') if u['iri'] == units[0]['iri']]
        self.assertEqual(len(direct), 1)
        self.assertEqual(direct[0]['outcome'], 'correct')
        case = self.census['cases'][units[0]['iri']]
        self.assertEqual(set(case['negative']['profile']), {'EL', 'QL', 'RL'})
        self.assertIn('DL', case['species'])
        self.assertEqual(set(case['semantics']), {'DIRECT', 'RDF-BASED'})
        missing = audit['reconcile_rdf_combined'](self.census, self.rules, self.joint)['rdfMissingModels']
        self.assertFalse([u for u in missing if u['role'] == 'premise'])

    def test_projected_negative_requires_separate_model(self):
        combine = audit['reconcile_rdf_combined']
        rows = [u for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')
                if u['evidence'] == 'joint literal alias countermodel' and u['outcome'] == 'joint']
        self.assertEqual({u['id'] for u in rows}, {'WebOnt-miscellaneous-301', 'WebOnt-miscellaneous-302'})
        bare = self.joint.replace('joint literal alias countermodel', 'joint projected countermodel')
        full = combine(self.census, self.rules, self.joint)
        less = combine(self.census, self.rules, bare)
        self.assertFalse(less['errors'])
        self.assertEqual(full['rdfCombined'], less['rdfCombined'])
        self.assertEqual(full['rdfNegative']['all']['withConclusionModel'],
                         less['rdfNegative']['all']['withConclusionModel'] + len(rows))
        self.assertTrue({(u['iri'], 'non-conclusion') for u in rows} <=
                        {(u['iri'], u['role']) for u in less['rdfMissingModels']})

    def test_existential_key_has_two_different_premises(self):
        # Pin the actual documents as well as the Lean comparison.
        # A name test and a missing subclass assertion are separate issues.
        test = '{' + audit['BASE'] + '}'
        root = ET.parse(audit['DEFAULT'] / 'all.rdf').getroot()
        name = 'New-Feature-Keys-007'
        case, = [c for c in root if c.findtext(test + 'identifier') == name]
        functional = case.findtext(test + 'fsPremiseOntology')
        rdfxml = case.findtext(test + 'rdfXmlPremiseOntology')
        self.assertIn('SubClassOf(:Man:Person)', ''.join(functional.split()))
        self.assertNotIn('subClassOf', rdfxml)
        rdf = ET.fromstring(rdfxml)
        self.assertIsNotNone(rdf.find('.//' + audit['O'] + 'hasKey'))
        self.assertIsNotNone(rdf.find('.//' + audit['O'] + 'someValuesFrom'))
        with (self.folder / 'owl-direct-alignment.tsv').open(encoding='utf-8') as f:
            comparisons = {u['role']: u['comparison'] for u in csv.DictReader(f, delimiter='\t')
                           if u['id'] == name}
        self.assertEqual(comparisons, {'premise': 'countermodel', 'nonConclusion': 'sameLogical'})

    def test_local_key_and_functional_strings(self):
        rows = {(u['id'], u['type']): u for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')}
        for name in ('New-Feature-Keys-004', 'New-Feature-Keys-005'):
            self.assertEqual(rows[name, 'ConsistencyTest']['evidence'], 'joint data key model')
        self.assertEqual(rows['New-Feature-Keys-006', 'InconsistencyTest']['evidence'],
                         'joint functional strings')
        case = rows['New-Feature-Keys-004', 'NegativeEntailmentTest']
        self.assertEqual((case['outcome'], case['evidence']), ('joint', 'joint scoped key countermodel'))
        combine = audit['reconcile_rdf_combined']
        report = combine(self.census, self.rules, self.joint)
        # Remove only the non-conclusion's witness. The entailment answer
        # and the separate consistency answer survive this change.
        bare = self.joint.replace(case['evidence'], 'joint projected countermodel')
        missing = combine(self.census, self.rules, bare)
        self.assertFalse(missing['errors'])
        self.assertEqual(missing['rdfCombined'], report['rdfCombined'])
        self.assertIn((case['iri'], 'non-conclusion'),
                      {(u['iri'], u['role']) for u in missing['rdfMissingModels']})
        self.assertEqual(report['rdfObligations']['approved']['covered'],
                         missing['rdfObligations']['approved']['covered'] + 1)

    def test_paired_expectations_at_one_map(self):
        with (self.folder / 'owl-rdf-first-omission.tsv').open(encoding='utf-8') as f:
            pairs = {u['iri']: u for u in csv.DictReader(f, delimiter='\t')}
        self.assertEqual(len(pairs), 8)
        rows = {(r['iri'], r['type']): r
                for r in csv.DictReader(io.StringIO(self.joint), delimiter='\t')}
        for iri, pair in pairs.items():
            with self.subTest(case=pair['id']):
                model = rows[iri, 'ConsistencyTest']
                target = rows[iri, 'PositiveEntailmentTest']
                for unit in (model, target):
                    self.assertEqual(unit['id'], pair['id'])
                    self.assertEqual(unit['status'], pair['status'])
                self.assertEqual((model['outcome'], model['evidence']), ('joint', 'joint model'))
                self.assertEqual(target['outcome'], 'disagreement')
                if pair['id'] == 'WebOnt-Class-006':
                    self.assertEqual(target['evidence'], 'joint mixed list countermodel')
                else:
                    self.assertIn(target['evidence'], ('joint countermodel', 'joint projected countermodel',
                                                       'joint collection countermodel', 'joint minimum countermodel'))

    def test_combined_requires_compatible_replays(self):
        conflict = self.lines.copy()
        conflict[self.conflict] = conflict[self.conflict].replace(
            'unknown\tno evidence', 'disagreement\tjoint countermodel')
        # Each replay in isolation has the right polarity, but the
        # same task cannot have both a proof and a countermodel.
        conflict = '\n'.join(conflict)
        self.assertFalse(audit['reconcile_rdf_rules'](self.census, conflict, joint=True)['errors'])
        for bad, message in [(conflict, 'Conflicting RDF-Based'),
                             (self.table.replace('premise parse', 'no evidence', 1), 'input diagnostics'),
                             (self.examples, 'joint replay'), (self.rules, 'joint replay'),
                             (self.table + '\n' + self.lines[1], 'duplicate RDF-Based')]:
            with self.subTest(message=message):
                result = audit['reconcile_rdf_combined'](self.census, self.rules, bad)
                self.assertIn(message, '\n'.join(result['errors']))
                self.assertNotIn('rdfCombined', result)
                self.assertNotIn('rdfUnresolved', result)

    def test_projected_countermodel(self):
        check = audit['reconcile_rdf_rules']
        combine = audit['reconcile_rdf_combined']
        for task, outcome, wrong in [('PositiveEntailmentTest', 'disagreement', 'joint'),
                                     ('NegativeEntailmentTest', 'joint', 'disagreement')]:
            with self.subTest(task=task):
                row = next(line for line in self.lines
                           if line.split('\t')[1] == task and '\tunknown\tnon-resource term\t' in line)

                def altered(table, outcome, evidence='joint projected countermodel'):
                    self.assertIn(row, table)
                    return table.replace(row, row.replace('unknown\tnon-resource term',
                                                         outcome + '\t' + evidence))

                projected = altered(self.table, outcome)
                result = combine(self.census, self.rules, projected)
                self.assertEqual(result['errors'], [])
                self.assertEqual(result['joint']['rdfEvidence']['joint projected countermodel'], 1)
                self.assertTrue(check(self.census, altered(self.table, wrong), joint=True)['errors'])
                self.assertTrue(check(self.census, altered(self.rules, 'correct'))['errors'])
                other = 'example' if outcome == 'joint' else outcome
                self.assertTrue(check(self.census, altered(self.examples, other), examples=True)['errors'])
                for reason in ('no evidence', 'target parse', 'import context'):
                    result = combine(self.census, altered(self.rules, 'unknown', reason), projected)
                    self.assertIn('input diagnostics', '\n'.join(result['errors']))
                    self.assertNotIn('rdfCombined', result)
                self.assertNotIn('rdfUnresolved', result)
                regular = altered(self.table, outcome, 'joint countermodel')
                self.assertTrue(combine(self.census, self.rules, regular)['errors'])
        bad = self.table.replace('joint model', 'joint projected countermodel', 1)
        self.assertTrue(check(self.census, bad, joint=True)['errors'])

    def test_mixed_proof_methods(self):
        # Exercise each new method on its actual task. Invert the answer
        # or falsify the independent input diagnosis in isolation.
        expected = {
            'joint literal model': 19, 'joint expanded model': 4,
            'joint literal alias model': 1, 'joint literal alias countermodel': 2,
            'joint distinct list model': 4, 'joint key model': 1,
            'joint data key model': 5, 'joint functional strings': 1,
            'joint scoped key countermodel': 1, 'joint maximum model': 3,
            'joint minimum countermodel': 4, 'joint minimum model': 1,
            'joint open enumeration model': 2, 'joint opposed model': 6,
            'joint opposed bounds': 2, 'joint opposed list countermodel': 1,
            'joint qualified model': 1, 'joint qualified countermodel': 1,
            'joint disjoint data model': 1, 'joint disjoint data countermodel': 1,
            'joint existential countermodel': 1, 'joint absent ontology countermodel': 1,
            'joint universal restriction countermodel': 1,
            'joint unit model': 2, 'joint blank key model': 1,
            'joint missing exact countermodel': 2, 'joint unit countermodel': 1,
            'joint exact model': 3, 'joint missing bounds countermodel': 2,
            'joint disjoint model': 3, 'joint empty property model': 6,
            'joint additional model': 10, 'joint distinct classes': 1, 'joint restriction model': 19,
            'joint class list model': 24, 'joint collection countermodel': 3,
            'joint collection restriction model': 2,
            'joint ternary class model': 2, 'joint missing complement countermodel': 1,
            'joint disjoint property model': 1, 'joint missing target list countermodel': 1,
            'joint nontransitive chain countermodel': 1,
            'joint ontology links model': 3, 'joint complement countermodel': 1,
            'joint open list model': 2, 'joint functionality countermodel': 2,
            'joint mixed list model': 1, 'joint mixed list countermodel': 2,
            'joint singleton model': 3, 'joint singleton countermodel': 2,
            'joint enumeration list model': 9, 'joint missing union countermodel': 1,
            'joint property list model': 6, 'joint empty restriction model': 2,
            'joint projected restriction countermodel': 6, 'joint restriction countermodel': 2,
            'joint data clash': 3, 'joint range': 4,
            'joint cardinality comparison': 28, 'joint local maximum': 9,
            'joint integer capacity': 2, 'joint inverse singleton': 1,
            'joint disjoint requirements': 4,
            'joint asserted membership': 2, 'joint functional XML': 2,
            'joint finite growth': 1, 'joint inverse product': 1,
            'joint inverse maximum': 1, 'joint zero maximum': 2, 'joint distinct fillers': 1, 'joint datatype clash': 1,
            'joint shared value clash': 1, 'joint shared value equality': 5, 'joint maximum equality': 2,
        }
        for method, count in expected.items():
            with self.subTest(method=method):
                rows = [line for line in self.joint.splitlines() if line.split('\t')[4] == method]
                self.assertEqual(len(rows), count)
                row = rows[0].split('\t')
                bad = row.copy()
                bad[3] = 'disagreement' if row[3] == 'joint' else 'joint'
                table = self.joint.replace(rows[0], '\t'.join(bad))
                self.assertTrue(audit['reconcile_rdf_rules'](self.census, table, joint=True)['errors'])
                other = next(line for line in self.rules.splitlines()
                             if line.split('\t')[1] == row[1] and line.split('\t')[5] == row[5])
                fields = other.split('\t')
                fields[4] = 'no evidence' if fields[4] == 'non-resource term' else 'non-resource term'
                forged = self.rules.replace(other, '\t'.join(fields))
                result = audit['reconcile_rdf_combined'](self.census, forged, self.joint)
                self.assertIn('input diagnostics', '\n'.join(result['errors']))
                self.assertNotIn('rdfCombined', result)

    def test_opposed_bounds_and_collection_witness(self):
        rdf, owl, test = audit['R'], audit['O'], audit['T']
        base = '{http://www.w3.org/XML/1998/namespace}base'
        subclass = '{http://www.w3.org/2000/01/rdf-schema#}subClassOf'
        names = [f'WebOnt-I5.2-{n:03}' for n in range(1, 7)]
        rows = [u for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')
                if u['evidence'].startswith('joint opposed ')]
        expected = [(name, 'ConsistencyTest', 'joint', 'joint opposed model') for name in names]
        expected += [(name, 'PositiveEntailmentTest', 'joint', 'joint opposed bounds')
                     for name in (names[1], names[3])]
        expected += [(names[-1], 'PositiveEntailmentTest', 'disagreement',
                      'joint opposed list countermodel')]
        self.assertCountEqual([(u['id'], u['type'], u['outcome'], u['evidence']) for u in rows], expected)
        self.assertNotIn('joint opposed list countermodel', audit['JOINT_WITH_GOAL_MODEL'])
        # The Direct answer uses the class expression, with no obligation
        # to find a list of the original operands in each interpretation.
        with (self.folder / 'owl-direct-witness-baseline.tsv').open(encoding='utf-8') as f:
            direct = {(u['iri'], u['type']): u['outcome'] for u in csv.DictReader(f, delimiter='\t')}
        for row in rows:
            self.assertEqual(row['status'], 'Approved')
            self.assertEqual(direct[row['iri'], row['type']], 'correct')

        catalog = ET.parse(audit['DEFAULT'] / 'all.rdf')
        records = {x.get(rdf + 'about'): x for x in catalog.findall(test + 'TestCase')}
        for n, name in enumerate(names, 1):
            with self.subTest(name=name):
                iri, = {u['iri'] for u in rows if u['id'] == name}
                src = ET.fromstring(records[iri].findtext(test + 'rdfXmlPremiseOntology'))
                self.assertEqual(src.find(owl + 'Ontology').attrib, {})
                bounds = src.findall(f"{owl}Class[@{rdf}ID='Nothing']/{subclass}/{owl}Restriction")
                limits = []
                for restriction in bounds:
                    role = restriction.find(owl + 'onProperty/' + owl + 'ObjectProperty')
                    self.assertEqual(role.attrib[rdf + 'about'], '#p')
                    numeral, = [x for x in restriction if x.tag != owl + 'onProperty']
                    self.assertEqual(numeral.attrib[rdf + 'datatype'],
                                     'http://www.w3.org/2001/XMLSchema#nonNegativeInteger')
                    limits.append((numeral.tag, numeral.text))
                self.assertCountEqual(limits, [(owl + 'minCardinality', '1'), (owl + 'maxCardinality', '0')])
                # Resolve the references to the local empty class separately
                # from the built-in owl:Nothing in the first conclusion.
                pairs = [] if n <= 2 else [('A', 'q')]
                if n >= 5:
                    pairs += [('B', 'r'), ('AorB', 's')]
                restrictions = []
                for cls in src.findall(owl + 'Class'):
                    for restriction in cls.findall(owl + 'equivalentClass/' + owl + 'Restriction'):
                        role = restriction.find(owl + 'onProperty/' + owl + 'ObjectProperty')
                        filler, = [x for x in restriction if x.tag != owl + 'onProperty']
                        label = cls.get(rdf + 'ID') or cls.attrib[rdf + 'about'].removeprefix('#')
                        restrictions.append((label, role.attrib[rdf + 'about'], filler.tag,
                                             filler.find(owl + 'Class').attrib[rdf + 'about']))
                self.assertCountEqual(restrictions, [
                    (label, '#' + prop, owl + kind, obj)
                    for positive, prop in pairs for label, kind, obj in (
                        (positive, 'someValuesFrom', owl[1:-1] + 'Thing'),
                        ('not' + positive, 'allValuesFrom', '#Nothing'))])
                if n >= 5:
                    meet, = src.findall(f"{owl}Class[@{rdf}ID='notAorB']/{owl}intersectionOf")
                    self.assertEqual(meet.attrib, {rdf + 'parseType': 'Collection'})
                    self.assertEqual([item.attrib[rdf + 'about'] for item in meet], ['#notA', '#notB'])
                if n % 2:
                    self.assertIsNone(records[iri].find(test + 'rdfXmlConclusionOntology'))
                    continue
                dst = ET.fromstring(records[iri].findtext(test + 'rdfXmlConclusionOntology'))
                self.assertEqual(dst.find(owl + 'Ontology').attrib, {})
                cls, = dst.findall(owl + 'Class')
                edge, = cls
                subject, kind, objects = {
                    2: ('Nothing', 'equivalentClass', [owl[1:-1] + 'Nothing']),
                    4: ('notA', 'complementOf', ['#A']),
                    6: ('AorB', 'unionOf', ['#A', '#B']),
                }[n]
                self.assertEqual(edge.tag, owl + kind)
                self.assertEqual(edge.attrib, {rdf + 'parseType': 'Collection'} if n == 6 else {})
                self.assertEqual(urljoin(dst.attrib[base], cls.attrib[rdf + 'about']),
                                 urljoin(src.attrib[base], '#' + subject))
                self.assertEqual([urljoin(dst.attrib[base], x.attrib[rdf + 'about']) for x in edge],
                                 [urljoin(src.attrib[base], obj) for obj in objects])

    def test_open_enumeration_original_documents(self):
        rdf, test = audit['R'], audit['T']
        owl = '{http://www.w3.org/2002/07/owl#}'
        catalog = ET.parse(audit['DEFAULT'] / 'all.rdf').getroot()
        rows = [u for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')
                if u['evidence'] == 'joint open enumeration model']
        self.assertCountEqual([(u['id'], u['type'], u['status'], u['outcome']) for u in rows], [
            ('New-Feature-Rational-002', 'InconsistencyTest', 'Approved', 'disagreement'),
            ('New-Feature-Rational-003', 'ConsistencyTest', 'Approved', 'joint')])
        for u in rows:
            with self.subTest(case=u['id']):
                case, = [x for x in catalog if x.get(rdf + 'about') == u['iri']]
                xml = ET.fromstring(case.findtext(test + 'rdfXmlPremiseOntology'))
                head, = xml.findall('.//' + owl + 'oneOf/' + rdf + 'Description')
                tail, = head.findall(rdf + 'rest/' + rdf + 'Description')
                self.assertEqual(tail.find(rdf + 'rest').attrib, {rdf + 'resource': rdf[1:-1]})
                self.assertEqual(xml.findtext('.//' + owl + 'minCardinality'), '2')
                decimal, rational = (node.findtext(rdf + 'first') for node in (head, tail))
                functional = case.findtext(test + 'fsPremiseOntology')
                self.assertIn(f'DataOneOf( "{decimal}"^^xsd:decimal "{rational}"^^owl:rational )',
                              functional)
                # Equal values preclude a minimum of two in the closed enumeration.
                self.assertEqual(Fraction(decimal) == Fraction(rational),
                                 u['type'] == 'InconsistencyTest')

    def test_disjoint_data_group(self):
        # The two collection heads have different members. Check the order
        # and plain literals independently against the original XML.
        rdf, test = audit['R'], audit['T']
        owl = '{http://www.w3.org/2002/07/owl#}'
        key = 'New-Feature-DisjointDataProperties-002'
        rows = [u for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t') if u['id'] == key]
        self.assertCountEqual([(u['type'], u['status'], u['outcome'], u['evidence']) for u in rows], [
            ('ConsistencyTest', 'Approved', 'joint', 'joint disjoint data model'),
            ('PositiveEntailmentTest', 'Approved', 'disagreement', 'joint disjoint data countermodel')])
        self.assertNotIn('joint disjoint data countermodel', audit['JOINT_WITH_GOAL_MODEL'])
        case, = [x for x in ET.parse(audit['DEFAULT'] / 'all.rdf').getroot()
                 if x.get(rdf + 'about') == rows[0]['iri']]
        premise = ET.fromstring(case.findtext(test + 'rdfXmlPremiseOntology'))
        goal = ET.fromstring(case.findtext(test + 'rdfXmlConclusionOntology'))
        properties = ['hasName', 'hasAddress', 'hasZip']
        people = ['Peter', 'Peter_Griffin', 'Petre']
        for graph, kind, names in [(premise, 'AllDisjointProperties', properties),
                                   (goal, 'AllDifferent', people)]:
            self.assertEqual(graph.get('{http://www.w3.org/XML/1998/namespace}base'), 'http://example.org/')
            members = graph.find(owl + kind + '/' + owl + 'members')
            self.assertEqual(members.get(rdf + 'parseType'), 'Collection')
            self.assertEqual([item.attrib[rdf + 'about'] for item in members], names)
        self.assertCountEqual([p.attrib[rdf + 'about'] for p in premise.findall(owl + 'DatatypeProperty')],
                              properties)
        assertions = [(s.attrib[rdf + 'about'], t.tag, t.attrib, t.text)
                      for s in premise.findall(rdf + 'Description') for t in s]
        self.assertCountEqual(assertions, [(s, '{http://example.org/}' + p, {}, 'Peter Griffin')
                                          for s, p in zip(people, properties)])

    def test_disjoint_groups_and_missing_complement(self):
        rows = list(csv.DictReader(io.StringIO(self.joint), delimiter='\t'))
        self.assertEqual({(r['id'], r['type'], r['outcome']) for r in rows
                          if r['evidence'] == 'joint ternary class model'}, {
            ('DisjointClasses-003', 'ConsistencyTest', 'joint'),
            ('FS2RDF-disjoint-classes-3-ar', 'ConsistencyTest', 'joint'),
        })
        goal, = [r for r in rows if r['evidence'] == 'joint missing complement countermodel']
        self.assertEqual((goal['id'], goal['type'], goal['status'], goal['outcome']),
                         ('DisjointClasses-003', 'PositiveEntailmentTest', 'Approved', 'disagreement'))
        combine = audit['reconcile_rdf_combined']
        full = combine(self.census, self.rules, self.joint)
        withdrawn = self.joint.replace('\tdisagreement\tjoint missing complement countermodel\t',
                                       '\tunknown\tno evidence\t')
        less = combine(self.census, self.rules, withdrawn)
        self.assertEqual(less['errors'], [])
        self.assertEqual(less['rdfObligations'], full['rdfObligations'])
        for scope in ('all', 'approved'):
            a, b = full['rdfCombined'][scope], less['rdfCombined'][scope]
            self.assertEqual((a['disagreements'] - 1, a['unknown'] + 1),
                             (b['disagreements'], b['unknown']))

    def test_disjoint_property_targets_and_chain(self):
        group = 'New-Feature-DisjointObjectProperties-002'
        chain = 'New-Feature-ObjectPropertyChain-BJP-004'
        rows = csv.DictReader(io.StringIO(self.joint), delimiter='\t')
        self.assertEqual({(r['id'], r['type']): (r['outcome'], r['evidence']) for r in rows
                          if r['status'] == 'Approved' and r['id'] in (group, chain)}, {
            (group, 'ConsistencyTest'): ('joint', 'joint disjoint property model'),
            (group, 'PositiveEntailmentTest'): ('disagreement', 'joint missing target list countermodel'),
            (chain, 'ConsistencyTest'): ('joint', 'joint property list model'),
            (chain, 'NegativeEntailmentTest'): ('joint', 'joint nontransitive chain countermodel'),
        })
        # A countermodel by itself gives the negative answer. Remove
        # the independent model of the non-conclusion to test validity.
        bare = self.joint.replace('\tjoint nontransitive chain countermodel\t',
                                  '\tjoint countermodel\t')
        combine = audit['reconcile_rdf_combined']
        full = combine(self.census, self.rules, self.joint)
        less = combine(self.census, self.rules, bare)
        self.assertEqual(less['errors'], [])
        self.assertEqual(full['rdfCombined'], less['rdfCombined'])
        for scope in ('all', 'approved'):
            self.assertEqual(less['rdfNegative'][scope]['unpaired'], 1)
            self.assertEqual(less['rdfObligations'][scope]['outstanding'],
                             full['rdfObligations'][scope]['outstanding'] + 1)

    def test_collection_models(self):
        rows = list(csv.DictReader(io.StringIO(self.joint), delimiter='\t'))
        models = {u['iri'] for u in rows if u['evidence'] == 'joint class list model'}
        self.assertEqual(len(models), 24)
        self.assertEqual(sum(u['status'] == 'Approved' for u in rows
                             if u['evidence'] == 'joint class list model'), 19)
        # Every previously proved Boolean consequence has an independent
        # premise model at the joint datatype map.
        consequences = [u for u in csv.DictReader(io.StringIO(self.rules), delimiter='\t')
                        if u['evidence'] == 'boolean class']
        self.assertEqual(len(consequences), 8)
        self.assertTrue(all(u['iri'] in models for u in consequences))

        # Downgrading the evidence must lose the validity condition
        # while preserving the non-entailment answer.
        checked = [u for u in rows if u['evidence'] == 'joint collection countermodel'
                   and u['type'] == 'NegativeEntailmentTest']
        self.assertEqual({u['id'] for u in checked}, {'WebOnt-I5.5-006', 'WebOnt-I5.5-007'})
        self.assertTrue(all(u['type'] == 'NegativeEntailmentTest' and u['outcome'] == 'joint'
                            for u in checked))
        bare = self.joint.replace('joint\tjoint collection countermodel', 'joint\tjoint countermodel', 1)
        report = audit['reconcile_rdf_combined'](self.census, self.rules, bare)
        self.assertFalse(report['errors'])
        self.assertEqual(report['rdfNegative']['all'],
                         dict(matches=15, withConclusionModel=14, unpaired=1))

    def test_premise_models_for_lists_and_empty_restrictions(self):
        models = {u['iri']: u['evidence']
                  for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')
                  if u['type'] == 'ConsistencyTest' and u['outcome'] == 'joint'}
        paired = {'property chain': 'joint property list model',
                  'enumeration consequence': 'joint enumeration list model',
                  'enumerated classes': 'joint mixed list model'}
        for u in csv.DictReader(io.StringIO(self.rules), delimiter='\t'):
            if u['type'] != 'PositiveEntailmentTest' or u['outcome'] != 'correct':
                continue
            method = paired.get(u['evidence'])
            if u['id'] in ('WebOnt-equivalentProperty-004', 'WebOnt-equivalentProperty-005'):
                method = 'joint empty restriction model'
            if method:
                with self.subTest(case=u['id']):
                    self.assertEqual(models.get(u['iri']), method)

    def test_mixed_nonconclusion_and_missing_union(self):
        rows = {(u['id'], u['type']): u
                for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')}
        name = 'WebOnt-unionOf-003'
        self.assertEqual(rows[name, 'ConsistencyTest']['evidence'], 'joint enumeration list model')
        goal = rows[name, 'PositiveEntailmentTest']
        self.assertEqual((goal['status'], goal['outcome'], goal['evidence']),
                         ('Approved', 'disagreement', 'joint missing union countermodel'))
        self.assertEqual(rows['WebOnt-unionOf-004', 'PositiveEntailmentTest']['outcome'], 'unknown')
        counter = rows['WebOnt-Class-005', 'NegativeEntailmentTest']
        self.assertEqual((counter['outcome'], counter['evidence']),
                         ('joint', 'joint mixed list countermodel'))
        bare = self.joint.replace('joint mixed list countermodel', 'joint countermodel')
        combine = audit['reconcile_rdf_combined']
        full = combine(self.census, self.rules, self.joint)
        less = combine(self.census, self.rules, bare)
        self.assertFalse(less['errors'])
        self.assertEqual(full['rdfCombined'], less['rdfCombined'])
        self.assertIn((counter['iri'], 'non-conclusion'),
                      {(u['iri'], u['role']) for u in less['rdfMissingModels']})
        self.assertEqual(full['rdfObligations']['all']['covered'],
                         less['rdfObligations']['all']['covered'] + 1)

    def test_singletons_ontology_links_and_missing_complement(self):
        rows = list(csv.DictReader(io.StringIO(self.joint), delimiter='\t'))
        singletons = [row for row in rows if row['id'] in
                      {f'WebOnt-disjointWith-00{i}' for i in range(3, 10)}
                      and row['type'] == 'ConsistencyTest']
        self.assertEqual(len(singletons), 7)
        for row in singletons:
            self.assertEqual((row['status'], row['outcome'], row['evidence']),
                             ('Approved', 'joint', 'joint class list model'))
        links = [row for row in rows if row['evidence'] == 'joint ontology links model']
        self.assertEqual({(row['id'], row['status']) for row in links}, {
            ('WebOnt-backwardCompatibleWith-001', 'Proposed'),
            ('WebOnt-backwardCompatibleWith-002', 'Approved'),
            ('WebOnt-imports-012', 'Proposed')})
        self.assertTrue(all(row['type'] == 'ConsistencyTest' and row['outcome'] == 'joint'
                            for row in links))
        # A model of both graphs cannot establish universal entailment.
        pair = {row['type']: row for row in rows if row['id'] == 'DisjointClasses-001'}
        self.assertEqual(pair['ConsistencyTest']['outcome'], 'joint')
        target = pair['PositiveEntailmentTest']
        self.assertEqual((target['status'], target['outcome'], target['evidence']),
                         ('Approved', 'disagreement', 'joint complement countermodel'))

    def test_list_conventions(self):
        rows = [u for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')
                if u['evidence'] in {'joint open list model', 'joint functionality countermodel'}]
        self.assertEqual({u['id'] for u in rows},
                         {f'WebOnt-I5.5-00{n}' for n in range(1, 5)})
        for u in rows:
            task = ('PositiveEntailmentTest' if u['id'].endswith(('1', '2'))
                    else 'InconsistencyTest')
            self.assertEqual((u['status'], u['type'], u['outcome']),
                             ('Proposed', task, 'disagreement'))
            self.assertEqual(u['evidence'], 'joint functionality countermodel'
                             if task == 'PositiveEntailmentTest' else 'joint open list model')

    def test_collection_restriction_models(self):
        # Both intersections constrain the asserted individual. The
        # universal and existential restrictions share a property only
        # in 102. Resolve rdf:ID and rdf:about against the document base.
        rdf, owl, test = audit['R'], audit['O'], audit['T']
        cases = {node.attrib[rdf + 'about']: node for node in
                 ET.parse(audit['DEFAULT'] / 'all.rdf').findall(test + 'TestCase')}
        rows = [u for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')
                if u['evidence'] == 'joint collection restriction model']
        self.assertCountEqual([u['id'] for u in rows], ['WebOnt-miscellaneous-102', 'WebOnt-miscellaneous-103'])
        for row in rows:
            with self.subTest(identifier=row['id']):
                self.assertEqual((row['type'], row['status'], row['outcome']), ('ConsistencyTest', 'Approved', 'joint'))
                graph = ET.fromstring(cases[row['iri']].findtext(test + 'rdfXmlPremiseOntology'))
                base = graph.attrib['{http://www.w3.org/XML/1998/namespace}base']
                subject, = graph.findall(owl + 'Thing')
                self.assertEqual(subject.attrib[rdf + 'ID'], 'i')
                items = subject.find('/'.join((rdf + 'type', owl + 'Class', owl + 'intersectionOf')))
                self.assertEqual(items.attrib[rdf + 'parseType'], 'Collection')
                self.assertEqual([x.tag for x in items], [owl + 'Restriction'] * 2)
                properties = []
                for restriction, kind, filler in zip(items, ('allValuesFrom', 'someValuesFrom'), ('a', 's')):
                    cls = restriction.find(owl + kind + '/' + owl + 'Class')
                    self.assertEqual(cls.attrib[rdf + 'ID'], filler)
                    prop = restriction.find(owl + 'onProperty/' + owl + 'ObjectProperty')
                    properties.append(urljoin(base, prop.get(rdf + 'about') or '#' + prop.attrib[rdf + 'ID']))
                self.assertEqual(properties[0] == properties[1], row['id'] == 'WebOnt-miscellaneous-102')

    def test_restriction_consistency_and_rl_membership(self):
        # Both polarities of the RL profile label coexist with RDF-Based
        # consistency. Check the independent positive and negative assertions
        # in the catalogue, including the cases with no positive profile.
        expected = {'owl2-rl-invalid-leftside-allvaluesfrom': False,
                    'owl2-rl-invalid-rightside-somevaluesfrom': False,
                    'owl2-rl-valid-rightside-allvaluesfrom': True}
        rows = {x['id']: x for x in csv.DictReader(io.StringIO(self.joint), delimiter='\t')
                if x['type'] == 'ConsistencyTest'}
        for identifier, rl in expected.items():
            with self.subTest(identifier=identifier):
                row = rows[identifier]
                self.assertEqual((row['outcome'], row['evidence']), ('joint', 'joint restriction model'))
                case = self.census['cases'][row['iri']]
                self.assertIn('ProfileIdentificationTest', case['type'])
                self.assertEqual('RL' in case['profile'], rl)
                self.assertEqual('RL' in case['negative']['profile'], not rl)

    def test_distinct_classes(self):
        # Independently resolve the two different RDF/XML spellings of the
        # class IRIs. The regression must concern the same pair in both graphs.
        rdf, test = audit['R'], audit['T']
        owl = '{http://www.w3.org/2002/07/owl#}'
        rows = csv.DictReader(io.StringIO(self.joint), delimiter='\t')
        row, = [x for x in rows if x['evidence'] == 'joint distinct classes']
        self.assertEqual((row['id'], row['type'], row['status'], row['outcome']),
                         ('WebOnt-I4.6-004', 'NegativeEntailmentTest', 'Approved', 'joint'))
        case, = [x for x in ET.parse(audit['DEFAULT'] / 'all.rdf').getroot()
                 if x.get(rdf + 'about') == row['iri']]
        names = []
        for role, prop in [('Premise', 'equivalentClass'), ('NonConclusion', 'sameAs')]:
            graph = ET.fromstring(case.findtext(test + 'rdfXml' + role + 'Ontology'))
            base = graph.attrib['{http://www.w3.org/XML/1998/namespace}base']
            outer = graph.find(owl + 'Class')
            inner = outer.find(owl + prop + '/' + owl + 'Class')
            names.append([urljoin(base, elem.get(rdf + 'about') or '#' + elem.attrib[rdf + 'ID'])
                          for elem in (outer, inner)])
        self.assertEqual(names[0], names[1])
        self.assertNotEqual(*names[0])

    def test_restriction_countermodels(self):
        # Check each pair against the original XML with a separate XML
        # implementation. This concerns these fixtures' explicit elements.
        rdf, test = audit['R'], audit['T']
        prop = '{http://www.w3.org/2002/07/owl#}onProperty'
        records = {x.get(rdf + 'about'): x
                   for x in ET.parse(audit['DEFAULT'] / 'all.rdf').getroot()}
        rows = {(u['iri'], u['type']): u for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')}
        # These eight positive tests introduce an onProperty statement only
        # in the conclusion. The universal restriction below is in the premise.
        targets = [u for u in rows.values() if u['evidence'] in
                   {'joint restriction countermodel', 'joint projected restriction countermodel'}]
        self.assertEqual(len(targets), 8)
        self.assertEqual(sum(u['status'] == 'Approved' for u in targets), 7)
        for u in targets:
            with self.subTest(case=u['id']):
                self.assertEqual((u['type'], u['outcome']), ('PositiveEntailmentTest', 'disagreement'))
                iri = u['iri']
                model = rows[iri, 'ConsistencyTest']
                self.assertEqual(model['outcome'], 'joint')
                self.assertIn(model['evidence'], ('joint model', 'joint literal model', 'joint expanded model'))
                src = ET.fromstring(records[iri].findtext(test + 'rdfXmlPremiseOntology'))
                dst = ET.fromstring(records[iri].findtext(test + 'rdfXmlConclusionOntology'))
                self.assertFalse(any(node.tag == prop for node in src.iter()))
                self.assertTrue(any(node.tag == prop for node in dst.iter()))

    def test_universal_restriction_without_witness(self):
        rdf, test = audit['R'], audit['T']
        owl = '{http://www.w3.org/2002/07/owl#}'
        base = '{http://www.w3.org/XML/1998/namespace}base'
        row, = [u for u in csv.DictReader(io.StringIO(self.joint), delimiter='\t')
                if u['evidence'] == 'joint universal restriction countermodel']
        self.assertEqual((row['id'], row['type'], row['status'], row['outcome']),
                         ('WebOnt-allValuesFrom-002', 'NegativeEntailmentTest', 'Approved', 'joint'))
        case, = [x for x in ET.parse(audit['DEFAULT'] / 'all.rdf').getroot()
                 if x.get(rdf + 'about') == row['iri']]
        src = ET.fromstring(case.findtext(test + 'rdfXmlPremiseOntology'))
        dst = ET.fromstring(case.findtext(test + 'rdfXmlNonConclusionOntology'))
        restriction, = src.iter(owl + 'Restriction')
        prop, filler = [urljoin(src.attrib[base], restriction.find(owl + name).attrib[rdf + 'resource'])
                        for name in ('onProperty', 'allValuesFrom')]
        individual, = [x for x in src if x.get(rdf + 'ID') == 'i']
        subject = dst.find(owl + 'Thing')
        self.assertEqual(urljoin(dst.attrib[base], subject.attrib[rdf + 'about']),
                         urljoin(src.attrib[base], '#' + individual.attrib[rdf + 'ID']))
        def tag(iri):
            namespace, local = iri.rsplit('#', 1)
            return '{' + namespace + '#}' + local
        self.assertIsNone(src.find('.//' + tag(prop)))
        witness = subject.find(tag(prop) + '/' + tag(filler))
        self.assertEqual(witness.attrib[rdf + 'nodeID'], 'o')

    def test_strict_rdf_requires_both_sources_and_complete_evidence(self):
        command = [sys.executable, '-B', str(Path(__file__).with_name('owl-catalogue-audit.py')),
                   '--strict-rdf', '--json', '--rdf-joint-table', '-']
        missing = subprocess.run(command, input=self.joint, capture_output=True, text=True)
        self.assertEqual(missing.returncode, 2)
        self.assertIn('requires both', missing.stderr)
        strict = subprocess.run(command + ['--rdf-rule-table', self.folder / 'owl-rdf-rule-transfer.tsv'],
                                input=self.joint, capture_output=True, text=True)
        self.assertEqual(strict.returncode, 1, strict.stderr)
        report = json.loads(strict.stdout)
        self.assertIn('RDF-Based coverage incomplete', report['errors'][0])
        for scope, counts in report['rdfCombined'].items():
            evidence = report['rdfObligations'][scope]
            self.assertEqual(evidence['covered'] + evidence['unpaired'], counts['matches'])
            self.assertEqual(evidence['outstanding'], counts['unknown'] + counts['disagreements']
                             + evidence['unpaired'])
            self.assertEqual(evidence['unpaired'], report['rdfPositive'][scope]['unpaired']
                             + report['rdfNegative'][scope]['unpaired'])
            self.assertEqual(evidence['unpaired'], 0)
            self.assertGreater(evidence['outstanding'], 0)

    def test_joint_command_line(self):
        command = [sys.executable, '-B', str(Path(__file__).with_name('owl-catalogue-audit.py')),
                   '--rdf-joint-table', '-']
        for args, code in [
                (['--json'], 0),
                (['--rdf-rule-table', self.folder / 'owl-rdf-rule-transfer.tsv'], 0),
                (['--rdf-example-table', self.folder / 'owl-rdf-example-models.tsv'], 2),
                (['--rdf-rule-table', '-'], 2)]:
            with self.subTest(args=args):
                proc = subprocess.run(command + args, input=self.joint, capture_output=True, text=True)
                self.assertEqual(proc.returncode, code, proc.stderr)
                if '--json' in args:
                    report = json.loads(proc.stdout)
                    self.assertTrue(report['jointMap'])
                    self.assertEqual(report['rdfOutcomes'], dict(joint=341, disagreement=34, unknown=324))
                elif code == 0:
                    self.assertIn('511 distinct matches, 34 disagreements, 154 unknown', proc.stdout)
                    self.assertIn('385 distinct matches, 23 disagreements, 92 unknown', proc.stdout)
                    self.assertIn('Approved WebOnt-I5.5-005 PositiveEntailmentTest', proc.stdout)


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

    def test_numeric_countermodels_require_negative_entailment(self):
        for task in ('NegativeEntailmentTest', 'PositiveEntailmentTest', 'InconsistencyTest'):
            lines = self.lines.copy()
            i = next(i for i, line in enumerate(lines) if f' {task} ' in line)
            lines[i] = lines[i].replace('StructuralCheck.Evidence.unknown',
                                        'DatatypeCheck.Evidence.numericCountermodel')
            summary = 'OWL structural examples 1/103, 102 unknown, 0 wrong'
            if task == 'NegativeEntailmentTest':
                report = audit['reconcile_structural'](self.census, '\n'.join([*lines, summary]))
                self.assertEqual(report['errors'], [])
                self.assertEqual(report['correctByRequiredMap'], {'real-family': 1})
            else:
                self.assertIn('Wrong structural evidence', self.errors([*lines, summary]))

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


class MappingCatalogue(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Synthetic reader responses on the real keys. Map one premise
        # and conclusion, certifying consistency only. No Lean run needed.
        cls.census = audit['audit'](audit['DEFAULT'])
        cases = cls.census['cases']
        inputs, imports = audit['_mapping_inputs'](audit['DEFAULT'])
        zero = dict.fromkeys(audit['_ANNOTATIONS'], 0)
        cls.lines = ['Unrelated output from another suite']
        cls.indices = {}
        selected = 'bnode2somevaluesfrom'
        for iri, role in sorted(inputs):
            ident = cases[iri]['id']
            m = dict(axioms=1, annotations=zero, profiles=[True] * 3) if ident == selected else None
            row = dict(iri=iri, id=ident, role=role, mapped=m, status='candidate', reason=None,
                       old=zero, oldError=None, annotations=zero, profiles=[True] * 3)
            if m:
                cls.indices[role] = len(cls.lines)
            cls.lines.append('MAPPING-UNIT ' + json.dumps(row))
        summary = dict(inputs=692, mapped=2, syntax=0, error=0, candidate=692, oldCandidates=692,
                       mappedAnnotations=zero, annotations=zero, old=zero)
        cls.lines.append('MAPPING-SUMMARY ' + json.dumps(summary))
        for iri, c in cases.items():
            if 'DIRECT' not in c['semantics'] or 'DL' not in c['species']:
                continue
            for task in c['units']:
                positive = task in ('ConsistencyTest', 'PositiveEntailmentTest')
                mapped = c['id'] == selected
                answer = None
                if mapped:
                    cls.indices[task] = len(cls.lines)
                    if task == 'ConsistencyTest':
                        evidence = 'L4Factoidal.OWL.DatatypeCheck.Evidence.numericModel'
                        answer = True
                    else:
                        evidence = 'L4Factoidal.OWL.StructuralCheck.Evidence.unknown'
                elif 'RDFXML' not in c['normativeSyntax']:
                    evidence = 'no normative RDF/XML'
                else:
                    evidence = 'requires imports' if iri in imports else 'premise outside mapping fragment'
                row = dict(id=c['id'], iri=iri, type=task, status=next(iter(c['status']), 'other'),
                           mapped=mapped, evidence=evidence, expected=positive, answer=answer)
                cls.lines.append('MAPPING-DIRECT ' + json.dumps(row))
        cls.lines += ['Mapping available for 2/411 Direct DL tasks',
                      'MAPPED DIRECT DL: 1 correct, 0 wrong, 410 unknown, 0 error (out of 411)',
                      'MAPPED DIRECT DL Approved: 1 correct, 0 wrong, 349 unknown, 0 error (out of 350)']

    def review(self, lines):
        return audit['reconcile_mapping'](self.census, '\n'.join(lines))

    def alter(self, key, **changes):
        lines = self.lines.copy()
        i = self.indices[key]
        marker, raw = lines[i].split(' ', 1)
        lines[i] = marker + ' ' + json.dumps(dict(json.loads(raw), **changes))
        return '\n'.join(self.review(lines)['errors'])

    def test_mixed_log_and_coverage(self):
        result = self.review(reversed(self.lines))
        self.assertEqual(result['errors'], [])
        self.assertEqual((len(result['documents']), result['mapped']), (692, 2))
        self.assertEqual(result['correctByRequiredMap'], {'real-family': 1})
        self.assertEqual(result['approved']['unknown'], 349)
        for key in ('premise', 'ConsistencyTest'):
            i = self.indices[key]
            self.assertTrue(self.review(self.lines[:i] + self.lines[i+1:])['errors'])
            self.assertTrue(self.review([*self.lines, self.lines[i]])['errors'])
        self.assertTrue(self.review(self.lines[:-1])['errors'])
        self.assertTrue(self.review([*self.lines, 'MAPPING-UNIT {"id":1,"id":1}'])['errors'])

    def test_inputs_and_counts(self):
        for role in ('premise', 'conclusion'):
            self.assertIn('availability mismatch', self.alter(role, mapped=None))
        zero = dict.fromkeys(audit['_ANNOTATIONS'], 0)
        for bad in [dict(id='other'), dict(role='input'), dict(status='error'), dict(oldError='x'),
                    dict(profiles=[1, True, True]), dict(annotations=dict(zero, total=1)),
                    dict(old=dict(zero, attached=False)), dict(annotations=dict(zero, axiomNested=1))]:
            self.assertTrue(self.alter('premise', **bad))
        self.assertIn('MAPPING-SUMMARY', self.alter('premise', old=dict(zero, assertions=1)))

    def test_answer_and_certificate(self):
        for changes in [dict(status='other'), dict(expected=False), dict(answer=1), dict(answer=None),
                        dict(mapped=False), dict(answer=False),
                        dict(evidence='L4Factoidal.OWL.StructuralCheck.Evidence.numericModel'),
                        dict(evidence='L4Factoidal.OWL.DatatypeCheck.Evidence.numericClash')]:
            self.assertTrue(self.alter('ConsistencyTest', **changes))
        self.assertIn('evidence', self.alter('PositiveEntailmentTest', answer=True))


class ProfileCatalogue(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.census = audit['audit'](audit['DEFAULT'])
        r = subprocess.run([gate['PROBE'], *gate['JOBS']['profiles']], cwd=gate['LEAN'],
                           capture_output=True, text=True)
        if r.returncode not in (0, 1):
            raise RuntimeError(r.stderr)
        cls.lines = r.stdout.splitlines()
        cls.rows = [(i, json.loads(line.removeprefix('PROFILE-UNIT ')))
                    for i, line in enumerate(cls.lines) if line.startswith('PROFILE-UNIT ')]

    def score(self, lines):
        return audit['reconcile_profiles'](self.census, '\n'.join(lines))

    def alter(self, i, row):
        lines = self.lines.copy()
        lines[i] = 'PROFILE-UNIT ' + json.dumps(row)
        return self.score(lines)

    def test_scores_and_provenance(self):
        r = self.score(reversed(self.lines))
        self.assertEqual(r['errors'], [])
        self.assertEqual(r['unlabelled'], {'EL': [], 'QL': [], 'RL': ['RoleChainViolationLumen']})
        self.assertEqual(r['comparisons'], {'same': 55, 'different': 0})
        self.assertEqual(r['skipped'], {'fallback': 3, 'conflict': 2})
        self.assertEqual(r['routes'], {'dl': 100, 'rdf': 290, 'functional': 23, **r['skipped']})
        self.assertEqual(r['independentRoutes'], {**r['routes'], 'dl': 103, 'rdf': 287})
        self.assertEqual(len(r['contexts']), 3)
        self.assertEqual(r['headers'], {'strict': 51, 'tolerant': 51, 'invalid': 1})
        for p in audit['PROFILES']:
            group = self.census['profileIdentification'][p]
            for key in ('corpus', 'independent'):
                self.assertEqual(r[key][p]['total'], group['positive'] + group['negative'])
                self.assertEqual(r['approved'][key][p]['total'], 355)

    def test_replacement_and_bad_json(self):
        (i, row), (_, other) = self.rows[:2]
        errors = '\n'.join(self.alter(i, other)['errors'])
        self.assertIn('Duplicate profile unit', errors)
        self.assertIn('Missing profile unit', errors)
        for invalid in ('', '[]', '{invalid', '{"id":"a","id":"b"}',
                        json.dumps(row).replace('"iri":', '"iri":"x","iri":')):
            with self.subTest(invalid=invalid):
                bad = self.score([*self.lines, 'PROFILE-UNIT ' + invalid])
                self.assertIn('Invalid PROFILE-UNIT', '\n'.join(bad['errors']))
        for key in row:
            with self.subTest(missing=key):
                self.assertTrue(self.alter(i, {k: v for k, v in row.items() if k != key})['errors'])

    def test_schema_and_identity(self):
        i, row = self.rows[0]
        for key, value in dict(id=self.rows[1][1]['id'], iri='urn:missing', headers='strict',
                               route='bad', corpus=[0, False, False], functional=False,
                               independent=[False, False], independentRoute='other', unexpected=True).items():
            with self.subTest(key=key):
                self.assertTrue(self.alter(i, {**row, key: value})['errors'])

    def test_routes_and_headers(self):
        for route, changes in [
            ('dl', dict(corpus=[True] * 3)),
            ('conflict', dict(corpus=[True] * 3)),
            ('functional', dict(route='rdf')),
            ('fallback', dict(route='functional')),
            ('fallback', dict(functional=None)),
            ('rdf', dict(route='undecided')),
            ('rdf', dict(functional=[False] * 3)),
        ]:
            i, row = next(pair for pair in self.rows if pair[1]['route'] == route)
            with self.subTest(route=route, changes=changes):
                self.assertTrue(self.alter(i, {**row, **changes})['errors'])
        i, row = next(pair for pair in self.rows if len(set(pair[1]['headers'])) == 2)
        for headers in ([], ['invalid'], ['strict', 1], row['headers'][::-1]):
            self.assertTrue(self.alter(i, dict(row, headers=headers))['errors'])

    def test_comparisons_require_both_sources(self):
        # A fallback cannot serve as both sides of a comparison.
        i, row = next(pair for pair in self.rows if pair[1]['route'] == 'fallback')
        bad = self.alter(i, dict(row, route='rdf', independentRoute='rdf'))
        self.assertEqual(bad['comparisons']['same'], 56)
        self.assertTrue(bad['errors'])
        i, row = next(pair for pair in self.rows
                      if pair[1]['route'] == 'rdf' and pair[1]['functional'] is not None)
        bad = self.alter(i, dict(row, functional=[not b for b in row['functional']]))
        self.assertEqual(bad['comparisons']['different'], 1)
        self.assertTrue(bad['errors'])

    def test_route_diagnostics(self):
        for tag in ('PROFILE-CONTEXT ', 'PROFILE-FALLBACK '):
            line = next(s for s in self.lines if s.startswith(tag))
            self.assertTrue(self.score([*self.lines, line])['errors'])
            self.assertTrue(self.score([s for s in self.lines if not s.startswith(tag)])['errors'])
        self.assertTrue(self.score([s.replace('rdf to dl', 'rdf to unknown') for s in self.lines])['errors'])
        i, row = next(pair for pair in self.rows if pair[1]['independent'] != pair[1]['corpus'])
        self.assertTrue(self.alter(i, dict(row, independent=row['corpus']))['errors'])
        i, row = next(pair for pair in self.rows if pair[1]['route'] == 'rdf')
        bad = self.alter(i, dict(row, corpus=None, independent=None,
                                 route='undecided', independentRoute='undecided'))
        self.assertEqual(bad['corpus']['EL']['undecided'], 1)
        self.assertEqual(bad['independent']['EL']['total'], 418)
        self.assertTrue(bad['errors'])

    def test_polarity_and_independent_reading(self):
        i, row = next(pair for pair in self.rows if pair[1]['route'] == 'rdf'
                      and pair[1]['functional'] is None
                      and self.census['cases'][pair[1]['iri']]['units'] == ['ConsistencyTest'])
        opposite = [not b for b in row['corpus']]
        bad = self.alter(i, dict(row, independent=opposite))
        self.assertIn('without a conclusion', '\n'.join(bad['errors']))
        bad = self.alter(i, dict(row, corpus=opposite, independent=opposite))
        self.assertIn('summary', '\n'.join(bad['errors']))
        self.assertNotEqual(bad['corpus'], self.score(self.lines)['corpus'])

    def test_summaries(self):
        for line in self.lines:
            if line.startswith(('all.rdf ProfileIdentificationTest', 'all.rdf profile verdicts',
                                'PROFILE EXPECTATIONS', 'UNLABELLED ')):
                with self.subTest(line=line):
                    self.assertTrue(self.score([*self.lines, line])['errors'])
                    self.assertTrue(self.score([s for s in self.lines if s != line])['errors'])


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
