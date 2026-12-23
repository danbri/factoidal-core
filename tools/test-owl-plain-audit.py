#!/usr/bin/env python3
"""Mutation tests for the exact RDF/XML replay and its two projected controls."""
import runpy
import unittest
from pathlib import Path

plain = runpy.run_path(str(Path(__file__).with_name('owl-plain-audit.py')))
POSITIVE = 'PositiveEntailmentTest'
CONSISTENCY = 'ConsistencyTest'
SAME = 'WebOnt-sameAs-001'
BLANK = 'WebOnt-I5.1-001'
OTHER = 'New-Feature-DataQCR-001'
IMPORTED = 'WebOnt-imports-011'
NO_XML = 'Qualified-cardinality-boolean'


def change(text, ident=SAME, task=POSITIVE, **changes):
    header, *rows = text.splitlines()
    index, = (i for i, row in enumerate(rows) if row.startswith(f'{ident}\t{task}\t'))
    fields = rows[index].split('\t')
    for key, value in changes.items():
        fields[header.split('\t').index(key)] = value
    rows[index] = '\t'.join(fields)
    return '\n'.join([header, *rows])


def reverse(text):
    header, *rows = text.splitlines()
    return '\n'.join([header, *reversed(rows)])


class ExactDocuments(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inventory = plain['inventory']()
        cls.inputs = {key: plain[name].read_text(encoding='utf-8') for key, name in
                      [('table', 'PLAIN'), ('rules', 'RULES'), ('joint', 'JOINT')]}

    def audit(self, **edits):
        return plain['reconcile'](*self.inventory, **(self.inputs | edits))

    def refused(self, message, **edits):
        report = self.audit(**edits)
        self.assertIn(message, '\n'.join(report['errors']))
        self.assertNotIn('exact', report)

    def test_inventory_and_order(self):
        expected = dict(total=201, parsed=194, unknown=197, exact=4, approvedExact=1, errors=[],
                        evidence={'import context': 4, 'no normative RDF/XML': 3,
                                  'no proof': 190, 'plain equality': 4})
        expected['documents'] = dict(
            all=dict(total=699, projected=495, exactOnly=4, covered=499,
                     disagreements=30, unpaired=0, unknown=170),
            approved=dict(total=500, projected=371, exactOnly=1, covered=372,
                          disagreements=19, unpaired=0, unknown=109))
        self.assertEqual(self.audit(), expected)
        for key, text in self.inputs.items():
            with self.subTest(key=key):
                self.assertEqual(self.audit(**{key: reverse(text)}), expected)

    def test_format(self):
        header, row, *rest = self.inputs['table'].splitlines()
        self.refused('header', table='')
        self.refused('header', table='\n'.join([header + '\t', row, *rest]))
        self.refused('Malformed', table='\n'.join([header, row + '\textra', *rest]))

    def test_missing_duplicate_and_metadata_in_each_run(self):
        for key, text in self.inputs.items():
            with self.subTest(key=key):
                header, row, *rest = text.splitlines()
                self.refused('Missing', **{key: '\n'.join([header, *rest])})
                self.refused('duplicate', **{key: '\n'.join([header, row, row, *rest])})
                self.refused('metadata', **{key: change(text, status='Proposed')})
                self.refused('metadata', **{key: change(text, id='WebOnt-FunctionalProperty-002')})
                self.refused('Unexpected', **{key: change(text, iri='urn:unlisted')})
                self.refused('Unexpected', **{key: change(text, type='NegativeEntailmentTest')})

    def test_no_other_credit_or_polarity(self):
        for outcome, evidence in [('disagreement', 'joint countermodel'), ('joint', 'joint range'),
                                  ('exact', 'joint shared value equality'), ('unknown', 'plain equality'),
                                  ('correct', 'plain equality'), ('exact', 'no proof')]:
            with self.subTest(outcome=outcome, evidence=evidence):
                self.refused('outcome or evidence', table=change(self.inputs['table'],
                                                               outcome=outcome, evidence=evidence))

    def test_exclusions(self):
        for ident in (IMPORTED, NO_XML):
            with self.subTest(ident=ident):
                self.refused('outcome or evidence', table=change(self.inputs['table'], ident,
                                                               evidence='no proof'))
                self.refused('outcome or evidence', table=change(self.inputs['table'], ident,
                                                               outcome='exact', evidence='plain equality'))
        self.refused('outcome or evidence', table=change(self.inputs['table'], OTHER, evidence='import context'))
        # All three agree on dropping the import, contrary to all.rdf.
        self.refused('input diagnosis', table=change(self.inputs['table'], IMPORTED, evidence='no proof'),
                     rules=change(self.inputs['rules'], IMPORTED, evidence='no evidence'),
                     joint=change(self.inputs['joint'], IMPORTED, evidence='no evidence'))

    def test_projected_obstacles_and_disagreements(self):
        self.refused('non-resource', rules=change(self.inputs['rules'], evidence='no evidence'),
                     joint=change(self.inputs['joint'], evidence='no evidence'))
        self.refused('input diagnostics', rules=change(self.inputs['rules'], evidence='no evidence'))
        self.refused('non-resource', joint=change(self.inputs['joint'], outcome='disagreement',
                                                 evidence='joint projected countermodel'))
        self.refused('non-resource', joint=change(self.inputs['joint'], outcome='joint',
                                                 evidence='joint shared value equality'))

    def test_same_premise_model(self):
        for outcome, evidence in [('unknown', 'non-resource term'), ('joint', 'joint minimum model'),
                                  ('disagreement', 'joint datatype clash')]:
            with self.subTest(outcome=outcome, evidence=evidence):
                self.refused('same premise', joint=change(self.inputs['joint'], task=CONSISTENCY,
                                                         outcome=outcome, evidence=evidence))

    def test_blank_key_model(self):
        self.refused('matches', table=change(self.inputs['table'], BLANK, outcome='unknown',
                                             evidence='no proof'))
        self.refused('same premise', joint=change(self.inputs['joint'], BLANK, CONSISTENCY,
                                                  outcome='unknown', evidence='non-resource term'))
        literal = change(self.inputs['joint'], BLANK, CONSISTENCY, evidence='joint literal model')
        self.refused('same premise', joint=literal)
        self.refused('same premise', joint=change(self.inputs['joint'], SAME, CONSISTENCY,
                                                  evidence='joint blank key model'))
        # Swapping methods preserves both the number of proofs and the model counts.
        self.refused('same premise', joint=change(literal, SAME, CONSISTENCY,
                                                  evidence='joint blank key model'))

    def test_same_counts_wrong_cases(self):
        missing = change(self.inputs['table'], outcome='unknown', evidence='no proof')
        self.refused('matches', table=missing)
        # Replace the Approved proof with a different Approved literal case.
        # Supply two plausible unknowns and keep its valid joint literal model.
        swapped = change(missing, OTHER, outcome='exact', evidence='plain equality')
        self.refused('matches', table=swapped, joint=change(self.inputs['joint'], OTHER,
                                                          outcome='unknown', evidence='non-resource term'))


if __name__ == '__main__':
    unittest.main()
