#!/usr/bin/env python3
"""Replay and mutation controls for the RL-labelled RDF-Based evidence audit."""
import csv
import io
import runpy
import unittest
from pathlib import Path

audit = runpy.run_path(str(Path(__file__).with_name('owl-rl-evidence-audit.py')))
POSITIVE = 'PositiveEntailmentTest'
NEGATIVE = 'NegativeEntailmentTest'
CONSISTENCY = 'ConsistencyTest'


def change(text, ident, task, **edits):
    header, *rows = text.splitlines()
    i, = (i for i, row in enumerate(rows) if row.startswith(f'{ident}\t{task}\t'))
    fields = rows[i].split('\t')
    for name, value in edits.items():
        fields[header.split('\t').index(name)] = value
    rows[i] = '\t'.join(fields)
    return '\n'.join([header, *rows])


def tsv(rows):
    out = io.StringIO()
    audit['write_tsv'](rows, out)
    return out.getvalue()


class RLEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.inputs = {k: audit['PLAIN'][k.upper()].read_text(encoding='utf-8') for k in ('rules', 'joint', 'plain')}
        cls.inventory = audit['inventory']()
        cls.rows = audit['evidence'](*cls.inventory[:3], **cls.inputs)
        cls.by_key = {(u['id'], u['type']): u for u in cls.rows}

    def replay(self, **edits):
        return audit['evidence'](*self.inventory[:3], **(self.inputs | edits))

    def test_inventory(self):
        cases = {i: c for i, c in self.inventory[0]['cases'].items() if 'profile-RL.rdf' in c['slices']}
        self.assertEqual(len(cases), 91)
        represented = {u['iri'] for u in self.rows}
        self.assertEqual({cases[i]['id'] for i in cases.keys() - represented}, {'WebOnt-imports-013'})
        self.assertEqual(represented, {i for i, c in cases.items() if c['units']})
        self.assertEqual(len(self.by_key), 126)
        self.assertEqual(audit['score'](self.rows), dict(
            tasks=126, applicable=122, excluded=4, eligible=115, matches=103, exactOnly=1,
            disagreements=7, unknown=12, unpaired=0, modelTasks=80, jointlyModelled=73))
        approved = [u for u in self.rows if u['status'] == 'Approved']
        self.assertEqual(audit['score'](approved), dict(
            tasks=102, applicable=98, excluded=4, eligible=93, matches=86, exactOnly=1,
            disagreements=7, unknown=5, unpaired=0, modelTasks=58, jointlyModelled=57))
        self.assertEqual(sum(u['approvedSample'] for u in self.rows), 98)
        self.assertEqual({k for k, u in self.by_key.items() if u['outcome'] == 'excluded'},
                         {(c, t) for c in ('WebOnt-I4.6-005-Direct', 'WebOnt-equivalentClass-008-Direct')
                          for t in (CONSISTENCY, POSITIVE)})
        for u in self.rows:
            if u['rdfBased'] == 'negative':
                self.assertFalse(u['approvedSample'] or u['source'] or u['ruleEvidence'] or u['jointEvidence'])
        self.assertEqual(self.by_key['DisjointClasses-001', POSITIVE]['outcome'], 'disagreement')
        self.assertEqual(self.by_key['New-Feature-ObjectQCR-002', CONSISTENCY]['outcome'], 'match')
        self.assertEqual(self.by_key['New-Feature-ObjectQCR-002', POSITIVE]['outcome'], 'disagreement')
        self.assertEqual(self.by_key['WebOnt-I5.8-007', NEGATIVE]['outcome'], 'match')
        self.assertEqual(self.by_key['WebOnt-sameAs-001', POSITIVE]['source'], 'exact')
        self.assertEqual(self.by_key['WebOnt-sameAs-001', CONSISTENCY]['source'], 'joint')

    def test_order_independence_and_unique_keys(self):
        reversed_inputs = {}
        for k, text in self.inputs.items():
            header, *rows = text.splitlines()
            reversed_inputs[k] = '\n'.join([header, *reversed(rows)])
        baseline = tsv(self.rows)
        self.assertEqual(baseline, tsv(self.replay(**reversed_inputs)))
        observed = list(csv.DictReader(io.StringIO(baseline), delimiter='\t'))
        self.assertEqual(len(observed), len(self.rows))
        self.assertEqual({(u['id'], u['type']) for u in observed}, set(self.by_key))

    def test_all_replays_checked_before_selection(self):
        for k, text in self.inputs.items():
            header, row, *rest = text.splitlines()
            with self.subTest(k=k):
                for bad, reason in [
                        ('', 'header'), ('\n'.join([header, *rest]), 'Missing'),
                        (text + '\n' + row, 'duplicate'),
                        (change(text, 'WebOnt-sameAs-001', POSITIVE, status='Proposed'), 'metadata'),
                        (change(text, 'WebOnt-sameAs-001', POSITIVE, iri='urn:unknown'), 'Unexpected')]:
                    with self.assertRaisesRegex(ValueError, reason):
                        self.replay(**{k: bad})
        with self.assertRaisesRegex(ValueError, 'Conflicting'):
            self.replay(rules=change(self.inputs['rules'], 'DisjointClasses-001', POSITIVE,
                                     outcome='correct', evidence='implication'))
        with self.assertRaisesRegex(ValueError, 'corresponding joint model'):
            self.replay(joint=change(self.inputs['joint'], 'WebOnt-sameAs-001', CONSISTENCY,
                                     outcome='unknown', evidence='non-resource term'))

    def test_eligibility_is_independent_of_replays(self):
        # Both projected replays agree on an invented reader success.
        edits = {name: change(self.inputs[name], 'WebOnt-imports-011', CONSISTENCY,
                              evidence='no evidence') for name in ('rules', 'joint')}
        with self.assertRaisesRegex(ValueError, 'reader eligibility'):
            self.replay(**edits)
        census, imports, eligibility = self.inventory[:3]
        iri = self.by_key['WebOnt-I4.6-005-Direct', POSITIVE]['iri']
        with self.assertRaisesRegex(ValueError, 'Unresolved'):
            audit['evidence'](census, imports, eligibility | {iri: dict(eligibility[iri], rdfBased='missing')},
                              **self.inputs)
        with self.assertRaisesRegex(ValueError, 'replay: invalid census'):
            audit['evidence'](dict(census, errors=['invalid census']), imports, eligibility, **self.inputs)

    def test_unpaired_premise_and_goal_are_not_matches(self):
        joint = change(self.inputs['joint'], 'chain2trans1', CONSISTENCY,
                       outcome='unknown', evidence='no evidence')
        joint = change(joint, 'WebOnt-I4.6-004', NEGATIVE, evidence='joint countermodel')
        rows = self.replay(joint=joint)
        self.assertEqual({(u['id'], u['type'], u['missingModel']) for u in rows if u['outcome'] == 'unpaired'},
                         {('chain2trans1', POSITIVE, 'premise'), ('WebOnt-I4.6-004', NEGATIVE, 'non-conclusion')})
        baseline = audit['score']([u for u in self.rows if u['approvedSample']])
        approved = audit['score']([u for u in rows if u['approvedSample']])
        self.assertEqual(approved['matches'], baseline['matches'] - 3)
        self.assertEqual(approved['jointlyModelled'], baseline['jointlyModelled'] - 2)
        self.assertEqual(approved['unpaired'], baseline['unpaired'] + 2)

    def test_import_options_and_model_coverage(self):
        for mode in audit['IMPORTS']['MODES']:
            with self.subTest(mode=mode):
                rows = self.replay(mode=mode)
                changes = [u for u in rows if u != self.by_key[u['id'], u['type']]]
                self.assertEqual([(u['id'], u['type'], u['reader'], u['source']) for u in changes],
                                 [('WebOnt-imports-011', t, 'import context', f'import:{mode}')
                                  for t in (CONSISTENCY, POSITIVE)])
                self.assertEqual(changes[0]['outcome'], 'match')
                self.assertEqual(changes[1]['outcome'], 'disagreement' if mode == 'rootOnly' else 'match')
                sample = [u for u in rows if u['approvedSample']]
                models = [u for u in sample if u['type'] in audit['MODEL_TASKS']]
                self.assertEqual(len(models), 58)
                self.assertTrue(all(u['outcome'] == 'match' and not u['missingModel'] for u in models))
                score = audit['score'](sample)
                self.assertEqual(score['jointlyModelled'], len(models))
                self.assertEqual(score['matches'], 87 if mode == 'rootOnly' else 88)
                self.assertEqual(score['eligible'], 93)
        with self.assertRaisesRegex(ValueError, 'Unknown premise'):
            self.replay(mode='all')

    def test_import_witness_and_identity_checked_before_slicing(self):
        first, chains = [(audit['IMPORTS']['RESULTS'] / f'owl-rdf-{stem}.tsv').read_text(encoding='utf-8')
                         for stem in ('imports', 'import-chains')]
        bad = change(first, 'WebOnt-imports-011', CONSISTENCY, withSupport='unknown')
        with self.assertRaisesRegex(ValueError, 'consistency witness'):
            self.replay(mode='selected', tables=(bad, chains))
        # This Proposed case is outside the RL slice.
        bad = change(chains, 'WebOnt-imports-002', NEGATIVE, status='Approved')
        with self.assertRaisesRegex(ValueError, 'mislabelled'):
            self.replay(mode='selected', tables=(first, bad))

    def test_forward_mapping_is_independent_of_import_selection(self):
        table = audit['FORWARD']['TABLE'].read_text(encoding='utf-8')
        for mode, matches, pending in [('single', 106, 2), ('selected', 108, 0)]:
            with self.subTest(mode=mode):
                baseline = self.replay(mode=mode)
                self.assertEqual(self.replay(mode=mode, forward=table), baseline)
                rows = self.replay(mode=mode, forward=table, prefix_mode='tolerant')
                self.assertEqual(rows, self.replay(mode=mode, forward=table, prefix_mode='tolerant',
                                                   omit_forward_facets=True))
                changes = [u for old, u in zip(baseline, rows) if old != u]
                self.assertEqual({u['id'] for u in changes}, {'functionality-clash', 'string-integer-clash',
                                                              'Plus and Minus Zero are Distinct'})
                self.assertEqual({(u['type'], u['reader'], u['source'], u['outcome']) for u in changes},
                                 {('InconsistencyTest', 'no normative RDF/XML', 'forward:tolerant', 'match')})
                self.assertEqual(audit['score'](rows)['matches'], matches)
                sample = [u for u in rows if u['approvedSample']]
                self.assertEqual(audit['forward_score'](sample),
                                 dict(proved=3, strictPrefixes=0, facetCounted=0, disagreements=0))
                score = audit['score'](sample)
                self.assertEqual(score['unknown'], pending)
                self.assertEqual(score['matches'], 91 - pending)
                self.assertEqual(score['disagreements'], 7)
                self.assertEqual(score['eligible'], 93)
                self.assertEqual(score['jointlyModelled'], 57 if mode == 'single' else 58)

    def test_forward_disagreement_on_simulated_rl_label(self):
        # The real restriction premises are outside the RL slice. Move one
        # expected-consistent case into it to exercise the shared verdict.
        table = audit['FORWARD']['TABLE'].read_text(encoding='utf-8')
        census, imports, eligibility = self.inventory[:3]
        iri, = [i for i, c in census['cases'].items() if c['id'] == 'Consistent-dateTime']
        case = census['cases'][iri]
        label = audit['SLICE']
        counts = census['catalogues'][label]
        cases = census['cases'] | {iri: dict(case, profile=['RL'], slices=[label, *case['slices']])}
        catalogues = census['catalogues'] | {label: dict(counts, units=counts['units'] + 1, cases=counts['cases'] + 1)}
        args = dict(census, cases=cases, catalogues=catalogues), imports, eligibility
        rows = audit['evidence'](*args, **self.inputs, forward=table, prefix_mode='tolerant')
        changed, = [u for u in rows if u['iri'] == iri]
        self.assertEqual((changed['outcome'], changed['source']), ('disagreement', 'forward:tolerant:facets'))
        self.assertEqual(audit['forward_score'](rows),
                         dict(proved=4, strictPrefixes=0, facetCounted=1, disagreements=1))
        self.assertEqual(audit['score'](rows)['jointlyModelled'], audit['score'](self.rows)['jointlyModelled'])
        for options in ({}, dict(prefix_mode='tolerant', omit_forward_facets=True)):
            filtered = audit['evidence'](*args, **self.inputs, forward=table, **options)
            row, = [u for u in filtered if u['iri'] == iri]
            self.assertEqual((row['outcome'], row['source']), ('unknown', ''))

    def test_forward_identity_checked_before_slicing(self):
        table = audit['FORWARD']['TABLE'].read_text(encoding='utf-8')
        # This Approved task is outside the RL slice.
        bad = change(table, 'inconsistent_datatypes', 'InconsistencyTest', status='Proposed')
        with self.assertRaisesRegex(ValueError, 'metadata'):
            self.replay(forward=bad, mode='selected')
        with self.assertRaisesRegex(ValueError, 'header'):
            self.replay(forward='')

    def test_overlap_gives_one_match(self):
        rows = self.replay(joint=change(self.inputs['joint'], 'chain2trans1', POSITIVE,
                                        outcome='joint', evidence='joint range'))
        self.assertEqual(audit['score'](rows), audit['score'](self.rows))
        self.assertEqual([u['source'] for u in rows if u['source'] == 'rule+joint'], ['rule+joint'])

    def test_native_log(self):
        census, _, _, fields = self.inventory
        args = census, fields, self.rows
        diag = ('cases=91 units=126 triples_parsed=1266 closure_rounds=476 clashes=14 cap_hits=0 '
                'parse_failures=0 refuter_passes=0 refuter_flips_to_fail=0 pe_no_negation_goal=0 '
                'pe_refuter_budget=0 pe_countermodel=0 ne_refuter_checked=0')
        log = '\n'.join([
            'OWL 2 (2012) operation reasoning, corpus ../../third_party/testing/owl',
            'regime: extended RL closure with comprehension, closure fuel 100, cap 30000 ms',
            'conclusion matching: single blank-node mapping',
            'engine self-check: cax-sco fires = true, unrelated triple absent = true',
            *audit['probe_lines'](*args),
            f'HARNESS-DIAG-OWL profile-RL.rdf: {diag} wall_ms=399',
            f'HARNESS-DIAG-OWL TOTAL: {diag}'])
        audit['check_probe'](*args, log)
        for old, new in [('58 consistency', '54 consistency'), ('98 pass', '102 pass'),
                         ('91 test cases', '90 test cases'), ('86 of 91', '85 of 91'),
                         ('extended RL closure with comprehension', 'dl'), ('126 pass', '125 pass'),
                         ('cap_hits=0', 'cap_hits=1'), ('parse_failures=0', 'parse_failures=1'),
                         ('units=126', 'units=126 units=125'), ('refuter_passes=0', 'refuter_passes=1')]:
            with self.subTest(old=old):
                self.assertIn(old, log)
                with self.assertRaises(ValueError):
                    audit['check_probe'](*args, log.replace(old, new))
        for bad in ('', log + '\n' + log, log + '\nFAILURE: unexpected', log.rsplit('\n', 1)[0]):
            with self.assertRaises(ValueError):
                audit['check_probe'](*args, bad)


if __name__ == '__main__':
    unittest.main()
