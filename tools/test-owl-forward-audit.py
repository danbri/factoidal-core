#!/usr/bin/env python3
"""Inventory, polarity and non-overlap checks for the Functional Syntax replay."""
import csv
import re
import runpy
import unittest
import xml.etree.ElementTree as ET
from pathlib import Path

audit = runpy.run_path(str(Path(__file__).with_name('owl-forward-audit.py')))


class ForwardEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = audit['inventory']()
        cls.table = audit['TABLE'].read_text(encoding='utf-8')
        cls.rows = audit['validated_rows'](cls.source['census'], cls.source['imports'], cls.table)

    def replay(self, **changes):
        return audit['reconcile'](**(self.source | {'table': self.table, 'prefix_mode': 'tolerant'} | changes))

    def test_default_counts_only_strict_header_proofs(self):
        report = audit['reconcile'](**self.source, table=self.table)
        for name, group in report.items():
            self.assertEqual(group['prefixMode'], 'strict')
            self.assertEqual(group['counted'], 0)
            self.assertEqual(group['facetCounted'], 0)
            self.assertEqual(group['forwardDisagreements'], 0)
            self.assertEqual(group['covered'], group['withSelected'])
            self.assertEqual(group['proved'], 16 if name == 'all' else 15)
        self.assertEqual(self.replay(prefix_mode='strict', omit_forward_facets=True),
                         {k: dict(v, omitForwardFacets=True) for k, v in report.items()})
        with self.assertRaisesRegex(ValueError, 'Unknown prefix'):
            self.replay(prefix_mode='unrestricted')

    def test_evidence(self):
        # Independently inventory the pinned anonymous restriction premises.
        # The other restriction premise names its ontology and has a goal.
        catalogue = audit['PLAIN']['CATALOGUE']
        t, r = catalogue['T'], catalogue['R']
        iris = {iri for iri, _ in self.rows}
        restrictions = {}
        for case in ET.parse(catalogue['DEFAULT'] / 'all.rdf').findall(t + 'TestCase'):
            if case.attrib[r + 'about'] not in iris:
                continue
            doc = case.findtext(t + 'fsPremiseOntology')
            if re.search(r'\bOntology\s*\(\s*Declaration\s*\(', doc) and re.search(r'\bDatatypeRestriction\s*\(', doc):
                restrictions[case.findtext(t + 'identifier')] = 'printed Table 5.7'
        self.assertEqual(len(restrictions), 7)
        found = {u['id']: u['evidence'] for u in self.rows.values() if u['outcome'] != 'unknown'}
        self.assertEqual(found, {
            **restrictions,
            'Different types in Datatype Restrictions and Complement': 'excluded intersection',
            'functionality-clash': 'functional values',
            'Inconsistent Byte Filler': 'enumeration outside range',
            'Inconsistent Data Complement with the Restrictions': 'excluded intersection',
            'inconsistent_datatypes': 'incompatible fillers',
            'inconsistent-integer-filler': 'excluded class',
            'Minus Infinity is not in owl:real': 'enumeration with negative assertion',
            'Plus and Minus Zero are Distinct': 'functional values',
            'string-integer-clash': 'range conflict'})
        self.assertEqual(len(iris), 23)
        self.assertEqual({u['id'] for u in self.rows.values() if audit['verdict'](u, 'tolerant') == 'disagreement'},
                         {'consistent-dataproperty-disjointness', 'Consistent-dateTime'})
        report = self.replay()
        self.assertEqual(report['all'], dict(
            forwardTasks=26, proved=16, strictPrefixes=0, prefixMode='tolerant', counted=16,
            forwardMatches=14, forwardDisagreements=2, omitForwardFacets=False, facetProofs=7, facetCounted=7,
            total=699, projected=511,
            withExact=515, withSelected=523, covered=537, disagreements=36, unpaired=0, unknown=126))
        self.assertEqual(report['approved'], dict(
            forwardTasks=21, proved=15, strictPrefixes=0, prefixMode='tolerant', counted=15,
            forwardMatches=13, forwardDisagreements=2, omitForwardFacets=False, facetProofs=6, facetCounted=6,
            total=500, projected=385,
            withExact=386, withSelected=388, covered=401, disagreements=25, unpaired=0, unknown=74))
        header, *rows = self.table.splitlines()
        self.assertEqual(self.replay(table='\n'.join([header, *reversed(rows)])), report)

    def test_direct_answers_are_independent_of_the_printed_rdf_guard(self):
        # Join the separate checked replay by task and syntax. These
        # answers must never be used to choose an RDF-Based result.
        facets = {key: r for key, r in self.rows.items() if r['evidence'] == audit['FACETS']}
        with audit['TABLE'].with_name('owl-checked-structural.tsv').open(encoding='utf-8') as f:
            direct = [r for r in csv.DictReader(f, delimiter='\t') if r['syntax'] == 'FUNCTIONAL'
                      and (r['iri'], r['type']) in facets]
        self.assertCountEqual([(r['iri'], r['type']) for r in direct], list(facets))
        for row in direct:
            key = row['iri'], row['type']
            self.assertEqual(row['prefix'], facets[key]['prefix'])
            self.assertEqual(row['fragments'], 'true' if row['type'] == 'ConsistencyTest' else 'false')
            if row['status'] == 'Approved':
                self.assertEqual(row['universal'], row['fragments'])

    def test_withhold_forward_facets_only(self):
        report = self.replay(omit_forward_facets=True)
        for name, matches, disagreements, unknown in [('all', 532, 34, 133), ('approved', 397, 23, 80)]:
            group = report[name]
            self.assertTrue(group['omitForwardFacets'])
            self.assertEqual(group['facetProofs'], 7 if name == 'all' else 6)
            self.assertEqual(group['facetCounted'], 0)
            self.assertEqual(group['counted'], 9)
            self.assertEqual(group['forwardMatches'], 9)
            self.assertEqual(group['forwardDisagreements'], 0)
            self.assertEqual((group['covered'], group['disagreements'], group['unknown']),
                             (matches, disagreements, unknown))
        # Omitted rows must still be validated before applying the option.
        with self.assertRaisesRegex(ValueError, 'outcome or evidence'):
            self.replay(omit_forward_facets=True, table=self.table.replace('printed Table 5.7', 'facet', 1))

    def test_identity_and_format(self):
        header, row, *rest = self.table.splitlines()
        for bad in ('', self.table.replace('status', 'type', 1), '\n'.join([header, *rest]),
                    self.table + '\n' + row, self.table.replace(row, row + '\t'),
                    self.table.replace('Approved', 'Proposed', 1),
                    self.table.replace('functionality-clash', 'string-integer-clash', 1),
                    self.table.replace('http://owl.semanticweb.org', 'urn:other', 1)):
            with self.subTest(table=bad[:45]), self.assertRaises(ValueError):
                self.replay(table=bad)

    def test_only_valid_inconsistency_proofs(self):
        for old, new in [('\tinconsistent\t', '\tunknown\t'), ('\tinconsistent\t', '\tconsistent\t'),
                         ('functional values', 'range'), ('range conflict', 'no proof')]:
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, 'outcome or evidence'):
                self.replay(table=self.table.replace(old, new, 1))
        for evidence in audit['CLASHES']:
            bad = '\n'.join(line.replace('unknown\tno proof', f'inconsistent\t{evidence}')
                            if '\tPositiveEntailmentTest\t' in line else line for line in self.table.splitlines())
            with self.subTest(evidence=evidence), self.assertRaisesRegex(ValueError, 'outcome or evidence'):
                audit['validated_rows'](self.source['census'], self.source['imports'], bad)
            bad = self.table.replace(f'inconsistent\t{evidence}\t', f'unknown\t{evidence}\t', 1)
            with self.subTest(evidence=evidence), self.assertRaisesRegex(ValueError, 'outcome or evidence'):
                audit['validated_rows'](self.source['census'], self.source['imports'], bad)

    def test_polarity_applies_to_every_proof_method(self):
        before = 'consistent-integer-filler\tConsistencyTest\tApproved\tunknown\tno proof'
        changed = self.table.replace(before, before.replace('unknown\tno proof', 'inconsistent\tfunctional values'))
        result = self.replay(table=changed, omit_forward_facets=True)['all']
        self.assertEqual(result['forwardMatches'], 9)
        self.assertEqual(result['forwardDisagreements'], 1)
        self.assertEqual(result['covered'], 532)
        self.assertEqual(result['disagreements'], 35)

    def test_unknown_withdraws_one_match_or_disagreement(self):
        # Removing one witness must not remove a second task with the same proof method.
        baseline = self.replay()
        for line in self.table.splitlines()[1:]:
            ident, task, status, outcome, evidence, _ = line.split('\t')
            if outcome == 'unknown':
                continue
            replacement = line.replace(f'inconsistent\t{evidence}', 'unknown\tno proof')
            with self.subTest(ident=ident):
                for group, result in self.replay(table=self.table.replace(line, replacement)).items():
                    previous = baseline[group]
                    if group == 'approved' and status != 'Approved':
                        self.assertEqual(result, previous)
                        continue
                    self.assertEqual(result['proved'], previous['proved'] - 1)
                    self.assertEqual(result['unknown'], previous['unknown'] + 1)
                    self.assertEqual(result['covered'], previous['covered'] - (task == 'InconsistencyTest'))
                    self.assertEqual(result['disagreements'], previous['disagreements'] - (task == 'ConsistencyTest'))
                    self.assertEqual(result['total'], result['covered'] + result['unknown'] + result['disagreements'])

    def test_require_normative_functional_documents_without_imports(self):
        census, imports = self.source['census'], self.source['imports']
        iri, = {k[0] for k, u in self.rows.items() if u['id'] == 'functionality-clash'}
        for change in [dict(normativeSyntax=[]), dict(normativeSyntax=['FUNCTIONAL', 'RDFXML']),
                       dict(fsHeaders=[]), dict(fsHeaders=['invalid'])]:
            cases = census['cases'] | {iri: census['cases'][iri] | change}
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.replay(census=dict(census, cases=cases))
        with self.assertRaisesRegex(ValueError, 'import'):
            self.replay(imports=imports | {iri})

    def test_count_strict_prefixes_only_on_proved_rows(self):
        census = self.source['census']
        # Simulate strict headers on a match, a disagreement and an unknown.
        strict = ('Inconsistent Byte Filler', 'Consistent-dateTime', 'consistent-integer-filler')
        cases = {iri: dict(c, fsHeaders=['strict']) if c['id'] in strict else c
                 for iri, c in census['cases'].items()}
        for omit in (False, True):
            report = self.replay(census=dict(census, cases=cases), prefix_mode='strict', omit_forward_facets=omit)
            for result in report.values():
                self.assertEqual(result['counted'], 1 if omit else 2)
                self.assertEqual(result['facetCounted'], 0 if omit else 1)
                self.assertEqual(result['forwardDisagreements'], 0 if omit else 1)
                self.assertEqual(result['covered'], result['withSelected'] + 1)
                self.assertEqual(result['strictPrefixes'], 2)

    def test_validate_other_reviews_before_counting(self):
        for name in ('joint', 'rules'):
            changed = self.source[name].replace('no normative RDF/XML', 'no evidence', 1)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'availability'):
                self.replay(**{name: changed})
        with self.assertRaisesRegex(ValueError, 'consistency witness'):
            self.replay(chains=self.source['chains'].replace('\tconsistent', '\tunknown', 3))
        with self.assertRaisesRegex(ValueError, 'header'):
            self.replay(plain='')


if __name__ == '__main__':
    unittest.main()
