#!/usr/bin/env python3
"""Inventory, polarity and non-overlap checks for the Functional Syntax replay."""
import runpy
import unittest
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
        for group in report.values():
            self.assertEqual(group['prefixMode'], 'strict')
            self.assertEqual(group['counted'], 0)
            self.assertEqual(group['covered'], group['withSelected'])
            self.assertEqual(group['proved'], 9)
        with self.assertRaisesRegex(ValueError, 'Unknown prefix'):
            self.replay(prefix_mode='unrestricted')

    def test_evidence(self):
        found = {u['id']: u['evidence'] for u in self.rows.values() if u['outcome'] != 'unknown'}
        self.assertEqual(found, {
            'Different types in Datatype Restrictions and Complement': 'excluded intersection',
            'functionality-clash': 'functional values',
            'Inconsistent Byte Filler': 'enumeration outside range',
            'Inconsistent Data Complement with the Restrictions': 'excluded intersection',
            'inconsistent_datatypes': 'incompatible fillers',
            'inconsistent-integer-filler': 'excluded class',
            'Minus Infinity is not in owl:real': 'enumeration with negative assertion',
            'Plus and Minus Zero are Distinct': 'functional values',
            'string-integer-clash': 'range conflict'})
        self.assertEqual(len({iri for iri, _ in self.rows}), 23)
        report = self.replay()
        self.assertEqual(report['all'], dict(
            forwardTasks=26, proved=9, strictPrefixes=0, prefixMode='tolerant', counted=9,
            total=699, projected=509,
            withExact=513, withSelected=521, covered=530, disagreements=34, unpaired=0, unknown=135))
        self.assertEqual(report['approved'], dict(
            forwardTasks=21, proved=9, strictPrefixes=0, prefixMode='tolerant', counted=9,
            total=500, projected=383,
            withExact=384, withSelected=386, covered=395, disagreements=23, unpaired=0, unknown=82))
        header, *rows = self.table.splitlines()
        self.assertEqual(self.replay(table='\n'.join([header, *reversed(rows)])), report)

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
            for task in ('ConsistencyTest', 'PositiveEntailmentTest'):
                bad = '\n'.join(line.replace('unknown\tno proof', f'inconsistent\t{evidence}')
                                if f'\t{task}\t' in line else line for line in self.table.splitlines())
                with self.subTest(task=task, evidence=evidence), self.assertRaisesRegex(ValueError, 'outcome or evidence'):
                    audit['validated_rows'](self.source['census'], self.source['imports'], bad)
            bad = self.table.replace(f'inconsistent\t{evidence}\t', f'unknown\t{evidence}\t', 1)
            with self.subTest(evidence=evidence), self.assertRaisesRegex(ValueError, 'outcome or evidence'):
                audit['validated_rows'](self.source['census'], self.source['imports'], bad)

    def test_unknown_costs_one_match(self):
        # Removing one witness must not remove a second task with the same proof method.
        for line in self.table.splitlines()[1:]:
            ident, _, _, outcome, evidence, _ = line.split('\t')
            if outcome == 'unknown':
                continue
            replacement = line.replace(f'inconsistent\t{evidence}', 'unknown\tno proof')
            with self.subTest(ident=ident):
                for result in self.replay(table=self.table.replace(line, replacement)).values():
                    self.assertEqual(result['proved'], 8)
                    self.assertEqual(result['covered'], result['withSelected'] + 8)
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
        # Simulate a strict header on one resolved and one unknown premise.
        cases = {iri: dict(c, fsHeaders=['strict'])
                 if c['id'] in ('Inconsistent Byte Filler', 'Contradicting datatype Restrictions') else c
                 for iri, c in census['cases'].items()}
        for result in self.replay(census=dict(census, cases=cases), prefix_mode='strict').values():
            self.assertEqual(result['counted'], 1)
            self.assertEqual(result['covered'], result['withSelected'] + 1)
            self.assertEqual(result['strictPrefixes'], 1)
            self.assertEqual(result['proved'], 9)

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
