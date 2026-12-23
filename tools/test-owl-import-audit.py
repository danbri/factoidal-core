#!/usr/bin/env python3
import runpy
import unittest
from pathlib import Path

AUDIT = runpy.run_path(str(Path(__file__).with_name('owl-import-audit.py')))


class ImportComparison(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base = AUDIT['inventory']()
        cls.first = (AUDIT['RESULTS'] / 'owl-rdf-imports.tsv').read_text(encoding='utf-8')
        cls.chains = (AUDIT['RESULTS'] / 'owl-rdf-import-chains.tsv').read_text(encoding='utf-8')

    def audit(self, **changes):
        return AUDIT['reconcile'](*self.base, changes.get('first', self.first),
                                  changes.get('chains', self.chains))

    def test_three_selections(self):
        counts = self.audit()
        for mode, matches, conflicts in [('rootOnly', 504, 33), ('withSupport', 506, 31), ('selected', 507, 30)]:
            self.assertEqual(counts[mode]['all'], dict(covered=matches, disagreements=conflicts, unknown=162))
        self.assertEqual(counts['selected']['approved'], dict(covered=374, disagreements=19, unknown=107))
        for key in ('first', 'chains'):
            header, *rows = getattr(self, key).splitlines()
            self.assertEqual(self.audit(**{key: '\n'.join([header, *reversed(rows)])}), counts)

    def test_identity_and_format(self):
        for key in ('first', 'chains'):
            header, row, *rows = getattr(self, key).splitlines()
            for bad in ('', header + '\n' + '\n'.join(rows), getattr(self, key) + row,
                        getattr(self, key).replace('Proposed', 'Approved', 1),
                        getattr(self, key).replace('rootOnly', 'selected')):
                with self.subTest(key=key, row=bad[:32]), self.assertRaises(ValueError):
                    self.audit(**{key: bad})

    def test_no_double_count_or_new_selection(self):
        for ident in ('WebOnt-imports-001', 'WebOnt-miscellaneous-001'):
            bad = '\n'.join(line.replace('\tunknown', '\tconsistent') if line.startswith(ident)
                            else line for line in self.first.splitlines())
            with self.assertRaises(ValueError):
                self.audit(first=bad)

    def test_no_entailment_credit_without_model(self):
        bad = self.chains.replace('\tconsistent', '\tunknown', 3)
        with self.assertRaisesRegex(ValueError, 'consistency witness'):
            self.audit(chains=bad)

    def test_wrong_selection_only_changes_its_own_score(self):
        bad = self.chains.replace('\tentailment\tnon-entailment\thttp', '\tentailment\tentailment\thttp')
        before = self.audit()
        after = self.audit(chains=bad)
        self.assertEqual(after['selected']['all'], before['withSupport']['all'])
        for mode in ('rootOnly', 'withSupport'):
            self.assertEqual(before[mode], after[mode])


if __name__ == '__main__':
    unittest.main()
