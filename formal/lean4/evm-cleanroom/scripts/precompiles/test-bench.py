"""Exercise the benchmark's actual main with controlled native timing records."""
import contextlib
import importlib.util
import io
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location('bench', pathlib.Path(__file__).with_name('bench.py'))
bench = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(bench)


class TimingTransport(unittest.TestCase):
    def run_case(self, mutation):
        def fake_run(argv, **kwargs):
            cases = pathlib.Path(argv[-2]).read_text().splitlines()
            rows = []
            for case in cases:
                _, address, gas, data = case.split()
                rows.append([int(address), 0 if data == '-' else len(data) // 2,
                             int(gas), 10, 20, 30, 40])
            self.assertEqual(len(rows), 8)
            if mutation == 'empty': rows = []
            elif mutation == 'short': rows.pop()
            elif mutation == 'extra': rows.append(rows[0])
            elif mutation == 'duplicate': rows[-1] = rows[0]
            elif mutation == 'reorder': rows[0], rows[1] = rows[1], rows[0]
            elif mutation == 'address': rows[0][0] += 1
            elif mutation == 'size': rows[0][1] += 1
            elif mutation == 'gas': rows[0][2] += 1
            elif mutation == 'negative': rows[0][3] = -1
            elif mutation == 'inverted': rows[0][4] = 9
            elif mutation == 'top': rows[0][6] = 29
            elif mutation == 'malformed': rows[0] = ['bad']
            out = '\n'.join(' '.join(map(str, row)) for row in rows)
            return subprocess.CompletedProcess(argv, int(mutation == 'exit'), out, 'failure')

        with tempfile.TemporaryDirectory() as cache, \
                patch.object(bench, 'SOURCES', {'files': []}), \
                patch.object(bench.subprocess, 'run', side_effect=fake_run), \
                patch.object(sys, 'argv', ['bench.py', '--binary', 'stub', '--cache', cache]), \
                contextlib.redirect_stdout(io.StringIO()) as out:
            bench.main()
            return json.loads(out.getvalue())

    def test_complete_report(self):
        report = self.run_case('valid')
        self.assertEqual([(r['address'], r['cases']) for r in report['rows']], [(2, 4), (3, 4)])

    def test_corrupt_records(self):
        for mutation in ('empty', 'short', 'extra', 'duplicate', 'reorder', 'address',
                         'size', 'gas', 'negative', 'inverted', 'top', 'malformed', 'exit'):
            with self.subTest(mutation=mutation):
                with self.assertRaises((ValueError, SystemExit)):
                    self.run_case(mutation)


if __name__ == '__main__':
    unittest.main()
