"""Mock-only checks of the native transport report's build-record binding."""
import contextlib
import io
import json
import pathlib
import tempfile
from unittest.mock import patch

import native_transport_subset as suite


def main():
    if not __debug__:
        raise SystemExit('assertions required')
    fixtures = suite.cases()
    outcomes = []
    for mode in ('stable', 'other-pin', 'selected-pin', 'duplicate', 'truncate', 'delete', 'binary'):
        with tempfile.TemporaryDirectory() as folder:
            binary = pathlib.Path(folder) / 'raw'
            record = pathlib.Path(folder) / 'SHA256SUMS'
            binary.write_bytes(b'mock binary')
            pin = suite.sha_file(binary)
            selected = f'{pin}  {binary}\n'.encode()
            other = f'{"1" * 64}  other\n'.encode()
            initial = selected + other
            record.write_bytes(initial)
            calls = []

            def run_mock(b, p, args, path, data, expected_rc, timeout):
                c = fixtures[len(calls)]
                assert (b, p, args, data, expected_rc, timeout) == (binary, pin, c['args'], c['input'], c['rc'], 180)
                assert path.read_bytes() == data
                calls.append(c['name'])
                if len(calls) == 14:
                    if mode == 'other-pin':
                        record.write_bytes(selected + other.replace(b'1', b'2', 64))
                    elif mode == 'selected-pin':
                        record.write_bytes(selected.replace(pin.encode(), b'0' * 64) + other)
                    elif mode == 'duplicate':
                        record.write_bytes(initial + selected)
                    elif mode == 'truncate':
                        record.write_bytes(b'')
                    elif mode == 'delete':
                        record.unlink()
                    elif mode == 'binary':
                        binary.write_bytes(b'changed')
                return expected_rc, suite.wire(c['expected'])

            output = io.StringIO()
            with patch.object(suite, 'run_pinned', run_mock), patch.object(suite.sys, 'argv', ['suite', str(binary), str(record)]), contextlib.redirect_stdout(output):
                try:
                    suite.main()
                except (ValueError, FileNotFoundError) as exc:
                    assert mode != 'stable', str(exc)
                    expected = 'binary changed after suite' if mode == 'binary' else 'build record changed after suite'
                    if mode == 'delete':
                        assert isinstance(exc, FileNotFoundError), str(exc)
                    else:
                        assert str(exc) == expected, str(exc)
                    assert not output.getvalue()
                else:
                    assert mode == 'stable', f'unexpected success: {mode}'
                    report = json.loads(output.getvalue())
                    assert report['build_record_sha256'] == suite.digest(initial)
                    assert report['binary_sha256'] == pin
                    assert report['actual_native_cases'] == len(fixtures)
                    assert [r['name'] for r in report['results']] == calls
            assert calls == [c['name'] for c in fixtures]
            outcomes.append(mode)
    print(json.dumps(dict(mock_manifest_scenarios=outcomes, mock_fixture_calls=len(outcomes)*len(fixtures), actual_native_executions=0), sort_keys=True))


if __name__ == '__main__':
    main()
