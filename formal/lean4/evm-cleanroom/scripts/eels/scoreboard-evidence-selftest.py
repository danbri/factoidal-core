#!/usr/bin/env python3
"""Host evidence controls; the fake runner is not an Ethereum oracle."""
import base64
import hashlib
import json
import os
import zlib
from pathlib import Path
import subprocess
import sys
import tempfile

SCOREBOARD = Path(__file__).with_name('scoreboard.py')
if len(sys.argv) == 2:
    SCOREBOARD = Path(sys.argv[1]).resolve()

FAKE = '''#!/usr/bin/env python3
import json, os, sys, time
path = sys.argv[-1]
fork = sys.argv[-2]
mode = os.environ['SCOREBOARD_TEST_MODE']
row = dict(file=path, id='test', fork=fork, index=0, verdict='pass', nanos=1)
def emit(x):
    print(json.dumps(x), flush=True)
if mode == 'timeout':
    time.sleep(10)
elif mode == 'timeout-after-pass':
    emit(row); time.sleep(10)
elif mode == 'cross-fork':
    other = 'Prague' if fork == 'Cancun' else 'Cancun'
    other_path = os.path.join(os.path.dirname(os.path.dirname(path)), 'for_' + other.lower(), os.path.basename(path))
    emit(dict(row, file=other_path, fork=other))
elif mode == 'cross-file':
    other_name = 'other.json' if os.path.basename(path) == 'case.json' else 'case.json'
    emit(dict(row, file=os.path.join(os.path.dirname(path), other_name)))
elif mode == 'bad-utf8':
    sys.stdout.buffer.write(b'\\xff\\n')
elif mode == 'missing':
    pass
elif mode == 'duplicate-conflict':
    emit(dict(row, verdict='fail', reason='wrong root'))
    emit(row)
elif mode == 'duplicate-identical':
    emit(row); emit(row)
elif mode == 'unexpected':
    emit(row); emit(dict(row, index=1))
elif mode == 'malformed':
    emit(row); print('bad json')
elif mode == 'nonobject':
    emit(row); emit([])
elif mode == 'bad-index':
    emit(row); emit(dict(row, index=False))
elif mode == 'unknown-verdict':
    emit(dict(row, verdict='maybe'))
elif mode == 'bad-nanos':
    emit(dict(row, nanos=-1))
elif mode == 'file-error':
    emit(dict(row, id='*', fork='*', verdict='not-executed', reason='fixture-io'))
elif mode == 'nonzero':
    emit(row); sys.exit(1)
elif mode in ('baseline-pass', 'swap-pass'):
    passing = (os.path.basename(path) == 'case.json') == (mode == 'baseline-pass')
    emit(row if passing else dict(row, verdict='unsupported', reason='not implemented'))
elif mode == 'unsupported':
    emit(dict(row, verdict='unsupported', reason='not implemented'))
elif mode == 'fail':
    emit(dict(row, verdict='fail', reason='wrong root'))
else:
    emit(row)
'''

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    fixtures = root / 'fixtures'
    for fork in ('Cancun', 'Prague'):
        d = fixtures / ('for_' + fork.lower())
        d.mkdir(parents=True)
        (d / 'case.json').write_text(json.dumps({'test': {'post': {fork: [{}]}}}))
    fake = root / 'fake-runner'
    fake.write_text(FAKE)
    fake.chmod(0o755)
    baseline = root / 'baseline.json'
    count = dict(pass_=1, fail=0, unsupported=0, **{'not-executed': 0})
    count['pass'] = count.pop('pass_')
    base = {'fixtures': 'pinned fixture', 'counts': {'Cancun': count, 'Prague': count}, 'fails': {}}
    base['inventoryDigestV1'] = '9e2251056f39a9d7683c76a59e3a21e11f58680b86e0cbc69c2eb9c756116ff6'
    def bitmap_pin(raw, digest):
        return {'encoding': 'zlib-base64-lsb0',
                'data': base64.b64encode(zlib.compress(raw)).decode('ascii'),
                'sha256': hashlib.sha256(raw).hexdigest(), 'passingDigestV2': digest}

    def key_digest(keys):
        return hashlib.sha256('\n'.join(json.dumps(k, ensure_ascii=True, separators=(',', ':'))
                                        for k in sorted(keys)).encode('ascii')).hexdigest()

    base['passingBitmapV1'] = bitmap_pin(bytes([3]), base['inventoryDigestV1'])
    baseline.write_text(json.dumps(base))
    total = 0

    def check(mode, expected_exit, *, ratchet=False, forks='Cancun,Prague', source='pinned fixture', extra=(), reason=None, verdict=None):
        global total
        out = root / ('out-' + str(total))
        env = dict(os.environ, SCOREBOARD_TEST_MODE=mode)
        cmd = [sys.executable, '-I', str(SCOREBOARD), '--fixtures', str(fixtures), '--bin', str(fake),
               '--forks', forks, '--out', str(out), '--source', source, '--jobs', '2', '--timeout', '1']
        if ratchet:
            cmd += ['--ratchet', str(baseline)]
        proc = subprocess.run(cmd + list(extra), env=env, text=True, capture_output=True, timeout=20)
        assert proc.returncode == expected_exit, (mode, proc.returncode, proc.stdout, proc.stderr)
        if expected_exit != 2:
            report = json.loads((out / 'scoreboard.json').read_text())
            if reason:
                problems = report.get('ratchet', {}).get('problems', report['evidenceProblems'])
                assert any(reason in p for p in problems), (mode, problems)
            if verdict:
                rows = [json.loads(s) for s in (out / 'cases.jsonl').read_text().splitlines()]
                assert rows and all(r['verdict'] == verdict for r in rows), (mode, rows)
            if mode == 'unexpected':
                assert report['unexpectedLines'] == 2
            if mode.startswith('duplicate'):
                assert report['duplicateLines'] == 2
                assert all(c['pass'] == 0 for c in report['counts'].values())
        total += 1

    check('valid', 0, ratchet=True, verdict='pass')
    initial = json.loads((root / 'out-0' / 'scoreboard.json').read_text())
    assert initial['passingDigestV2'] == base['inventoryDigestV1']
    original = fixtures / 'for_cancun' / 'case.json'
    renamed = original.with_name('renamed.json')
    original.rename(renamed)
    check('valid', 1, ratchet=True, reason='identity inventory digest', verdict='pass')
    changed = json.loads((root / 'out-1' / 'scoreboard.json').read_text())
    assert changed['counts'] == initial['counts']
    assert changed['passingDigestV2'] != initial['passingDigestV2']
    original = renamed.rename(original)
    saved = base.pop('inventoryDigestV1')
    baseline.write_text(json.dumps(base))
    check('valid', 1, ratchet=True, reason='identity inventory digest', verdict='pass')
    base['inventoryDigestV1'] = saved
    baseline.write_text(json.dumps(base))
    check('unsupported', 0, verdict='unsupported')
    check('timeout', 0, verdict='not-executed')
    check('timeout-after-pass', 0, ratchet=True, verdict='pass')
    check('cross-fork', 1, ratchet=True, reason='wrongInvocationLines', verdict='not-executed')
    check('bad-utf8', 1, reason='hostUnparsedLines', verdict='not-executed')
    check('duplicate-conflict', 1, ratchet=True, reason='duplicateLines', verdict='not-executed')
    check('duplicate-identical', 1, reason='duplicateLines', verdict='not-executed')
    check('unexpected', 1, ratchet=True, reason='unexpectedLines', verdict='pass')
    for mode in ('malformed', 'nonobject', 'bad-index', 'unknown-verdict', 'bad-nanos'):
        check(mode, 1, reason='hostUnparsedLines')
    check('missing', 1, reason='missing output', verdict='not-executed')
    check('file-error', 1, reason='fileProblems', verdict='not-executed')
    check('nonzero', 1, ratchet=True, reason='nonzero subprocess exit')
    check('valid', 1, ratchet=True, source='different fixture', reason='provenance')
    check('valid', 1, ratchet=True, forks='Cancun', reason='fork selection')
    check('valid', 0, forks='Cancun', verdict='pass')
    check('valid', 2, ratchet=True, extra=('--limit', '1'))
    check('valid', 2, forks='Cancun,Cancun')
    check('valid', 1, forks='Missing', reason='fileProblems')
    check('fail', 1, ratchet=True, reason='new fail', verdict='fail')
    base['counts']['Cancun'] = dict(count, unsupported=1)
    baseline.write_text(json.dumps(base))
    check('valid', 1, ratchet=True, reason='inventory differs')
    base['counts']['Cancun'] = dict(count, **{'pass': 0, 'fail': 1})
    base['counts']['Prague'] = dict(count, **{'pass': 0, 'fail': 1})
    base['fails'] = {'Cancun': [{'file': 'for_cancun/case.json', 'id': 'test', 'index': 0}]}
    baseline.write_text(json.dumps(base))
    check('fail', 1, ratchet=True, reason='new fail')
    for fork in ('Cancun', 'Prague'):
        d = fixtures / ('for_' + fork.lower())
        (d / 'other.json').write_text(json.dumps({'test': {'post': {fork: [{}]}}}))
    check('cross-file', 1, reason='wrongInvocationLines', verdict='not-executed')
    keys = [(f'for_{fork.lower()}/{name}.json', 'test', fork, 0)
            for fork in ('Cancun', 'Prague') for name in ('case', 'other')]
    base['counts'] = {fork: dict(count, unsupported=1) for fork in ('Cancun', 'Prague')}
    base['fails'] = {}
    base['inventoryDigestV1'] = key_digest(keys)
    base['passingBitmapV1'] = bitmap_pin(bytes([5]), key_digest(k for k in keys if '/case.json' in k[0]))
    baseline.write_text(json.dumps(base))
    check('baseline-pass', 0, ratchet=True)
    check('swap-pass', 1, ratchet=True, reason='baseline passing identities lost: 2')
    saved_pin = base.pop('passingBitmapV1')
    baseline.write_text(json.dumps(base))
    check('baseline-pass', 1, ratchet=True, reason='invalid baseline passing bitmap')
    base['passingBitmapV1'] = dict(saved_pin, sha256='wrong')
    baseline.write_text(json.dumps(base))
    check('baseline-pass', 1, ratchet=True, reason='invalid baseline passing bitmap')
    print(f'{total} host evidence controls passed; no protocol execution claimed')
