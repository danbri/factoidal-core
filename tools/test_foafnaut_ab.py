#!/usr/bin/env python3
"""A/B evidence-validation regressions. Standard library only; no engine or WPT run.

    python3 tools/test_foafnaut_ab.py

Uses small manifest/results fixtures and inert bytes in a temporary cache. Every
subprocess is blocked or explicitly simulated. No native library is loaded.
"""
import argparse
import contextlib
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
import types
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


ab = load('foafnaut_ab', HERE / 'foafnaut-ab.py')
frame = load('ab_frame_budget', HERE / 'frame-budget.py')
BASE, BRANCH = 'a' * 40, 'b' * 40
RUNNERS = ('tools/foafnaut-ab.py', 'tests/browser-wpt/wpt-reftests.py',
           'tests/browser-wpt/reftest-render.ts')
RESULTS = []


def case(name):
    def decorate(fn):
        try:
            fn()
        except Exception as error:
            RESULTS.append((False, name, '%s: %s' % (type(error).__name__, error)))
        else:
            RESULTS.append((True, name, ''))
        return fn
    return decorate


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def blocked(*args, **kwargs):
    raise AssertionError('test attempted an unapproved subprocess, build, download or engine load')


def invoke(fn):
    output = io.StringIO()
    with contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
        try:
            value = fn()
            code = 0 if value is None else value
        except SystemExit as error:
            code = error.code if isinstance(error.code, int) else 1
            print(error.code)
        except (ValueError, OSError) as error:
            code = 1
            print(error)
    return code, output.getvalue()


class Fixture:
    def __init__(self, directory):
        self.cache = Path(directory)
        tree = {}
        for prefix in ab.SUITES:
            parts = (prefix + 'one.html').strip('/').split('/')
            node = tree
            for part in parts[:-1]:
                node = node.setdefault(part, {})
            node[parts[-1]] = ['fixture-hash', [None, [['reference.html', '==']], {}]]
        self.manifest = self.cache / 'MANIFEST.json'
        self.manifest.write_text(json.dumps({'version': 9, 'items': {'reftest': tree}}))
        for commit in (BASE, BRANCH):
            lib = ab.lib_path(self.cache, commit)
            lib.parent.mkdir(parents=True, exist_ok=True)
            lib.write_bytes(('inert test bytes ' + commit).encode())
        self.seed()

    def result(self, commit, prefix):
        return {'format': 'factoidal-wpt-reftests-v1', 'prefix': prefix,
                'valid': True, 'invalidReason': None, 'shard': [0, 1],
                'engine': {'path': str(ab.lib_path(self.cache, commit)),
                           'sha256': digest(ab.lib_path(self.cache, commit))},
                'manifest': str(self.manifest), 'manifestSha256': digest(self.manifest),
                'totals': {'tests': 1, 'passed': 1, 'excluded': 0, 'harnessErrors': 0,
                           'statuses': {'PASS': 1}},
                'tests': [{'test': prefix + 'one.html', 'status': 'PASS'}]}

    def save(self, commit, prefix, result, completion=True):
        directory = ab.suite_dir(self.cache, commit, prefix)
        directory.mkdir(parents=True, exist_ok=True)
        path = directory / 'results.json'
        path.write_text(json.dumps(result))
        if completion:
            # Construct the public receipt independently of the writer under test.
            receipt = {'format': 'foafnaut-ab-suite-run-v1', 'commit': commit,
                       'prefix': prefix, 'engineSha256': digest(ab.lib_path(self.cache, commit)),
                       'manifestSha256': digest(self.manifest),
                       'runnerSha256': {name: digest(ROOT / name) for name in RUNNERS},
                       'status': 'completed', 'returncode': 0, 'resultsSha256': digest(path)}
            (directory / 'run.json').write_text(json.dumps(receipt))

    def seed(self):
        for commit in (BASE, BRANCH):
            for prefix in ab.SUITES:
                self.save(commit, prefix, self.result(commit, prefix))

    def mutate(self, change, commits=(BRANCH,)):
        for commit in commits:
            for prefix in ab.SUITES:
                path = ab.suite_dir(self.cache, commit, prefix) / 'results.json'
                result = json.loads(path.read_text())
                change(result)
                self.save(commit, prefix, result)

    def compare(self, accepted=None):
        return ab.compare(self.cache, BASE, BRANCH, accepted or {}, self.manifest)

    def suites(self, commit=BASE):
        return ab.suites(self.cache, commit, self.manifest, self.cache)


@contextlib.contextmanager
def fixture():
    with tempfile.TemporaryDirectory(prefix='foafnaut-ab-test-') as directory:
        with patch.object(ab, 'sha', lambda ref: ref), patch.object(ab, 'ensure_runtime', lambda: None), \
                patch.object(ab, 'subprocess', types.SimpleNamespace(run=blocked, STDOUT=-2)), \
                patch.object(ab, 'fetch_release', blocked), patch.object(ab, 'build', blocked), \
                patch.object(frame.fb, 'replay_module', blocked):
            yield Fixture(directory)


def set_status(result, status):
    result['tests'][0]['status'] = status
    result['totals'].update(passed=int(status == 'PASS'), statuses={status: 1}, harnessErrors=int(status == 'ERROR'))


@case('valid suites, gains, losses and explicit owner acceptance keep their meanings')
def _():
    with fixture() as f:
        assert invoke(f.compare)[0] == 0
        assert invoke(lambda: ab.compare(f.cache, BASE, BRANCH, {}))[0] == 0
        f.mutate(lambda r: set_status(r, 'FAIL'), (BASE,))
        assert invoke(f.compare)[0] == 0  # gain
        f.seed(); f.mutate(lambda r: set_status(r, 'FAIL'))
        assert invoke(f.compare)[0] == 1
        accepted = {prefix + 'one.html': 'test-only-owner-receipt' for prefix in ab.SUITES}
        assert invoke(lambda: f.compare(accepted))[0] == 0
        f.mutate(lambda r: r.update(valid=False, invalidReason='infrastructure fault'))
        assert invoke(lambda: f.compare(accepted))[0] == 1


INVALID_SUITES = {
    'invalid validity flag': lambda r: r.update(valid=False, invalidReason='harness unavailable'),
    'wrong engine hash': lambda r: r['engine'].update(sha256='f' * 64),
    'wrong manifest hash': lambda r: r.update(manifestSha256='2' * 64),
    'partial shard': lambda r: r.update(shard=[0, 2]),
    'wrong prefix': lambda r: r.update(prefix='/wrong/'),
    'duplicate test': lambda r: r['tests'].append(copy.deepcopy(r['tests'][0])),
    'inconsistent counts': lambda r: r['totals'].update(tests=2),
    'unknown status': lambda r: set_status(r, 'UNKNOWN'),
    'all CRASH': lambda r: set_status(r, 'CRASH'),
    'harness errors despite valid flag': lambda r: set_status(r, 'ERROR'),
}
for label, change in INVALID_SUITES.items():
    @case('invalid suite rejected: ' + label)
    def _(change=change):
        with fixture() as f:
            f.mutate(change)
            assert invoke(f.compare)[0] == 1


@case('matching empty or wrong populations cannot pass against the manifest')
def _():
    with fixture() as f:
        f.mutate(lambda r: r.update(tests=[], totals={'tests': 0, 'passed': 0, 'excluded': 0,
                                                     'statuses': {}, 'harnessErrors': 0}), (BASE, BRANCH))
        assert invoke(f.compare)[0] == 1
        f.seed(); f.mutate(lambda r: r['tests'][0].update(test=r['prefix'] + 'other.html'), (BASE, BRANCH))
        assert invoke(f.compare)[0] == 1


@case('valid suite cache launches no subprocess; missing/mismatched completion is refused')
def _():
    with fixture() as f:
        assert invoke(f.suites)[0] == 0
        path = ab.suite_dir(f.cache, BASE, ab.SUITES[0]) / 'run.json'
        good = json.loads(path.read_text())
        path.unlink()
        assert invoke(f.suites)[0] == 1
        for change in [lambda r: r.update(status='running'), lambda r: r.update(status='failed', returncode=1),
                       lambda r: r.update(resultsSha256='f' * 64), lambda r: r.update(engineSha256='f' * 64),
                       lambda r: r.update(manifestSha256='f' * 64),
                       lambda r: r['runnerSha256'].update({'tests/browser-wpt/reftest-render.ts': 'f' * 64})]:
            receipt = copy.deepcopy(good); change(receipt); path.write_text(json.dumps(receipt))
            assert invoke(f.suites)[0] == 1
            assert invoke(f.compare)[0] == 1


@case('editing otherwise-valid results after completion invalidates the cache')
def _():
    with fixture() as f:
        path = ab.suite_dir(f.cache, BASE, ab.SUITES[0]) / 'results.json'
        path.write_text(path.read_text() + ' ')
        assert invoke(f.suites)[0] == 1
        assert invoke(f.compare)[0] == 1


@case('successful simulated producer writes complete receipts and can be reused')
def _():
    with fixture() as f:
        shutil.rmtree(f.cache / 'suites')
        calls = []
        def producer(argv, **kwargs):
            calls.append(argv)
            prefix = argv[argv.index('--prefix') + 1]
            f.save(BASE, prefix, f.result(BASE, prefix), completion=False)
            return types.SimpleNamespace(returncode=0)
        with patch.object(ab.subprocess, 'run', producer):
            assert invoke(f.suites)[0] == 0
        assert len(calls) == len(ab.SUITES)
        for prefix in ab.SUITES:
            directory = ab.suite_dir(f.cache, BASE, prefix)
            run = json.loads((directory / 'run.json').read_text())
            assert run['status'] == 'completed' and run['returncode'] == 0
            assert run['resultsSha256'] == digest(directory / 'results.json')
        assert invoke(f.suites)[0] == 0  # subprocess is blocked again


for mode in ('nonzero', 'invalid-output', 'interrupted'):
    @case('failed output never becomes a subsequent cache hit: ' + mode)
    def _(mode=mode):
        with fixture() as f:
            first = ab.suite_dir(f.cache, BASE, ab.SUITES[0])
            shutil.rmtree(first)
            def producer(argv, **kwargs):
                result = f.result(BASE, ab.SUITES[0])
                if mode == 'invalid-output':
                    result['valid'] = False
                f.save(BASE, ab.SUITES[0], result, completion=False)
                if mode == 'interrupted':
                    raise KeyboardInterrupt('simulated interruption, no process started')
                return types.SimpleNamespace(returncode=7 if mode == 'nonzero' else 0)
            with patch.object(ab.subprocess, 'run', producer):
                if mode == 'interrupted':
                    try:
                        invoke(f.suites)
                        assert False, 'interruption was swallowed'
                    except KeyboardInterrupt:
                        pass
                else:
                    assert invoke(f.suites)[0] == 1
            assert (first / 'results.json').exists()  # failed evidence preserved
            run = json.loads((first / 'run.json').read_text())
            assert run['status'] == ('running' if mode == 'interrupted' else 'failed')
            assert invoke(f.suites)[0] == 1  # no retry; subprocess is blocked
            assert invoke(f.compare)[0] == 1


@case('EXCLUDED rows cannot hide an all-CRASH non-excluded population')
def _():
    with fixture() as f:
        prefix = ab.SUITES[0]
        result = f.result(BASE, prefix)
        set_status(result, 'CRASH')
        result['tests'].append({'test': prefix + 'excluded.html', 'status': 'EXCLUDED'})
        result['totals']['excluded'] = 1
        f.save(BASE, prefix, result)
        names = {t['test'] for t in result['tests']}
        code, text = invoke(lambda: ab.checked_suite(f.cache, BASE, prefix, digest(ab.lib_path(f.cache, BASE)),
                                                     digest(f.manifest), names))
        assert code == 1 and 'non-excluded tests CRASH' in text, text


PRIMARY = {'dataBytesMax': 1000, 'tileBytesMax': 0, 'packetBytesMax': 1000,
           'rowsMax': 62, 'presentationTurns': 1, 'turnsPerFrame': 1.0}


@contextlib.contextmanager
def frames(definition=None, metrics=None, instructions=False):
    with tempfile.TemporaryDirectory(prefix='foafnaut-frame-test-') as directory:
        directory = Path(directory)
        pages = directory / 'pages.json'
        pages.write_text(json.dumps([definition or {'name': 'p', 'frames': 5, 'step': 17}]))
        result = {'schema': 1, 'instructions': instructions, 'pagesSha256': digest(pages),
                  'pages': {'p': {'metrics': dict(PRIMARY if metrics is None else metrics),
                                  'reported': {}, 'notRun': {}}},
                  'engine': {'metrics': {}, 'notRun': {'literalParseSites': 'run with --ir'}}}
        def compare(a, b, required=True):
            pa, pb = directory / 'a.json', directory / 'b.json'
            pa.write_text(json.dumps(a)); pb.write_text(json.dumps(b))
            return invoke(lambda: frame.compare(argparse.Namespace(a=str(pa), b=str(pb),
                                                                   pages=str(pages) if required else None)))
        yield result, compare


@case('frame coverage refuses explicit notRun, missing pages, hashes and required values')
def _():
    with frames() as (good, compare):
        assert compare(good, good)[0] == 0
        for change in [lambda r: r['pages']['p'].update(notRunReason='no ScrollPlan.olean'),
                       lambda r: r.update(pages={}), lambda r: r.update(pagesSha256='f' * 64),
                       lambda r: r['pages']['p']['metrics'].pop('dataBytesMax'),
                       lambda r: r['pages']['p']['metrics'].update(dataBytesMax=float('nan'))]:
            bad = copy.deepcopy(good); change(bad)
            assert compare(good, bad)[0] == 1
            assert compare(bad, bad)[0] == 1


CONDITIONAL = [
    ({'quietFrom': 0}, ['quietPresentationLayouts', 'quietPresentationTurns']),
    ({'layoutWindows': {'windowLayouts': [0, 60]}}, ['windowLayouts']),
    ({'scroll': {'keep': {'bandFrames': 2}}},
     ['keptEngineCalls', 'keptWaitFrames', 'keptRenderFrames', 'keptBandBytesMax']),
    ({'actions': [{'atMs': 0, 'actions': []}]},
     ['layoutsPerInputMax', 'layoutsPerInputFrameMax', 'inputInstructionsMax']),
]
for fields, names in CONDITIONAL:
    @case('conditional frame coverage: ' + ', '.join(names))
    def _(fields=fields, names=names):
        definition = dict({'name': 'p', 'frames': 5, 'step': 17}, **fields)
        with frames(definition, dict(PRIMARY, **{name: 0 for name in names})) as (good, compare):
            assert compare(good, good)[0] == 0
            for name in names:
                bad = copy.deepcopy(good); bad['pages']['p']['metrics'].pop(name)
                assert compare(good, bad)[0] == 1, name


@case('reportOnly action count is required in reported data but never numerically gated')
def _():
    definition = {'name': 'p', 'frames': 5, 'step': 17, 'actions': [{'atMs': 0, 'actions': []}],
                  'reportOnly': ['inputInstructionsMax']}
    with frames(definition, dict(PRIMARY, layoutsPerInputMax=1, layoutsPerInputFrameMax=1)) as (a, compare):
        a['pages']['p']['reported'] = {'notGated': {'inputInstructionsMax': 1000}}
        b = copy.deepcopy(a); b['pages']['p']['reported']['notGated']['inputInstructionsMax'] = 9000
        assert compare(a, b)[0] == 0
        b['pages']['p']['reported']['notGated'].clear()
        assert compare(a, b)[0] == 1


@case('actions after the measured window retain their legitimate NOT RUN state')
def _():
    with frames({'name': 'p', 'frames': 5, 'step': 17, 'actions': [{'atMs': 1000, 'actions': []}]}) as (a, compare):
        a['pages']['p']['notRun']['layoutsPerInputMax'] = 'no input was due within the frames'
        assert compare(a, a)[0] == 0


@case('optional callgrind/sample/IR and legacy sound fields retain their contract')
def _():
    for instructions in (False, True):
        with frames({'name': 'p', 'compositeHost': 'layers'}, {}, instructions) as (a, compare):
            a['pages']['p']['notRun'] = {name: 'valgrind (callgrind) is not installed'
                                       for name in ['instructionsPerCanvasFrame', 'canvasAnswerBytesMax']}
            assert compare(a, a)[0] == 0
    with frames({'name': 'p', 'sound': True}, {'audioAnonMb': 1.0}) as (a, compare):
        a['pages']['p']['notRun']['audioSampleBytesSent'] = 'the engine has no sampleBytes field'
        assert compare(a, a)[0] == 0
    with frames() as (a, compare):
        a['pages']['p']['notRun']['invisibleRowsMax'] = 'no sample frame has a scene'
        b = copy.deepcopy(a); a['pages']['p']['metrics']['instructionsPerRenderCall'] = 1000
        b['pages']['p']['notRun']['instructionsPerRenderCall'] = 'run with --instructions'
        assert compare(a, b)[0] == 0
        a['pages']['p']['metrics']['dataBytesMax'] = None
        b['pages']['p']['metrics']['dataBytesMax'] = None
        assert compare(a, b, False)[0] == 0  # generic, non-A/B comparison contract


@case('5% and 3% boundaries, zero baseline, hot shares and valid output are unchanged')
def _():
    with frames() as (a, compare):
        code, output = compare(a, a)
        assert code == 0 and output.endswith('regressions: 0\n'), output
        for name, start, value, expected in [('dataBytesMax', 1000, 1050, 0), ('dataBytesMax', 1000, 1051, 1),
                                             ('instructionsPerRenderCall', 1000, 1030, 0),
                                             ('instructionsPerRenderCall', 1000, 1031, 1),
                                             ('dataBytesMax', 0, 1, 1), ('hotShare.x', 10, 30, 0)]:
            left, right = copy.deepcopy(a), copy.deepcopy(a)
            left['pages']['p']['metrics'][name] = start
            right['pages']['p']['metrics'][name] = value
            assert compare(left, right)[0] == expected, (name, start, value)


@case('frame cache requires native/page hashes and instruction mode without starting a process')
def _():
    with fixture() as f:
        root = f.cache / 'frame-root'
        pages = root / 'tools/frame-budget/pages.json'
        pages.parent.mkdir(parents=True); pages.write_text('[{"name":"p"}]')
        out = f.cache / 'frames' / (BASE + '.json')
        out.parent.mkdir()
        good = {'libSha256': digest(ab.lib_path(f.cache, BASE)), 'pagesSha256': digest(pages), 'instructions': False}
        with patch.object(ab, 'REPO', root):
            out.write_text(json.dumps(good))
            code, _ = invoke(lambda: 0 if ab.frame_measure(f.cache, BASE, ab.lib_path(f.cache, BASE), False) == out else 1)
            assert code == 0
            for name in good:
                bad = dict(good); bad.pop(name); out.write_text(json.dumps(bad))
                assert invoke(lambda: ab.frame_measure(f.cache, BASE, ab.lib_path(f.cache, BASE), False))[0] == 1


@case('A/B frames forwards required page inputs and propagates the comparator failure')
def _():
    with fixture() as f:
        order, commands = [], []
        def measured(cache, key, lib, instructions, ir=None):
            order.append(key)
            return cache / (key + '.json')
        def compare_command(argv, **kwargs):
            commands.append(argv)
            return types.SimpleNamespace(returncode=1)
        with patch.object(ab, 'build', lambda cache, ref, *args: ab.lib_path(cache, ref)), \
                patch.object(ab, 'frame_measure', measured), patch.object(ab.subprocess, 'run', compare_command):
            assert ab.frames(f.cache, BASE, BRANCH) == 1
        assert order == [BASE, BRANCH]
        assert commands[0][-2:] == ['--pages', str(ROOT / 'tools/frame-budget/pages.json')]


if __name__ == '__main__':
    failed = [r for r in RESULTS if not r[0]]
    for ok, name, detail in RESULTS:
        print('%s  %s%s' % ('pass' if ok else 'FAIL', name, '' if ok else '\n      ' + detail))
    print('%d pass, %d fail (out of %d)' % (len(RESULTS) - len(failed), len(failed), len(RESULTS)))
    sys.exit(1 if failed else 0)
