#!/usr/bin/env python3
"""Measure the vendored OWL 2 cases against the native Lean probe.

Run lake build l4owl-probe from formal/lean4 first. Strict fixture coverage
is the default. --regression only tests the reviewed baseline. Neither
mode certifies an implementation against all W3C requirements.
"""
import argparse
import json
import re
import runpy
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / 'formal/lean4'
PROBE = LEAN / '.lake/build/bin/l4owl-probe'
INVENTORY = runpy.run_path(str(HERE / 'owl-catalogue-audit.py'))
JOBS = {
    'dl': ['--dl', '--refute-ms', '3000', 'all.rdf'],
    'rdf': ['--rdf-based', '--refute-ms', '3000', 'all.rdf'],
    'capabilities': ['--capabilities'],
    'checked': ['--checked-direct', 'all.rdf'],
    'profiles': ['--profile-id', 'all.rdf'],
    'species': ['--species', 'all.rdf'],
    'closure': ['profile-EL.rdf', 'profile-QL.rdf', 'profile-RL.rdf'],
    'functional': ['--fs-input', 'all.rdf'],
    'rl-all': ['all.rdf'],
    'maxqc': ['--case', 'rdfbased-sem-restrict-maxqcr-inst-obj-one', 'all.rdf'],
    'maxqc-diff': ['--srl-diff', '--case', 'rdfbased-sem-restrict-maxqcr-inst-obj-one', 'all.rdf'],
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')


def run_job(out, name):
    with (out / f'{name}.log').open('w', encoding='utf-8') as log:
        r = subprocess.run([PROBE, *JOBS[name]], cwd=LEAN, stdout=log, stderr=subprocess.STDOUT)
    (out / f'{name}.exit').write_text(str(r.returncode) + '\n')


def controls():
    for args in [
        ['--owl-version', '2004'], ['--owl-version', '2009'], ['--owl-version', '2020'],
        ['--unknown'], ['--checked-direct', '--dl'], ['--checked-direct', '--checked-fuel', '-1'],
        ['--checked-direct', 'all.rdf', 'syntax-dl.rdf'], ['--refute-ms'],
        ['--checked-direct', 'RL-RDF-rules-tests.rdf'],
        ['--checked-direct', '--case', 'no-such-case', 'all.rdf'],
    ]:
        r = subprocess.run([PROBE, *args], cwd=LEAN, capture_output=True, text=True)
        require(r.returncode == 2 and r.stderr.strip(), f'Expected selection error for {args}')
    r = subprocess.run([PROBE, '--owl-version', '2012', 'profile-RL.rdf'],
                       cwd=LEAN, capture_output=True, text=True)
    require(r.returncode == 0 and 'TOTAL: 126 pass,' in r.stdout, '2012 selector failed')


def one(text, regex):
    matches = re.findall(regex, text, re.MULTILINE)
    require(len(matches) == 1, f'Expected exactly one match for {regex!r}, saw {len(matches)}')
    return matches[0]


def counts(text, label, fields, expected):
    pattern = ', '.join(r'(\d+) ' + name for name in fields)
    raw = one(text, '^' + re.escape(label) + ': ' + pattern + r' \(out of (\d+)\)$')
    values = list(map(int, raw))
    require(sum(values[:-1]) == values[-1] == expected, f'Bad count for {label}: {raw}')
    return dict(zip([*fields, 'total'], values))


def diagnostics(text, marker, total):
    """Reject malformed counters. Preserve measured failures for the report."""
    diag = one(text, '^HARNESS-DIAG-' + re.escape(marker) + ': (.+)$')
    result = {}
    for field in ('units', 'cap_hits', 'parse_failures'):
        values = [item.partition('=')[2] for item in diag.split() if item.partition('=')[0] == field]
        require(len(values) == 1 and re.fullmatch('[0-9]+', values[0]),
                f'Invalid {marker} {field}: {diag}')
        result[field] = int(values[0])
    require(result['units'] == total, f'Unexpected {marker} unit count: {diag}')
    return result


def summarise(out, census):
    logs, codes, scores = {}, {}, {}
    for name in JOBS:
        text = (out / f'{name}.log').read_text(encoding='utf-8')
        code = int((out / f'{name}.exit').read_text())
        require(code in (0, 1) and text, f'{name} exited {code} or gave no output')
        require(not re.search(r'^(?:FAILURE:|panic|PANIC|  MISSING |  catalog not read:)', text, re.M),
                f'{name} reports a harness failure')
        logs[name], codes[name] = text, code
    capabilities = json.loads(logs['capabilities'])
    write_json(out / 'capabilities.json', capabilities)
    owl = capabilities['owl']
    require(codes['capabilities'] == 0 and
            [(e['year'], e['selectable']) for e in owl['editions']] ==
            [('2004', False), ('2009', False), ('2012', True)] and
            {c['class']: c['requiredInput'] for c in owl['owl2Checkers']} ==
            {'DL': 'DL', 'Full': 'Full', 'EL': 'EL', 'QL': 'QL', 'RL': 'Full'},
            'Unexpected editions or checker inputs')
    checked = INVENTORY['reconcile_checked'](census, logs['checked'])
    write_json(out / 'checked.json', checked)
    require(not checked['errors'], str(checked['errors'][:5]))
    require(codes['checked'] == int(checked['all']['correct'] != checked['all']['total']),
            'Checked Direct exit code disagrees with the independently computed result')
    scores['checked'] = checked['all']
    scores['checked-approved'] = checked['approved']
    ordinary = ['pass', 'fail', 'skip', 'unsupported']
    rb = ['pass', 'fail', 'not-refuted', 'unsupported', 'local-override']
    cat = census['catalogues']['all.rdf']
    scores['species'] = counts(logs['species'], 'all.rdf species', ordinary + ['local-override'], cat['cases'])
    for suffix, key, n in [('', 'premise', 60), (' [conclusion]', 'goal', 17)]:
        scores[f'fs-agreement-{key}'] = counts(logs['species'], 'all.rdf fs-rdfxml agreement' + suffix, ordinary, n)
    profiles = INVENTORY['reconcile_profiles'](census, logs['profiles'])
    write_json(out / 'profiles.json', profiles)
    require(not profiles['errors'], str(profiles['errors'][:5]))
    comparisons = profiles['comparisons']
    skipped = sum(profiles['skipped'].values())
    total = sum(comparisons.values()) + skipped
    require(total == 60, 'Unexpected number of paired normative syntaxes')
    scores['profile-pairs'] = {'pass': comparisons['same'], 'fail': comparisons['different'],
                               'skip': skipped, 'total': total}
    bad = comparisons['different'] + sum(s['fail'] + s['undecided'] for s in profiles['corpus'].values())
    require(codes['profiles'] == int(bad > 0), 'Profile exit code disagrees with catalogue')
    for p in census['profileIdentification']:
        scores[f'profile-{p}'] = profiles['corpus'][p]
        scores[f'independent-{p}'] = profiles['independent'][p]
        scores[f'closure-{p}'] = counts(logs['closure'], f'profile-{p}.rdf', ordinary,
                                        census['scopes'][p]['all']['units'])
    one(logs['profiles'], r'^PROFILE EXPECTATIONS all.rdf: 1253 labelled, 1 unlabelled, 0 conflicting$')
    one(logs['profiles'], r'^UNLABELLED RoleChainViolationLumen \[profile RL\]$')
    scores['closure-all'] = counts(logs['rl-all'], 'TOTAL', ordinary, cat['units'])
    scores['experimental-all'] = counts(logs['dl'], 'TOTAL [closure or refutation]', ordinary, cat['units'])
    scores['maxqc'] = counts(logs['maxqc'], 'TOTAL', ordinary, 2)
    require(codes['maxqc'] == codes['maxqc-diff'] == 0, 'Qualified cardinality regression')
    one(logs['maxqc-diff'], r'^SRL-DIFF \[table\] rdfbased-sem-restrict-maxqcr-inst-obj-one: agree .+$')
    scores['experimental-direct'] = counts(logs['dl'], 'EXPERIMENTAL DIRECT DL all statuses',
                                           ordinary, checked['all']['total'])
    scores['experimental-approved'] = counts(logs['dl'],
        'IN-SCOPE TOTAL [dl] status Approved, species DL, semantics DIRECT', ordinary, checked['approved']['total'])
    for tag, key in [('rdf-based', 'rdf'), ('rdf-based or balanced refutation', 'balanced')]:
        for scope, label, key_suffix in [('all', f'all.rdf [{tag}]', ''),
                                         ('approved', f'IN-SCOPE all.rdf [{tag}] status Approved, semantics RDF-BASED', '-approved')]:
            scores[key + key_suffix] = counts(logs['rdf'], label, rb, census['scopes']['RDF-BASED'][scope]['units'])
    for kind in ['fs-input', 'rdfxml-input']:
        scores[kind] = counts(logs['functional'], f'all.rdf [{kind}]', ordinary, 103)
    observed = {}
    for name, marker, total in [('dl', 'OWL TOTAL', 711), ('rl-all', 'OWL TOTAL', 711),
                                ('rdf', 'OWL-RDF-BASED all.rdf', 699), ('closure', 'OWL TOTAL', 334)]:
        observed[name] = diagnostics(logs[name], marker, total)
    absence = int(one(logs['dl'], r'^IN-SCOPE EVIDENCE \[dl\]: (\d+) consistency or negative matches without a required model$'))
    verified, unverified, decided = map(int, one(logs['dl'], r'^CERTIFICATE TOTAL: (\d+) certificate-checked, (\d+) unchecked \(out of (\d+) decided by refutation\)$'))
    require(verified + unverified == decided, 'Bad refutation counts')
    return dict(scores=scores, diagnostics=observed, experimentalApprovedWithoutRequiredModel=absence,
                experimentalRefutationAll=dict(checked=verified, unchecked=unverified), exitCodes=codes,
                jobs=JOBS, fixture='W3C OWL 2, 2009-11-18', edition='2012')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir', type=Path, required=True)
    parser.add_argument('--regression', action='store_true', help='Check measured floors only')
    parser.add_argument('--jobs', type=int, choices=(1, 2, 3), default=2)
    args = parser.parse_args()
    out = args.output_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)
    census = INVENTORY['audit'](INVENTORY['DEFAULT'])
    write_json(out / 'catalogue.json', census)
    require(not census['errors'], str(census['errors']))
    controls()
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(lambda job: run_job(out, job), JOBS))
    report = summarise(out, census)
    return evaluate(out, report, args.regression)


# Floors count definitive answers for the checked API, observed agreement
# for the experimental runners. The full-corpus closure scores include
# tests outside the RL profile. Failure on those tests is still visible.
FLOORS = {
    'checked': 45, 'checked-approved': 36, 'species': 488,
    'profile-EL': 403, 'profile-QL': 408, 'profile-RL': 411,
    # Without premise vocabulary in the conclusion. Keep both sets of scores.
    'independent-EL': 401, 'independent-QL': 408, 'independent-RL': 409,
    'profile-pairs': 55,
    'closure-EL': 118, 'closure-QL': 87, 'closure-RL': 126, 'closure-all': 560,
    'maxqc': 2, 'experimental-direct': 410, 'experimental-all': 697, 'experimental-approved': 350,
    'rdf': 203, 'rdf-approved': 156, 'balanced': 266, 'balanced-approved': 218,
    'fs-input': 84, 'rdfxml-input': 84, 'fs-agreement-premise': 55, 'fs-agreement-goal': 15,
}


def evaluate(out, report, regression):
    scores = report['scores']
    require(scores.keys() == FLOORS.keys(), 'Missing score or unreviewed floor')
    incomplete, regressions = [], []
    for label, score in scores.items():
        ok = score['correct'] if 'correct' in score else score['pass']
        print(f"{label:24} {ok:3}/{score['total']:3}", ', '.join(
            f'{n} {k}' for k, n in score.items() if k not in ('correct', 'pass', 'total') and n))
        if ok != score['total']:
            incomplete.append(label)
        if ok < FLOORS[label] or any(score.get(f, 0) for f in ('wrong', 'error', 'unsupported', 'undecided')):
            regressions.append(label)
    # A timed-out run is never accepted, including when an unrelated
    # result compensates for the loss in an aggregate score.
    for job, counters in report['diagnostics'].items():
        for field in ('cap_hits', 'parse_failures'):
            if counters[field]:
                failure = f"{job} {field}={counters[field]}"
                incomplete.append(failure)
                regressions.append(failure)
    if scores['profile-pairs']['fail']:
        regressions.append('cross-syntax profile disagreement')
    if report['experimentalRefutationAll']['unchecked']:
        incomplete.append('unchecked refutations')
    if report['experimentalApprovedWithoutRequiredModel']:
        incomplete.append('experimental consistency or negative matches without a required model')
    report.update(incomplete=incomplete, regressions=regressions)
    write_json(out / 'summary.json', report)
    print('Fixture coverage', 'INCOMPLETE' if incomplete else 'all measured rows matched')
    print('Regression floors', 'FAIL ' + str(regressions) if regressions else 'met')
    return int(bool(regressions or (incomplete and not regression)))


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (ValueError, OSError, KeyError, TypeError) as e:
        sys.exit(f'OWL audit failed: {e}')
