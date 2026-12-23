#!/usr/bin/env python3
"""Compare the selected families with every OWL 2 profile identification label.

Use the combined OwlDirectExamples, OwlMappingReview and OwlHeaderReview
log. Lean supplies the verdicts. Check the observations against all.rdf,
the mapping inventory and the overlapping Direct inputs. --strict requires
agreement on all explicit labels after incorporating the separate §3.7
and canonical parsing exclusions. Unlabelled observations earn no credit.
"""
import argparse
import csv
import json
import runpy
import sys
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from pathlib import Path

SCOPE = runpy.run_path(str(Path(__file__).with_name('owl-scope-audit.py')))
CATALOGUE = SCOPE['CATALOGUE']
FAMILY = SCOPE['SYNTAX']['WITNESS']['FAMILY']
PROFILES, LANGUAGES = CATALOGUE['PROFILES'], SCOPE['LANGUAGES']
FORMS = {'FUNCTIONAL': 'fs', 'RDFXML': 'rdfXml'}
MARKER = 'PROFILE-FAMILY'


def inventory(cases, directory):
    """Find actual roles, including a bare inputOntology on a syntactic test."""
    required = {}
    for node in ET.parse(directory / 'all.rdf').findall(CATALOGUE['T'] + 'TestCase'):
        iri = node.attrib[CATALOGUE['R'] + 'about']
        if iri not in cases:
            continue
        want = required[iri] = set()
        for form in cases[iri]['normativeSyntax']:
            prefix = CATALOGUE['T'] + FORMS[form]
            n = len(want)
            for role in FAMILY['ROLES']:
                if node.find(prefix + role[0].upper() + role[1:] + 'Ontology') is not None:
                    want.add((form, role))
            if len(want) == n:
                raise ValueError(f'Missing {form} inputs for {iri}')
        if not want:
            raise ValueError(f'No normative input for {iri}')
    if required.keys() != cases.keys():
        raise ValueError('Profile inventory differs from catalogue')
    return required


def _input(iri, row, family, direct):
    if not isinstance(row, dict) or row.keys() != {'syntax', 'role', 'reading'}:
        raise ValueError('Invalid input record')
    form, role = row['syntax'], row['role']
    doc = SCOPE['_reading'](row['reading'])
    keys = 1
    if form == 'RDFXML':
        record = family[iri, role]
        if record['axioms'] != (doc['axioms'] if doc else None):
            raise ValueError('Availability or axiom count differs from family log')
        keys = record['keys']
    if doc is not None:
        doc['keys'] = keys
        if keys == 1 and doc['family']['typing'] != doc['typing']['typed']:
            raise ValueError('Single-source typing differs from root')
    key = iri, form, role
    if key in direct and doc != direct[key]:
        raise ValueError(f'Profile and Direct readings differ for {key}')
    if form == 'FUNCTIONAL' and key not in direct:
        raise ValueError('Functional input outside the pinned Direct replay')
    return {lang: SCOPE['_verdict'](doc, lang) for lang in LANGUAGES}


def _prefixes(text, cases, required):
    expected = {}
    for iri, case in cases.items():
        roles = [role for role in FAMILY['ROLES'] if ('FUNCTIONAL', role) in required[iri]]
        for role, predicted in zip(roles, case.get('fsHeaders', []), strict=True):
            expected[iri, role] = predicted
    headers = {}
    for line in text.splitlines():
        if not line.startswith('PROFILE-PREFIX'):
            continue
        marker, _, raw = line.partition(' ')
        data = json.loads(raw, object_pairs_hook=CATALOGUE['_unique_fields'])
        if (marker != 'PROFILE-PREFIX' or not isinstance(data, dict)
                or data.keys() != {'iri', 'role', 'checks'}):
            raise ValueError('Invalid profile prefix record')
        key = data['iri'], data['role']
        if key not in expected or key in headers:
            raise ValueError(f'Unexpected or repeated prefix input {key}')
        h = data['checks']
        # In the pinned export the spellings pass the reader's necessary
        # checks. A failed strict check must also show a name violation.
        want = expected[key]
        if (not isinstance(h, dict) or h.keys() != {'names', 'strict', 'tolerant'} or
                h['names'] is not (want == 'strict') or h['strict'] is not (want == 'strict') or
                h['tolerant'] is not (want != 'invalid')):
            raise ValueError(f'Prefix evidence disagrees with catalogue for {key}')
        headers[key] = want
    if headers.keys() != expected.keys():
        raise ValueError('Missing Functional Syntax prefix evidence')
    return headers


def _direct_findings(text, direct):
    """Index the Direct diagnostics validated by the witness and syntax audits."""
    wanted = {(iri, role) for iri, form, role in direct if form == 'RDFXML'}
    agreements, reasons = {}, {}
    for line in text.splitlines():
        marker, _, raw = line.partition(' ')
        if marker not in ('TABLE5-FAMILY', 'UNMAPPED-INPUT'):
            continue
        row = json.loads(raw, object_pairs_hook=CATALOGUE['_unique_fields'])
        key = row['iri'], row['role']
        if marker == 'TABLE5-FAMILY':
            if key in agreements or type(row['agreement']) is not bool:
                raise ValueError(f'Invalid Direct agreement for {key}')
            agreements[key] = row['agreement']
        elif reasons.setdefault(key, row['reason']) != row['reason']:
            raise ValueError(f'Conflicting Direct reasons for {key}')
    if agreements.keys() != wanted or not reasons.keys() <= wanted:
        raise ValueError('Direct diagnostics differ from the RDF/XML inventory')
    return {key: (agreements[key], reasons.get(key)) for key in wanted}


def _obstructions(text, required, family, direct):
    expected = {(iri, role) for iri, roles in required.items() for form, role in roles if form == 'RDFXML'}
    overlap = _direct_findings(text, direct)
    reasons = {'missingHeader', 'ambiguousHeader', 'assignment', 'blankNode', 'listNoSequence', 'list',
               'classAssignment', 'anonymousPropertyType'}
    findings = {}
    for line in text.splitlines():
        if not line.startswith('PROFILE-OBSTRUCTION'):
            continue
        marker, _, raw = line.partition(' ')
        d = json.loads(raw, object_pairs_hook=CATALOGUE['_unique_fields'])
        if (marker != 'PROFILE-OBSTRUCTION' or not isinstance(d, dict)
                or d.keys() != {'iri', 'role', 'route', 'reason', 'both', 'agreement'}):
            raise ValueError('Invalid obstruction record')
        key = d['iri'], d['role']
        if key not in expected or key in findings:
            raise ValueError(f'Unexpected or repeated obstruction input {key}')
        source = family[key]
        route, reason, both = d['route'], d['reason'], d['both']
        if route != source['route'] or type(d['agreement']) is not bool:
            raise ValueError(f'Inconsistent obstruction source {key}')
        if key in overlap and (d['agreement'], reason) != overlap[key]:
            raise ValueError(f'Profile and Direct obstructions differ for {key}')
        if reason is None:
            if both is not None or route == 'syntax':
                raise ValueError('Missing obstruction or unexpected coverage')
            findings[key] = None
            continue
        if source['keys'] is not None or both is not (route == 'syntax' or d['agreement']):
            raise ValueError(f'Obstruction conflicts with reading or Table 5 coverage {key}')
        if ((route == 'syntax' and (reason != 'syntax' or d['agreement'])) or
                (route == 'imports' and reason not in ('missingHeader', 'ambiguousHeader', 'importHeader')) or
                (route == 'standalone' and reason not in reasons)):
            raise ValueError(f'Obstruction conflicts with route {key}')
        findings[key] = dict(reason=reason, both=both)
    if findings.keys() != expected:
        raise ValueError('Missing RDF/XML obstruction record')
    return findings


def _outcomes(labels, results):
    answers = {}
    for p in PROFILES:
        if labels[p] == 'unlabelled':
            answers[p] = 'unlabelled'
        elif results[p] == 'pending':
            answers[p] = 'pending'
        elif (results[p] == 'certified') == (labels[p] == 'in'):
            answers[p] = 'agree'
        else:
            answers[p] = 'disagree'
    return answers


def _case(data, case, expected, family, direct, headers, findings):
    if data.keys() != {'iri', 'inputs', *LANGUAGES} or not isinstance(data['inputs'], list):
        raise ValueError('Invalid fields')
    docs = {}
    for entry in data['inputs']:
        form, role = entry['syntax'], entry['role']
        if (form, role) not in expected or (form, role) in docs:
            raise ValueError(f'Unexpected or repeated document {(form, role)}')
        docs[form, role] = _input(data['iri'], entry, family, direct)
    if docs.keys() != expected or not docs:
        raise ValueError(f'Incomplete profile inputs for {case["id"]}')
    # JointIdentification.excluded_iff and certified_iff check the
    # aggregate supplied by Lean independently of catalogue labels.
    for lang in LANGUAGES:
        values = {d[lang] for d in docs.values()}
        result = data[lang]
        if (result not in ('certified', 'excluded', 'pending') or
                (result == 'excluded') != ('excluded' in values) or
                (result == 'certified') != (values == {'certified'})):
            raise ValueError(f'Inconsistent {lang} aggregate')
    labels = SCOPE['profile_labels'](case)
    prefixes = {role: headers[data['iri'], role] for f, role in docs if f == 'FUNCTIONAL'}
    # Count the effect of the additional exclusion proved by
    # JointProfileHeaders.excludes_all, preserving the structural result.
    blocked = any(v != 'strict' for v in prefixes.values())
    after = dict.fromkeys(LANGUAGES, 'excluded') if blocked else data
    # A positive obstruction reaches all admissible families at the
    # default mapping. A null reading alone never changes an outcome.
    reasons = {role: finding for f, role in docs if f == 'RDFXML'
               and (finding := findings[data['iri'], role]) is not None}
    complete = dict.fromkeys(LANGUAGES, 'excluded') if reasons else after
    return dict(id=case['id'], iri=data['iri'], status=case['status'], labels=labels,
                outcomes=_outcomes(labels, data), withHeaders=_outcomes(labels, after),
                obstructions=reasons, reviewed=_outcomes(labels, complete),
                prefixes=prefixes, headerExcluded=blocked, inputExcluded=blocked or bool(reasons),
                inputs={f'{f}/{r}': doc for (f, r), doc in docs.items()},
                **{lang: data[lang] for lang in LANGUAGES})


def reconcile(text, cases, required, family, direct, strict=False):
    rows, errors = {}, []
    try:
        headers = _prefixes(text, cases, required)
        findings = _obstructions(text, required, family, direct)
    except (KeyError, TypeError, ValueError) as exc:
        return dict(errors=[str(exc)])
    for i, line in enumerate(text.splitlines(), 1):
        if not line.startswith(MARKER):
            continue
        try:
            marker, _, raw = line.partition(' ')
            data = json.loads(raw, object_pairs_hook=CATALOGUE['_unique_fields'])
            iri = data['iri']
            if marker != MARKER or iri not in cases or iri in rows:
                raise ValueError(f'Unexpected or duplicate result {iri}')
            rows[iri] = _case(data, cases[iri], required[iri], family, direct, headers, findings)
        except (KeyError, TypeError, ValueError) as exc:
            errors.append(f'{MARKER} line {i}: {exc}')
    errors.extend(f'Missing {MARKER} {iri}' for iri in sorted(cases.keys() - rows.keys()))
    if errors:
        return dict(errors=errors)
    ordered = sorted(rows.values(), key=lambda r: r['id'])

    def summary(group, field='outcomes'):
        return {p: dict(Counter(row[field][p] for row in group)) for p in PROFILES}

    labels = Counter(r['outcomes'][p] for r in ordered for p in PROFILES)
    adjusted = Counter(r['withHeaders'][p] for r in ordered for p in PROFILES)
    reviewed = Counter(r['reviewed'][p] for r in ordered for p in PROFILES)
    if strict and (reviewed['disagree'] or reviewed['pending']):
        errors.append('Some explicit profile labels disagree or remain undecided')
    excluded = [r for r in ordered if r['inputExcluded']]
    return dict(errors=errors, tests=len(ordered), all=summary(ordered), labels=dict(labels),
                prefixes=dict(Counter(headers.values())),
                headerExcluded=sum(r['headerExcluded'] for r in ordered),
                withHeaders=summary(ordered, 'withHeaders'), labelsWithHeaders=dict(adjusted),
                obstructions=dict(Counter(f['reason'] for f in findings.values() if f)),
                blockedTests=sum(bool(r['obstructions']) for r in ordered),
                inputExcluded=len(excluded), excludedLabels=summary(excluded, 'reviewed'),
                reviewed=summary(ordered, 'reviewed'), labelsReviewed=dict(reviewed),
                approvedReviewed=summary([r for r in ordered if 'Approved' in r['status']], 'reviewed'),
                extraReviewed=summary([r for r in ordered if 'Extracredit' in r['status']], 'reviewed'),
                approved=summary([r for r in ordered if 'Approved' in r['status']]),
                byLabel={label: {p: dict(Counter(r[p] for r in ordered if r['labels'][p] == label))
                                 for p in PROFILES} for label in ('in', 'out', 'unlabelled')},
                inputs={lang: dict(Counter(doc[lang] for r in ordered for doc in r['inputs'].values()))
                        for lang in LANGUAGES}, cases=ordered)


def direct_summary(readings, cases):
    """Intersect DL and header evidence on each task's own normative documents."""
    headers = {(r['iri'], role): verdict for r in cases for role, verdict in r['prefixes'].items()}
    tasks, docs = defaultdict(list), {}
    for row in readings:
        passing = True
        for role, d in row['inputs'].items():
            key = row['iri'], role
            allowed = row['syntax'] != 'FUNCTIONAL' or headers[key] == 'strict'
            ok = allowed and SCOPE['_verdict'](d, 'DL') == 'certified'
            docs[row['syntax'], key] = ok
            passing &= ok
        tasks[row['iri'], row['type']].append((passing, row['grammarCredited']))
    return dict(inputs=len(docs), checked=sum(docs.values()), tasks=len(tasks),
                everyForm=sum(all(a for a, _ in pairs) for pairs in tasks.values()),
                supported=sum(all(a and b for a, b in pairs) for pairs in tasks.values()))


def audit(text, strict=False, directory=CATALOGUE['DEFAULT']):
    text = '\n'.join(line.strip() for line in text.splitlines())
    census = CATALOGUE['audit'](directory)
    if census['errors']:
        return dict(errors=census['errors'])
    families = FAMILY['reconcile_family'](census, text, directory)
    if families['errors']:
        return dict(errors=families['errors'])
    cases = {k: c for k, c in census['cases'].items() if CATALOGUE['IDENTIFICATION'] in c['type']}
    required = inventory(cases, directory)
    units = [dict(iri=k, type=task, normativeSyntax=c['normativeSyntax']) for k, c in census['cases'].items()
             if 'DIRECT' in c['semantics'] and 'DL' in c['species'] for task in c['units']]
    direct, errors = SCOPE['_documents'](units, text)
    if errors:
        return dict(errors=errors)
    family = {(d['iri'], d['role']): d for d in families['documents']}
    report = reconcile(text, cases, required, family, direct, strict)
    if 'cases' not in report:
        return report
    syntax = SCOPE['SYNTAX']['reconcile_syntax'](census, text, directory, input_log=text.splitlines())
    if syntax['errors']:
        return dict(errors=syntax['errors'])
    logical = SCOPE['reconcile'](syntax['units'], text)
    if logical['errors']:
        return dict(errors=logical['errors'])
    # §3.4 includes extra credit among WG approvals, while leaving
    # the expectation of successful execution separate.
    report['directWithHeaders'] = {'all': direct_summary(logical['readings'], report['cases'])}
    for key, statuses in [('approved', {'Approved'}), ('extra', {'Extracredit'}),
                          ('wgApproved', {'Approved', 'Extracredit'})]:
        group = [r for r in logical['readings'] if r['status'] in statuses]
        report['directWithHeaders'][key] = direct_summary(group, report['cases'])
    return report


def write_tsv(report, output):
    cols = ('id', 'status', 'DL', 'prefixes', 'headerExcluded', 'obstructions', 'inputExcluded',
            *(col for p in PROFILES for col in (p + 'Label', p, p + 'Outcome', p + 'WithHeaders', p + 'Reviewed')),
            'inputs', 'iri')
    table = csv.DictWriter(output, fieldnames=cols, delimiter='\t', lineterminator='\n')
    table.writeheader()
    for r in report['cases']:
        row = dict(id=r['id'], status=','.join(r['status']), DL=r['DL'], iri=r['iri'],
                   prefixes=SCOPE['_json'](r['prefixes']), headerExcluded=r['headerExcluded'],
                   obstructions=SCOPE['_json'](r['obstructions']), inputExcluded=r['inputExcluded'],
                   inputs=SCOPE['_json'](r['inputs']))
        for p in PROFILES:
            row.update({p: r[p], p + 'Label': r['labels'][p], p + 'Outcome': r['outcomes'][p],
                        p + 'WithHeaders': r['withHeaders'][p], p + 'Reviewed': r['reviewed'][p]})
        table.writerow(row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log', required=True, type=argparse.FileType('r', encoding='utf-8'))
    parser.add_argument('--strict', action='store_true')
    out = parser.add_mutually_exclusive_group()
    out.add_argument('--json', action='store_true')
    out.add_argument('--tsv', action='store_true')
    args = parser.parse_args()
    try:
        report = audit(args.log.read(), args.strict)
    except (OSError, ValueError, KeyError, ET.ParseError) as exc:
        report = dict(errors=[str(exc)])
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        if args.tsv:
            if not report['errors']:
                write_tsv(report, sys.stdout)
        elif 'tests' in report:
            print('Selected OWL 2 families under the joint grammar laws. No conformance claim.')
            for key in ('tests', 'labels', 'all', 'approved', 'byLabel', 'inputs',
                        'prefixes', 'headerExcluded', 'withHeaders', 'labelsWithHeaders', 'obstructions',
                        'blockedTests', 'inputExcluded', 'excludedLabels',
                        'reviewed', 'approvedReviewed', 'extraReviewed', 'labelsReviewed', 'directWithHeaders'):
                print(key, report[key])
        for error in report['errors']:
            print('ERROR  ' + error, file=sys.stderr)
    return int(bool(report['errors']))


if __name__ == '__main__':
    sys.exit(main())
