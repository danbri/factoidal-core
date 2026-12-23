#!/usr/bin/env python3
"""Audit the pinned W3C OWL 2 test denominators without running a reasoner.

Reads the flat RDF/XML export in third_party/testing/owl, including explicit
negative property assertions. See OWL 2 Conformance §§3.2 and 4
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/

Run python3 tools/owl-catalogue-audit.py [--json] [--dir PATH].
The JSON includes every case IRI, its original identifier, labels in both
directions and contributing catalogues. Exit 1 on drift from the pinned
inventory. The separate reconcile_checked(census, log_text) function verifies
each checked Direct DL row against the inventory and recomputes the counts.
reconcile_profiles(census, log_text) checks profile units, syntax provenance
and labelled scores from --profile-id all.rdf.
Use --structural-log PATH to check the independent Functional-Style Syntax
run by case IRI and task. Use --mapping-log PATH to check the standalone
RDF/XML readers and mapped Direct DL results. Use --rdf-rule-table PATH
for RDF-Based rule evidence or --rdf-joint-table PATH for proofs and models at
the joint datatype map. Supply both for a count by distinct task. Add
--strict-rdf to require matches and the separate consistency evidence
for every entailment test in both tables combined. Use --rdf-example-table
PATH separately for model witnesses under substitute meanings. Use - for
standard input.
"""
import argparse
import json
import re
import sys
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from pathlib import Path

DEFAULT = Path(__file__).resolve().parents[1] / 'third_party/testing/owl'
R = '{http://www.w3.org/1999/02/22-rdf-syntax-ns#}'
O = '{http://www.w3.org/2002/07/owl#}'
BASE = 'http://www.w3.org/2007/OWL/testOntology#'
T = '{' + BASE + '}'
TYPES = {
    'consistency': 'ConsistencyTest', 'inconsistency': 'InconsistencyTest',
    'positive-entailment': 'PositiveEntailmentTest',
    'negative-entailment': 'NegativeEntailmentTest',
}
PROFILES = ('EL', 'QL', 'RL')
IDENTIFICATION = 'ProfileIdentificationTest'
FACETS = ('species', 'semantics', 'status', 'profile', 'normativeSyntax')
NEGATABLE = {'profile': PROFILES, 'semantics': ('DIRECT', 'RDF-BASED'), 'species': ('DL',)}
VIEWS = {
    **{'type-' + k + '.rdf': ('type', v) for k, v in TYPES.items()},
    **{'profile-' + p + '.rdf': ('profile', p) for p in PROFILES},
    'syntax-dl.rdf': ('species', 'DL'),
    'semantics-direct.rdf': ('semantics', 'DIRECT'),
}
# Seven entries in this export have an explicit negative DIRECT assertion.
DIRECT_EXTRAS = sorted('WebOnt-' + name for name in (
    'Class-005', 'I4.6-003', 'I4.6-005', 'Restriction-005', 'Thing-005',
    'equivalentClass-008', 'miscellaneous-302'))
EMPTY = 'RL-RDF-rules-tests.rdf'


def label(iri):
    if not iri.startswith(BASE):
        raise ValueError(f'Unexpected OWL test vocabulary IRI {iri}')
    return iri[len(BASE):]


def fields(node):
    # Child order is immaterial. Keep the document text and import links in
    # the comparison so a slice cannot silently change the tested ontology.
    if any(len(child) for child in node):
        raise ValueError(f'Expected flat RDF/XML fields in {node.attrib}')
    return sorted((n.tag, sorted(n.attrib.items()), n.text or '') for n in node)


def _fixture_header(text):
    """Inventory the simple prefix blocks in this export (Structural §3.7).

    Only the pinned ASCII names and HTTP IRIs are in scope. Stop on a new
    header shape so the audit cannot silently misclassify further syntax.
    """
    bindings = {'owl': O[1:-1], 'rdf': R[1:-1],
                'rdfs': 'http://www.w3.org/2000/01/rdf-schema#',
                'xsd': 'http://www.w3.org/2001/XMLSchema#'}
    result = 'strict'
    prefix = re.compile(r'\s*Prefix\s*\(\s*([A-Za-z]*)\s*:\s*=\s*<(https?://[^<>\s]+)>\s*\)')
    pos = 0
    while match := prefix.match(text, pos):
        name, iri = match.groups()
        if name in bindings and result != 'invalid':
            result = 'tolerant' if bindings[name] == iri else 'invalid'
        bindings[name] = iri
        pos = match.end()
    if not re.match(r'\s*Ontology\s*\(', text[pos:]):
        raise ValueError(f'Unrecognised functional header near {text[pos:pos + 40]!r}')
    return result


def read(path):
    root = ET.parse(path)
    errors = []
    cases, contents, imports = {}, {}, {}
    identifiers, references = set(), set()
    for node in root.findall(T + 'TestCase'):
        iri = node.attrib[R + 'about']
        ident = node.findtext(T + 'identifier')
        if len(node.findall(T + 'identifier')) != 1 or not ident:
            raise ValueError(f'{path.name} expected one identifier for {iri}')
        if not iri or iri in cases or ident in identifiers:
            raise ValueError(f'{path.name} missing or duplicate case key {iri!r}, {ident!r}')
        identifiers.add(ident)
        contents[iri] = fields(node)
        row = cases[iri] = {'id': ident, 'negative': defaultdict(list)}
        references.update(n.attrib[R + 'resource'] for n in node.findall(T + 'importedOntology'))
        for key in ('type', *FACETS):
            tag = (R if key == 'type' else T) + key
            values = [label(n.attrib[R + 'resource']) for n in node.findall(tag)]
            row[key] = sorted(set(values))
            if len(values) != len(row[key]):
                if key == 'normativeSyntax' and sorted(values) == ['FUNCTIONAL', 'RDFXML', 'RDFXML']:
                    row['repeatedSyntax'] = 'RDFXML'
                else:
                    errors.append(f'{ident} repeated {key} in {values}')
        row['units'] = sorted(set(row['type']).intersection(TYPES.values()))
        if IDENTIFICATION in row['type']:
            roles = ['Premise']
            if 'PositiveEntailmentTest' in row['type']:
                roles.append('Conclusion')
            if 'NegativeEntailmentTest' in row['type']:
                roles.append('NonConclusion')
            for syntax, stem in [('FUNCTIONAL', 'fs'), ('RDFXML', 'rdfXml')]:
                if syntax not in row['normativeSyntax']:
                    continue
                docs = [(role, n.text or '') for role in ('Premise', 'Conclusion', 'NonConclusion', 'Input')
                        for n in node.findall(T + stem + role + 'Ontology')]
                found = [role for role, _ in docs]
                if found != roles and not (found == ['Input'] and roles == ['Premise'] and stem == 'rdfXml'):
                    errors.append(f'{ident} expected {syntax} documents {roles}, got {found}')
                if stem == 'fs':
                    row['fsHeaders'] = [_fixture_header(text) for _, text in docs]
        if set(row['type']).difference(TYPES.values(), [IDENTIFICATION]):
            errors.append(f"{ident} unknown type in {row['type']}")
    for node in root.findall(O + 'NegativePropertyAssertion'):
        def resource(key):
            children = node.findall(O + key)
            if len(children) != 1:
                raise ValueError(f'{path.name} expected exactly one {key} on a negative assertion')
            return children[0].attrib[R + 'resource']
        iri = resource('sourceIndividual')
        key, value = label(resource('assertionProperty')), label(resource('targetIndividual'))
        row = cases[iri]
        if value not in NEGATABLE.get(key, ()) or value in row[key]:
            errors.append(f'{iri} contradictory or unknown negative {key} {value}')
        negatives = row['negative'][key]
        if value in negatives:
            errors.append(f'{iri} repeated negative {key} {value}')
        negatives.append(value)
        negatives.sort()
    repeated = []
    for node in root.findall(O + 'Thing'):
        iri = node.attrib[R + 'about']
        info = fields(node)
        if iri in imports:
            repeated.append(iri)
            if imports[iri] != info:
                errors.append(f'Conflicting import documents for {iri}')
        imports[iri] = info
    if set(imports) != references:
        errors.append(f'Import document mismatch {sorted(set(imports) ^ references)}')
    return cases, contents, imports, sorted(repeated), errors


def count(rows):
    types = Counter(t for c in rows for t in c['units'])
    return dict(cases=len(rows), units=sum(types.values()), types=dict(types))


def read_slices(directory):
    expected = set(VIEWS) | {'all.rdf', EMPTY}
    actual = {p.name for p in directory.glob('*.rdf')}
    errors = []
    if actual != expected:
        errors.append(f'Missing files {sorted(expected - actual)}, extra files {sorted(actual - expected)}')
    cases, payload, imports, repeated, issues = read(directory / 'all.rdf')
    errors.extend(issues)
    catalogues = {'all.rdf': count(cases.values())}
    members = defaultdict(list)
    for name in sorted(actual - {'all.rdf'}):
        part, body, docs, _, issues = read(directory / name)
        errors.extend(f'{name} {issue}' for issue in issues)
        for iri, row in part.items():
            members[iri].append(name)
            if row != cases.get(iri) or body[iri] != payload.get(iri):
                errors.append(f'{name} case absent or different from all.rdf {iri}')
        for iri, doc in docs.items():
            if doc != imports.get(iri):
                errors.append(f'{name} import differs from all.rdf {iri}')
        wanted = set()
        if name in VIEWS:
            key, value = VIEWS[name]
            wanted = {iri for iri, row in cases.items() if value in row[key]}
        extra = sorted(part[iri]['id'] for iri in set(part) - wanted)
        missing = sorted(cases[iri]['id'] for iri in wanted - set(part))
        catalogues[name] = dict(count(part.values()), extra=extra, missing=missing)
        known = DIRECT_EXTRAS if name == 'semantics-direct.rdf' else []
        if missing or extra != known:
            errors.append(f'{name} missing {missing}, extra {extra}')
    for iri, row in cases.items():
        row['slices'] = members[iri]
        if not row['slices']:
            errors.append(f'No slice contains {iri}')
    return cases, catalogues, imports, repeated, errors


def audit(directory):
    cases, catalogues, imports, repeated, errors = read_slices(directory)
    facets = {}
    for key in FACETS:
        groups = defaultdict(list)
        for row in cases.values():
            groups[' + '.join(row[key]) or 'none'].append(row)
        facets[key] = {k: count(v) for k, v in sorted(groups.items())}
    scopes = {}
    for name, required in {
        'DIRECT': [('semantics', 'DIRECT')],
        'DIRECT + DL': [('semantics', 'DIRECT'), ('species', 'DL')],
        'RDF-BASED': [('semantics', 'RDF-BASED')],
        **{p: [('profile', p)] for p in PROFILES},
    }.items():
        rows = [c for c in cases.values() if all(v in c[k] for k, v in required)]
        scopes[name] = dict(all=count(rows), approved=count([c for c in rows if 'Approved' in c['status']]))
    checks = [c for c in cases.values() if IDENTIFICATION in c['type']]
    profiles = {}
    ids = {row['id'] for row in checks}
    for p in PROFILES:
        positive = {c['id'] for c in checks if p in c['profile']}
        negative = {c['id'] for c in checks if p in c['negative'].get('profile', [])}
        profiles[p] = dict(positive=len(positive), negative=len(negative),
                           unlabelled=sorted(ids - positive - negative))
    for iri, row in cases.items():
        for key in ('species', 'semantics'):
            for value in NEGATABLE[key]:
                if value not in row[key] and value not in row['negative'].get(key, []):
                    errors.append(f'Missing {key} assertion for {value} in {iri}')
    occurrences = {k: sum(c[k] for c in catalogues.values()) for k in ['cases', 'units']}
    no_units = sorted(c['id'] for c in cases.values() if not c['units'])
    duplicate_syntax = sorted(c['id'] for c in cases.values() if 'repeatedSyntax' in c)
    # Keep the pinned arithmetic independent of the Lean reader and runners.
    def check(name, measured, pinned):
        if measured != pinned:
            errors.append(f'{name} measured {measured}, expected {pinned}')
    check('all.rdf', catalogues['all.rdf'], dict(cases=489, units=711, types={
        'ConsistencyTest': 354, 'InconsistencyTest': 128,
        'PositiveEntailmentTest': 206, 'NegativeEntailmentTest': 23}))
    check('occurrences', occurrences, dict(cases=2254, units=3348))
    check('negative assertions', sum(len(v) for c in cases.values() for v in c['negative'].values()), 1191)
    check('imports', (len(imports), len(repeated)), (14, 2))
    check('repeated syntax labels', len(duplicate_syntax), 17)
    check('cases without reasoning units', len(no_units), 7)
    check('status', {k: v['cases'] for k, v in facets['status'].items()},
          {'Approved': 355, 'Proposed': 86, 'Extracredit': 19, 'none': 29})
    check('profile identification', len(checks), 418)
    for p, yes, no in [('EL', 87, 331), ('QL', 65, 353), ('RL', 91, 326)]:
        check(p, profiles[p], dict(positive=yes, negative=no,
              unlabelled=['RoleChainViolationLumen'] if p == 'RL' else []))
    for name, counts in {'DIRECT': (481, 697, 355, 507),
                         'DIRECT + DL': (316, 411, 266, 350), 'RDF-BASED': (482, 699, 351, 500),
                         'EL': (87, 121, 67, 98), 'QL': (65, 87, 45, 65), 'RL': (91, 126, 70, 102)}.items():
        check(name, tuple(scopes[name][s][k] for s in ('all', 'approved') for k in ('cases', 'units')), counts)
    return dict(catalogues=catalogues, occurrences=occurrences, facets=facets, scopes=scopes,
                profileIdentification=profiles, noReasoningUnits=no_units,
                repeatedImportDocuments=repeated, repeatedNormativeSyntax=duplicate_syntax,
                cases=cases, errors=errors)


def _unique_fields(pairs):
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError('duplicate JSON field')
    return fields


def _check_route(case, route, vector, fs):
    rdf = 'RDFXML' in case['normativeSyntax']
    if route == 'rdf':
        valid = rdf and vector is not None
    elif route in ('fallback', 'functional'):
        valid = fs is not None and rdf == (route == 'fallback') and vector == fs
    elif route in ('dl', 'conflict'):
        valid = vector == [False] * len(PROFILES) and (route == 'dl' or rdf)
    else:
        valid = route == 'undecided' and vector is None
    if not valid:
        raise ValueError(f"Invalid profile route {route!r} or verdicts for {case['id']}")


def _profile_unit(line, expected):
    if not line.startswith('PROFILE-UNIT '):
        raise ValueError('missing space after PROFILE-UNIT')
    row = json.loads(line[len('PROFILE-UNIT '):], object_pairs_hook=_unique_fields)
    keys = {'iri', 'id', 'corpus', 'independent', 'functional', 'route', 'independentRoute', 'headers'}
    if not isinstance(row, dict) or set(row) != keys:
        raise ValueError('expected exactly the profile unit fields')
    iri = row['iri']
    if not isinstance(iri, str) or iri not in expected:
        raise ValueError(f'Unexpected profile unit {iri!r}')
    case = expected[iri]
    if row['id'] != case['id']:
        raise ValueError(f'Profile identifier differs from catalogue for {iri}')
    for key in ('corpus', 'independent', 'functional'):
        v = row[key]
        if v is not None and (not isinstance(v, list) or len(v) != len(PROFILES)
                              or not all(type(b) is bool for b in v)):
            raise ValueError(f'Invalid {key} verdicts for {iri}')
    headers = row['headers']
    if (not isinstance(headers, list)
            or any(h not in ('strict', 'tolerant', 'invalid', 'unread') for h in headers)
            or headers != case.get('fsHeaders', [])):
        raise ValueError(f'Functional headers differ from catalogue for {iri}')

    has_fs = 'FUNCTIONAL' in case['normativeSyntax']
    fs, corpus, route = row['functional'], row['corpus'], row['route']
    # All normative FS documents in the pinned export have a complete FS
    # reading, even when a preceding DL or RDF check rejects the input.
    if has_fs != (fs is not None) or has_fs != bool(headers):
        raise ValueError(f'Functional reading differs from catalogue coverage for {iri}')
    _check_route(case, route, corpus, fs)
    _check_route(case, row['independentRoute'], row['independent'], fs)
    has_goal = any(t in case['type'] for t in ('PositiveEntailmentTest', 'NegativeEntailmentTest'))
    if not has_goal and (row['independent'] != corpus or row['independentRoute'] != route):
        raise ValueError(f'Independent reading differs without a conclusion for {iri}')
    return row


def reconcile_profiles(census, log_text):
    """Recompute profile scores and paired syntax comparisons by catalogue IRI.

    A disagreement with a label counts as a failure in the score. Only a
    discrepancy in the inventory or reporting is an audit error.
    """
    expected = {iri: c for iri, c in census['cases'].items() if IDENTIFICATION in c['type']}
    errors = list(census['errors'])
    ids = {c['id'] for c in expected.values()}
    if not expected or len(ids) != len(expected):
        errors.append('Empty profile selection or duplicate catalogue identifier')
    lines = [line.strip() for line in log_text.splitlines()]
    rows = {}
    for n, line in enumerate(lines, 1):
        if not line.startswith('PROFILE-UNIT'):
            continue
        try:
            row = _profile_unit(line, expected)
        except ValueError as exc:
            errors.append(f'Invalid PROFILE-UNIT line {n} ({exc})')
            continue
        iri = row['iri']
        if iri in rows:
            errors.append(f'Duplicate profile unit {iri}')
        else:
            rows[iri] = row
    for iri in sorted(expected.keys() - rows.keys()):
        errors.append(f'Missing profile unit {iri}')

    routes, independent_routes, headers, skipped = Counter(), Counter(), Counter(), Counter()
    contexts = {}
    same, different = 0, 0
    wanted = []
    for iri, row in rows.items():
        routes[row['route']] += 1
        independent_routes[row['independentRoute']] += 1
        headers.update(row['headers'])
        if row['route'] != row['independentRoute']:
            contexts[row['id']] = [row['route'], row['independentRoute']]
            wanted.append(f"PROFILE-CONTEXT {row['id']}: {row['route']} to {row['independentRoute']}")
        if row['route'] == 'fallback':
            wanted.append(f"PROFILE-FALLBACK {row['id']}")
        if not {'RDFXML', 'FUNCTIONAL'}.issubset(expected[iri]['normativeSyntax']):
            continue
        if row['route'] != 'rdf':
            skipped[row['route']] += 1
        elif row['corpus'] == row['functional']:
            same += 1
        else:
            different += 1
            wanted.append(f"PROFILE-SYNTAX-DISAGREE {row['id']}: RDF graph {json.dumps(row['corpus'])}, "
                          f"functional-style documents {json.dumps(row['functional'])} (EL, QL, RL)")
    wanted.append('all.rdf profile verdicts, RDF graph against functional-style documents: '
                  f'{same} same, {different} different')

    def score(outcomes):
        counts = Counter(outcomes)
        return dict(total=sum(counts.values()), **{k: counts[k] for k in ('pass', 'fail', 'undecided')})

    def summary(label, counts):
        wanted.append(('{label}: {pass} pass, {fail} fail, {undecided} undecided '
                       '(out of {total})').format(label=label, **counts))

    views = ('corpus', 'independent')
    scores = {key: {} for key in views}
    approved = {key: {} for key in views}
    unlabelled, conflicts = {}, {}
    for i, profile in enumerate(PROFILES):
        unlabelled[profile], conflicts[profile] = [], []
        labelled = []
        for iri, case in expected.items():
            positive = profile in case['profile']
            negative = profile in case['negative'].get('profile', [])
            label = f"{case['id']} [profile {profile}]"
            if positive == negative:
                (conflicts if positive else unlabelled)[profile].append(case['id'])
                wanted.append(('CONFLICT ' if positive else 'UNLABELLED ') + label)
                if positive:
                    errors.append(f'Contradictory profile labels for {label}')
                continue
            outcomes = {}
            for key in views:
                vector = rows.get(iri, {}).get(key)
                outcomes[key] = ('undecided' if vector is None else
                                 'pass' if vector[i] == positive else 'fail')
            if outcomes['corpus'] == 'fail':
                detail = 'out, annotation in' if positive else 'in, annotation out'
                wanted.append(f'FAIL {label}: verdict {detail}')
            elif outcomes['corpus'] == 'undecided':
                wanted.append(f'UNDECIDED {label}')
            labelled.append((positive, 'Approved' in case['status'], outcomes))
        for key in views:
            scores[key][profile] = score(u[key] for _, _, u in labelled)
            approved[key][profile] = score(u[key] for _, ok, u in labelled if ok)
        title = f'all.rdf ProfileIdentificationTest {profile}'
        for positive, name in ((True, 'in'), (False, 'out')):
            summary(f'{title} [annotated {name}]',
                    score(u['corpus'] for p, _, u in labelled if p == positive))
        summary(title, scores['corpus'][profile])

    total = sum(s['total'] for s in scores['corpus'].values())
    missing = sum(map(len, unlabelled.values()))
    conflicting = sum(map(len, conflicts.values()))
    wanted.append(f'PROFILE EXPECTATIONS all.rdf: {total} labelled, {missing} unlabelled, '
                  f'{conflicting} conflicting')
    markers = ('all.rdf ProfileIdentificationTest', 'all.rdf profile verdicts',
               'PROFILE EXPECTATIONS', 'PROFILE-SYNTAX-DISAGREE', 'UNLABELLED ', 'CONFLICT ')
    actual = Counter(line for line in lines if line.startswith(markers))
    for line in lines:
        if line.startswith(('PROFILE-FALLBACK', 'UNDECIDED ')):
            key, _, reason = line.partition(': ')
            actual[key if reason else line + ' (missing reason)'] += 1
        elif line.startswith('PROFILE-CONTEXT'):
            m = re.fullmatch(r'(PROFILE-CONTEXT .+?: \w+ to \w+)(?: .*)?', line)
            actual[m[1] if m else line] += 1
        elif line.startswith('FAIL '):
            actual[line.partition('; rejected: ')[0]] += 1
    required = Counter(wanted)
    for line in sorted(required.keys() | actual.keys()):
        if required[line] != actual[line]:
            errors.append(f'Profile summary or diagnostic mismatch ({actual[line]} reported): {line}')
    return dict(**scores, approved=approved, unlabelled=unlabelled, conflicts=conflicts,
                comparisons=dict(same=same, different=different), skipped=dict(skipped),
                routes=dict(routes), independentRoutes=dict(independent_routes),
                contexts=contexts, headers=dict(headers), errors=errors)


def _certificates():
    reasons = {'ConsistencyTest': {'singletonModel', 'emptyExtensions', 'assertionModel'},
               'InconsistencyTest': {'clash'}, 'PositiveEntailmentTest': {'consequence'},
               'NegativeEntailmentTest': {'countermodel'}}
    general = 'L4Factoidal.OWL.StructuralCheck.Evidence.'
    conditional = 'L4Factoidal.OWL.DatatypeCheck.Evidence.'
    # Each constructor belongs to exactly one client and one task polarity.
    # Reject a log that relabels conditional evidence as an arbitrary-map result.
    certificates = {general + reason: (task, 'arbitrary')
                    for task, names in reasons.items() for reason in names}
    for required, name, tasks in (
            ('finite-pattern', 'pattern', ('Clash',)),
            ('time-instants', 'time', ('Model', 'Clash')),
            ('reference-floating', 'floating', ('Clash',)),
            ('disjoint-families', 'primitive', ('Model', 'Clash')),
            ('real-family', 'numeric', ('Model', 'Clash', 'Consequence', 'Countermodel')),
            ('boolean', 'boolean', ('Model', 'Consequence')),
            ('string-plain', 'string', ('Clash', 'Consequence'))):
        for kind in tasks:
            task = {'Model': 'ConsistencyTest', 'Clash': 'InconsistencyTest',
                    'Consequence': 'PositiveEntailmentTest', 'Countermodel': 'NegativeEntailmentTest'}[kind]
            certificates[conditional + name + kind] = task, required
    return general, conditional, certificates


# Each category specifies a proved answer independent of the task's
# expected answer. A projected method requires a matching diagnostic
# in the resource-only replay. Other methods require resource inputs.
JOINT_RESOURCE_MODELS = {'joint model', 'joint expanded model', 'joint disjoint model',
                         'joint empty property model', 'joint additional model', 'joint restriction model',
                         'joint class list model', 'joint open list model', 'joint ontology links model',
                         'joint property list model', 'joint mixed list model', 'joint enumeration list model',
                         'joint empty restriction model', 'joint distinct list model',
                         'joint singleton model', 'joint ternary class model',
                         'joint disjoint property model', 'joint collection restriction model'}
JOINT_WITH_GOAL_MODEL = {'joint unit countermodel', 'joint distinct classes', 'joint collection countermodel',
                         'joint mixed list countermodel', 'joint literal alias countermodel',
                         'joint scoped key countermodel', 'joint minimum countermodel',
                         'joint missing target list countermodel', 'joint nontransitive chain countermodel',
                         'joint integer range countermodel', 'joint existential countermodel',
                         'joint absent ontology countermodel', 'joint universal restriction countermodel'}
# The positive test requires a proof that the two methods apply
# under the same assumptions to every RDF 2004 preimage.
JOINT_PROJECTED_PAIRS = {
    'joint shared value equality': {'joint key model', 'joint literal alias model',
                                    'joint data key model'},
    'joint maximum equality': {'joint maximum model'},
    'joint opposed bounds': {'joint opposed model'},
}
JOINT_PROJECTED_MODELS = {'joint literal model', 'joint minimum model', 'joint exact model',
                          'joint unit model', 'joint blank key model', 'joint qualified model',
                          'joint disjoint data model', 'joint open enumeration model'}.union(*JOINT_PROJECTED_PAIRS.values())
JOINT_PROJECTED_COUNTERS = {'joint projected countermodel', 'joint projected restriction countermodel',
                            'joint missing exact countermodel', 'joint unit countermodel',
                            'joint missing bounds countermodel', 'joint literal alias countermodel',
                            'joint scoped key countermodel', 'joint minimum countermodel',
                            'joint qualified countermodel', 'joint disjoint data countermodel',
                            'joint opposed list countermodel'}
JOINT_PROJECTED_CLASHES = {'joint datatype clash', 'joint zero maximum', 'joint distinct fillers',
                           'joint shared value clash', 'joint inverse maximum', 'joint data clash',
                           'joint functional strings', 'joint integer capacity',
                           'joint inverse singleton', 'joint cardinality comparison',
                           'joint disjoint requirements', 'joint local maximum',
                           'joint asserted membership', 'joint functional XML',
                           'joint finite growth', 'joint inverse product'}
JOINT_PROJECTED_ENTAILMENTS = set(JOINT_PROJECTED_PAIRS)
JOINT_PROJECTED = (JOINT_PROJECTED_MODELS | JOINT_PROJECTED_COUNTERS |
                   JOINT_PROJECTED_CLASHES | JOINT_PROJECTED_ENTAILMENTS)


def reconcile_rdf_rules(census, table, *, examples=False, joint=False):
    """Check task identity, outcome polarity and syntax against the independent census."""
    if examples and joint:
        raise ValueError('Example and joint datatype maps require separate replays')
    expected = {(iri, task): c for iri, c in census['cases'].items()
                if 'RDF-BASED' in c['semantics'] for task in c['units']}
    label = 'joint' if joint else 'example' if examples else 'correct'
    allowed = {
        'ConsistencyTest': {label + ' model'},
        'NegativeEntailmentTest': {label + ' countermodel'},
    } if examples or joint else {
        'PositiveEntailmentTest': {'shared restriction', 'resource rules', 'implication', 'vocabulary',
                                   'property chain', 'boolean class', 'enumeration consequence',
                                   'blank node substitution', 'existential witness', 'enumerated classes',
                                   'derived blank node substitution'},
        'InconsistencyTest': {'universal enumeration', 'RL clash', 'impossible body', 'membership contradiction'},
    }
    contrary = {
        'InconsistencyTest': {label + ' model'},
        'PositiveEntailmentTest': {label + ' countermodel'},
    } if examples or joint else {}
    if joint:
        allowed['ConsistencyTest'] = JOINT_RESOURCE_MODELS | JOINT_PROJECTED_MODELS
        allowed['NegativeEntailmentTest'].update(
            {'joint restriction countermodel', 'joint functionality countermodel',
             'joint complement countermodel', 'joint missing union countermodel',
             'joint singleton countermodel', 'joint missing complement countermodel'} |
            JOINT_WITH_GOAL_MODEL | JOINT_PROJECTED_COUNTERS)
        allowed['InconsistencyTest'] = JOINT_PROJECTED_CLASHES
        allowed['PositiveEntailmentTest'] = JOINT_PROJECTED_ENTAILMENTS | {'joint range'}
        contrary = {
            'InconsistencyTest': allowed['ConsistencyTest'],
            'ConsistencyTest': allowed['InconsistencyTest'],
            'NegativeEntailmentTest': allowed['PositiveEntailmentTest'],
            'PositiveEntailmentTest': allowed['NegativeEntailmentTest'],
        }
    unknown = {'no evidence', 'no normative RDF/XML', 'import context', 'non-resource term',
               'missing premise', 'premise parse', 'missing target', 'target parse'}
    errors, units, seen = list(census['errors']), [], set()
    lines = table.splitlines()
    header = 'id\ttype\tstatus\toutcome\tevidence\tiri'
    if not lines or lines[0] != header:
        errors.append('Missing or malformed RDF-Based header')
    for n, line in enumerate(lines[1:], 2):
        fields = line.split('\t')
        if len(fields) != 6:
            errors.append(f'Malformed RDF-Based row {n}')
            continue
        ident, task, status, outcome, evidence, iri = fields
        key = iri, task
        if key not in expected or key in seen:
            errors.append(f'Unexpected or duplicate RDF-Based unit {key}')
            continue
        seen.add(key)
        case = expected[key]
        if ident != case['id'] or [status] != (case['status'] or ['other']):
            errors.append(f'Wrong RDF-Based metadata for {key}')
        if ('RDFXML' not in case['normativeSyntax']) != (evidence == 'no normative RDF/XML'):
            errors.append(f'Wrong RDF/XML availability for {key}')
        valid = (outcome == 'unknown' and evidence in unknown or
                 outcome == label and evidence in allowed.get(task, ()) or
                 outcome == 'disagreement' and evidence in contrary.get(task, ()))
        if not valid:
            errors.append(f'Invalid RDF-Based outcome or evidence for {key}')
        units.append(dict(zip(header.split('\t'), fields)))
    for key in sorted(expected.keys() - seen):
        errors.append(f'Missing RDF-Based unit {key}')
    report = dict(errors=errors, units=units, exampleMap=examples,
                  rdfEvidence=Counter(u['evidence'] for u in units),
                  rdfOutcomes=Counter(u['outcome'] for u in units))
    if joint:
        report['jointMap'] = True
    return report


def reconcile_rdf_combined(census, rule_table, joint_table):
    """Keep each replay intact. Only count a validated pair of compatible tables."""
    rules = reconcile_rdf_rules(census, rule_table)
    joint = reconcile_rdf_rules(census, joint_table, joint=True)
    errors = [f'{source} replay: {error}' for source, replay in [('rule', rules), ('joint', joint)]
              for error in replay['errors']]
    report = dict(errors=errors, rules=rules, joint=joint)
    if errors:
        return report

    def by_task(replay):
        return {(u['iri'], u['type']): u for u in replay['units']}

    def obstacle(unit):
        # A projection can now cover either side of a sequent.
        # Require the resource-only filter to have rejected that input.
        if unit['evidence'] in JOINT_PROJECTED:
            return 'non-resource term'
        if unit['outcome'] == 'unknown' and unit['evidence'] != 'no evidence':
            return unit['evidence']
        return None

    left, right = by_task(rules), by_task(joint)
    for key, one in left.items():
        two = right[key]
        if obstacle(one) != obstacle(two):
            errors.append(f'Different RDF-Based input diagnostics for {key}')
        # A successful rule proves inconsistency or entailment. A
        # model on that exact task would prove the opposite.
        if one['outcome'] == 'correct' and two['outcome'] == 'disagreement':
            errors.append(f'Conflicting RDF-Based rule and joint evidence for {key}')
    if errors:
        return report

    def counts(keys):
        proved = {k for k in keys if left[k]['outcome'] == 'correct'}
        at_map = {k for k in keys if right[k]['outcome'] == 'joint'}
        disagreements = {k for k in keys if right[k]['outcome'] == 'disagreement'}
        return dict(total=len(keys), rules=len(proved), joint=len(at_map),
                    intersection=len(proved & at_map), matches=len(proved | at_map),
                    disagreements=len(disagreements),
                    unknown=len(keys - proved - at_map - disagreements))

    approved = {k for k, u in left.items() if u['status'] == 'Approved'}
    report['rdfCombined'] = dict(all=counts(set(left)), approved=counts(approved))

    # OWL 2 Conformance §3.1.2.1. Join on the same premise document.
    # ValidityTransfer.positive_valid covers all resource model routes and
    # both positive routes for resource-only inputs at one joint map.
    # These are additional obligations on a match, never extra matches.
    # Negative tests need a model of the non-conclusion, which is not
    # a ConsistencyTest on the premise of this case.
    positive = {k for k in left if k[1] == 'PositiveEntailmentTest' and
                (left[k]['outcome'] == 'correct' or right[k]['outcome'] == 'joint')}
    resources = {k for k in positive if left[k]['outcome'] == 'correct' or
                 right[k]['evidence'] == 'joint range'}
    models = {iri for iri, task in right if task == 'ConsistencyTest' and
              right[(iri, task)]['outcome'] == 'joint' and
              right[(iri, task)]['evidence'] in JOINT_RESOURCE_MODELS}
    paired = {k for k in resources if k[0] in models}
    # KeyListCheck.paired, DataKeyCheck.paired, LiteralAliasCheck.paired_sound,
    # MaximumModelCheck.paired and OpposedModel.positive justify these pairings only.
    for answer, witnesses in JOINT_PROJECTED_PAIRS.items():
        available = {iri for (iri, task), unit in right.items() if task == 'ConsistencyTest'
                     and unit['outcome'] == 'joint' and unit['evidence'] in witnesses}
        paired.update(k for k in positive if k[0] in available and right[k]['evidence'] == answer)

    # §3.1.2.2 requires a separate model of the non-conclusion.
    # The methods in JOINT_WITH_GOAL_MODEL check this condition
    # in the joint replay. A countermodel alone answers non-entailment.
    negative = {k for k in right if k[1] == 'NegativeEntailmentTest' and right[k]['outcome'] == 'joint'}
    checked = {k for k in negative if right[k]['evidence'] in JOINT_WITH_GOAL_MODEL}

    # Keep task identities and proof directions for the strict audit.
    # One case can contribute several tasks, all with the same status.
    missing_models = (positive - paired) | (negative - checked)
    report['rdfMissingModels'] = [
        dict(iri=k[0], type=k[1], id=left[k]['id'], status=left[k]['status'],
             role='premise' if k in positive else 'non-conclusion',
             answerEvidence=(left[k] if left[k]['outcome'] == 'correct' else right[k])['evidence'])
        for k in sorted(missing_models)]
    report['rdfPositive'], report['rdfNegative'] = {}, {}
    # A matching Boolean can still lack one of the two consistency
    # obligations in Conformance §3.1.2. The unpaired sets are disjoint
    # subsets of the matches, indexed by different test types.
    report['rdfObligations'] = {}
    for scope, keys in [('all', set(left)), ('approved', approved)]:
        report['rdfPositive'][scope] = dict(matches=len(positive & keys), withPremiseModel=len(paired & keys),
                                            unpaired=len((positive - paired) & keys))
        report['rdfNegative'][scope] = dict(matches=len(negative & keys), withConclusionModel=len(checked & keys),
                                            unpaired=len((negative - checked) & keys))
        counts = report['rdfCombined'][scope]
        missing = len(missing_models & keys)
        covered = counts['matches'] - missing
        report['rdfObligations'][scope] = dict(
            covered=covered, unpaired=missing, outstanding=counts['total'] - covered)
    report['rdfUnresolved'] = Counter(
        right[k]['evidence'] for k in left
        if left[k]['outcome'] == right[k]['outcome'] == 'unknown')
    return report


def reconcile_structural(census, log_text):
    """Audit the separate structural client without counting it as API coverage."""
    expected = {(iri, task) for iri, c in census['cases'].items()
                if 'FUNCTIONAL' in c['normativeSyntax'] and 'DIRECT' in c['semantics']
                and 'DL' in c['species'] for task in c['units']}
    errors, units, seen = list(census['errors']), [], set()
    if len(expected) != 103:
        errors.append(f'Expected 103 structural units, got {len(expected)}')
    general, conditional, certificates = _certificates()
    lines = log_text.splitlines()
    for n, line in enumerate(lines, 1):
        if not line.startswith('STRUCTURAL'):
            continue
        fields = line.split()
        if len(fields) != 5 or fields[0] != 'STRUCTURAL' or not fields[3].startswith((general, conditional)):
            errors.append(f'Malformed structural unit at line {n}')
            continue
        _, iri, task, term, polarity = fields
        key = iri, task
        if key not in expected or key in seen:
            errors.append(f'Unexpected or duplicate structural unit {key}')
            continue
        seen.add(key)
        positive = task in ('ConsistencyTest', 'PositiveEntailmentTest')
        if polarity != f'expected={str(positive).lower()}':
            errors.append(f'Unexpected polarity for {key}')
        evidence = term.rsplit('.', 1)[-1]
        certified_task, required = certificates.get(term, (None, None))
        if term == general + 'unknown':
            outcome = 'unknown'
        elif certified_task == task:
            outcome = 'correct'
        else:
            errors.append(f'Wrong structural evidence {evidence} for {key}')
            outcome = 'wrong'
        case = census['cases'][iri]
        units.append(dict(iri=iri, id=case['id'], type=task, expected=positive,
                          status=next(iter(case['status']), 'other'), profiles=case['profile'],
                          evidence=evidence, requiredMap=required, outcome=outcome))
    for key in sorted(expected - seen):
        errors.append(f'Missing structural unit {key}')
    counts = Counter(u['outcome'] for u in units)
    total = dict(total=len(units), **{k: counts[k] for k in ('correct', 'unknown', 'wrong')})
    summary = ('OWL structural examples {correct}/{total}, {unknown} unknown, {wrong} wrong'
               .format(**total))
    if [s for s in lines if s.startswith('OWL structural examples')] != [summary]:
        errors.append(f'Expected a single summary matching {summary}')
    by_map = Counter(u['requiredMap'] for u in units if u['outcome'] == 'correct')
    return dict(all=total, correctByRequiredMap=dict(by_map), errors=errors, units=units)


def _direct_score(group):
    counts = Counter(u['outcome'] for u in group)
    return dict(correct=counts['correct'], wrong=counts['wrong'], unknown=counts['unknown'],
                error=counts['error'], total=sum(counts.values()))


def _mapping_inputs(directory):
    """Read the actual normative case properties, excluding import wrappers."""
    docs, imports = set(), set()
    roles = {'premise': 459, 'conclusion': 203, 'nonConclusion': 23, 'input': 7}
    for n in ET.parse(directory / 'all.rdf').findall(T + 'TestCase'):
        iri = n.attrib[R + 'about']
        if n.find(T + 'importedOntology') is not None:
            imports.add(iri)
        if not any(x.get(R + 'resource') == BASE + 'RDFXML' for x in n.findall(T + 'normativeSyntax')):
            continue
        for role in roles:
            tag = T + 'rdfXml' + role[0].upper() + role[1:] + 'Ontology'
            for doc in n.findall(tag):
                if not doc.text or (iri, role) in docs:
                    raise ValueError(f'Empty or repeated normative RDF/XML {iri} {role}')
                docs.add((iri, role))
    if Counter(role for _, role in docs) != roles:
        raise ValueError('Expected the pinned 692 normative RDF/XML case-role inputs')
    return docs, imports


_ANNOTATIONS = {'ontology', 'assertions', 'attached', 'nested', 'annotatedAxioms',
                'attachedAssertions', 'ontologyNested', 'axiomNested', 'total'}


def _annotation_counts(c):
    return (isinstance(c, dict) and c.keys() == _ANNOTATIONS
            and all(type(v) is int and v >= 0 for v in c.values())
            and c['total'] == c['ontology'] + c['attached'] + c['nested']
            and c['nested'] == c['ontologyNested'] + c['axiomNested']
            and (not c['ontologyNested'] or c['ontology'])
            and (not c['axiomNested'] or c['attached'])
            and (not c['attachedAssertions'] or c['assertions'])
            and c['attachedAssertions'] <= c['attached']
            and c['annotatedAxioms'] <= c['attached']
            and bool(c['annotatedAxioms']) == bool(c['attached']))


def _mapping_document(d):
    def profiles(p):
        return isinstance(p, list) and len(p) == 3 and all(type(x) is bool for x in p)

    def reason(s):
        return isinstance(s, str) and bool(s.strip())

    if d.keys() != {'id', 'iri', 'role', 'status', 'reason', 'mapped',
                    'annotations', 'profiles', 'old', 'oldError'}:
        return False
    status, m = d['status'], d['mapped']
    if status == 'syntax':
        return (reason(d['reason']) and m is None and d['old'] is d['oldError'] is None
                and d['annotations'] is d['profiles'] is None)
    if m is not None:
        if not (isinstance(m, dict) and m.keys() == {'annotations', 'profiles', 'axioms'}
                and profiles(m['profiles']) and _annotation_counts(m['annotations'])
                and type(m['axioms']) is int
                and m['axioms'] >= max(m['annotations'][k] for k in ('assertions', 'annotatedAxioms'))):
            return False
    if not ((d['old'] is None and reason(d['oldError']))
            or (d['oldError'] is None and _annotation_counts(d['old']))):
        return False
    if status == 'candidate':
        return d['reason'] is None and profiles(d['profiles']) and _annotation_counts(d['annotations'])
    return status == 'error' and reason(d['reason']) and d['annotations'] is d['profiles'] is None


def _mapping_summary(documents):
    def totals(rows):
        counts = Counter()
        for c in rows:
            counts.update(c)
        return {k: counts[k] for k in _ANNOTATIONS}

    statuses = Counter(d['status'] for d in documents)
    mapped = [d['mapped'] for d in documents if d['mapped'] is not None]
    old = [d['old'] for d in documents if d['old'] is not None]
    return dict(inputs=len(documents), mapped=len(mapped), syntax=statuses['syntax'],
                error=statuses['error'], candidate=statuses['candidate'],
                mappedAnnotations=totals(m['annotations'] for m in mapped),
                annotations=totals(d['annotations'] for d in documents if d['annotations']),
                oldCandidates=len(old), old=totals(old))


def reconcile_mapping(census, log_text, directory=DEFAULT):
    """Check named mappings separately from both readers and public API results.

    Verify the protocol, available inputs and evidence polarity. This does
    not rerun Lean's proof checker or infer an answer from a failed mapping.
    """
    cases = census['cases']
    inputs, imports = _mapping_inputs(directory)
    tasks = {(iri, t) for iri, c in cases.items() if 'DIRECT' in c['semantics']
             and 'DL' in c['species'] for t in c['units']}
    errors = list(census['errors'])
    if len(tasks) != 411:
        errors.append(f'Expected 411 mapped Direct DL rows, got {len(tasks)} catalogue units')
    docs, direct, summaries, scores = {}, {}, [], []
    streams = {'MAPPING-UNIT': ('role', inputs, docs), 'MAPPING-DIRECT': ('type', tasks, direct)}
    for n, line in enumerate(log_text.splitlines(), 1):
        line = line.strip()
        if line.startswith(('Mapping available', 'MAPPED DIRECT')):
            scores.append(line)
        if not line.startswith('MAPPING-'):
            continue
        marker, _, payload = line.partition(' ')
        try:
            row = json.loads(payload, object_pairs_hook=_unique_fields)
            if not isinstance(row, dict):
                raise ValueError('expected JSON object')
            if marker == 'MAPPING-SUMMARY':
                summaries.append(row)
                continue
            if marker not in streams:
                raise ValueError('unknown mapping row')
            field, expected, seen = streams[marker]
            key = row.get('iri'), row.get(field)
            if not all(isinstance(k, str) for k in key) or key not in expected or key in seen:
                raise ValueError(f'Unexpected or duplicate key {key}')
            if row.get('id') != cases[key[0]]['id']:
                raise ValueError(f'Identifier differs from catalogue for {key}')
            if field == 'role' and not _mapping_document(row):
                raise ValueError(f'Inconsistent mapping document for {key}')
            seen[key] = row
        except ValueError as exc:
            errors.append(f'{marker} line {n}: {exc}')
    for marker, (_, expected, seen) in streams.items():
        for key in sorted(expected - seen.keys()):
            errors.append(f'Missing {marker} {key}')
    documents = list(docs.values())
    summary = _mapping_summary(documents)
    # Include JSON types, in particular reject True in place of 1.
    if json.dumps(summaries, sort_keys=True) != json.dumps([summary], sort_keys=True):
        errors.append('Expected one MAPPING-SUMMARY matching document counts')

    available = {k for k, d in docs.items() if d['mapped'] is not None}
    general, _, certificates = _certificates()
    goals = {'PositiveEntailmentTest': 'conclusion', 'NegativeEntailmentTest': 'nonConclusion'}
    units = []
    for (iri, task), row in direct.items():
        case = cases[iri]
        expected = task in ('ConsistencyTest', 'PositiveEntailmentTest')
        status = next((s for s in ('Approved', 'Proposed', 'Extracredit') if s in case['status']), 'other')
        if (row.keys() != {'id', 'iri', 'type', 'status', 'expected', 'answer', 'mapped', 'evidence'}
                or row['status'] != status or row['expected'] is not expected
                or not isinstance(row['evidence'], str)):
            errors.append(f'Invalid MAPPING-DIRECT metadata for {iri} {task}')
            continue
        reason = None
        if 'RDFXML' not in case['normativeSyntax']:
            reason = 'no normative RDF/XML'
        elif iri in imports:
            reason = 'requires imports'
        elif (iri, 'premise') not in available:
            reason = 'premise outside mapping fragment'
        elif task in goals and (iri, goals[task]) not in available:
            reason = 'goal outside mapping fragment'
        term, answer = row['evidence'], row['answer']
        certified, required = certificates.get(term, (None, None))
        if row['mapped'] is not (reason is None):
            errors.append(f'Mapping availability mismatch for {iri} {task}')
        if answer is None and term == (reason or general + 'unknown'):
            outcome = 'unknown'
        elif reason is None and certified == task and answer is expected:
            outcome = 'correct'
        else:
            errors.append(f'Wrong mapped answer or evidence for {iri} {task}')
            outcome = 'wrong'
        units.append(dict(row, outcome=outcome, evidence=term.rsplit('.', 1)[-1], requiredMap=required))

    mapped = sum(u['mapped'] is True for u in units)
    total = _direct_score(units)
    approved = _direct_score(u for u in units if u['status'] == 'Approved')
    required = [f"Mapping available for {mapped}/{total['total']} Direct DL tasks"]
    for suffix, s in [('', total), (' Approved', approved)]:
        required.append((f'MAPPED DIRECT DL{suffix}: ' +
                         '{correct} correct, {wrong} wrong, {unknown} unknown, {error} error '
                         '(out of {total})').format(**s))
    if sorted(scores) != sorted(required):
        errors.append('Mapped Direct scores differ from per-task rows')
    by_map = Counter(u['requiredMap'] for u in units if u['outcome'] == 'correct')
    return dict(all=total, approved=approved, mapped=mapped, correctByRequiredMap=dict(by_map),
                documentSummary=summary, documents=documents, units=units, errors=errors)


def reconcile_checked(census, log_text):
    """Recompute checked Direct DL outcomes on all.rdf by (case IRI, type).

    The expected polarity follows from the catalogue's test type. Compare
    the emitted expectation, metadata and both score lines independently.
    Profile groups can overlap. A wrong answer or an integrity fault adds
    an error. Unknown and error responses stay visible in the denominator.
    """
    cases = census['cases']
    statuses = {iri: next(iter(c['status']), 'other') for iri, c in cases.items()}
    expected = {(iri, task) for iri, c in cases.items()
                if 'DIRECT' in c['semantics'] and 'DL' in c['species']
                for task in c['units']}
    errors = list(census['errors'])
    if not expected:
        errors.append('Empty Direct DL selection')
    seen = set()
    units = []
    summaries = []
    for n, line in enumerate(log_text.splitlines(), 1):
        line = line.strip()
        if line.startswith('CHECKED DIRECT DL'):
            summaries.append(line)
        if not line.startswith('CHECKED-UNIT'):
            continue
        try:
            row = json.loads(line[len('CHECKED-UNIT'):], object_pairs_hook=_unique_fields)
            if not isinstance(row, dict):
                raise ValueError('expected a JSON object')
            iri, task = row.get('iri'), row.get('type')
            if not isinstance(iri, str) or not isinstance(task, str):
                raise ValueError('missing or invalid IRI or test type')
        except ValueError as exc:
            errors.append(f'CHECKED-UNIT line {n} invalid JSON row ({exc})')
            continue
        key = iri, task
        if key not in expected:
            errors.append(f'Unexpected checked unit {key}')
            continue
        if key in seen:
            errors.append(f'Duplicate checked unit {key}')
            continue
        seen.add(key)
        case = cases[iri]
        polarity = task in ('ConsistencyTest', 'PositiveEntailmentTest')
        profiles = row.get('profiles')
        if (row.get('catalogue') != 'all.rdf' or row.get('id') != case['id']
                or row.get('status') != statuses[iri] or not isinstance(row.get('reason'), str)
                or not isinstance(profiles, list) or not all(isinstance(p, str) for p in profiles)
                or sorted(profiles) != case['profile']):
            errors.append(f'Checked metadata differs from catalogue for {key}')
        if row.get('expected') is not polarity:
            errors.append(f'Expected polarity differs from catalogue for {key}')
        answer = row.get('answer')
        if answer in ('unknown', 'error'):
            outcome = answer
        elif answer in ('true', 'false'):
            outcome = 'correct' if (answer == 'true') == polarity else 'wrong'
            if outcome == 'wrong':
                errors.append(f'Wrong checked answer for {key} ({answer})')
        else:
            errors.append(f'Invalid checked answer for {key} ({answer!r})')
            continue
        units.append(dict(row, outcome=outcome))

    for key in sorted(expected - seen):
        errors.append(f'Missing checked unit {key}')

    by_type = {t: _direct_score(u for u in units if u['type'] == t) for t in TYPES.values()}
    by_status = {s: _direct_score(u for u in units if statuses[u['iri']] == s)
                 for s in ('Approved', 'Proposed', 'Extracredit', 'other')}
    by_profile = {p: _direct_score(u for u in units if p in cases[u['iri']]['profile']) for p in PROFILES}
    total = _direct_score(units)
    approved = by_status['Approved']
    for suffix, s in [('', total), (' Approved', approved)]:
        line = (f"CHECKED DIRECT DL{suffix}: {s['correct']} correct, {s['wrong']} wrong, "
                f"{s['unknown']} unknown, {s['error']} error (out of {s['total']})")
        if summaries.count(line) != 1:
            errors.append(f'Expected exactly one summary matching {line}')
    if len(summaries) != 2:
        errors.append(f'Expected two checked summaries, got {len(summaries)}')
    return dict(all=total, approved=approved, byType=by_type, byStatus=by_status,
                byProfile=by_profile, errors=errors, units=units)


def summary(report):
    print('OWL 2 fixture inventory. Counts are cases / reasoning units, before evaluation.')
    for name, stats in report['catalogues'].items():
        print(f"{name:32} {stats['cases']:4} / {stats['units']:4}")
        for key in ('extra', 'missing'):
            if stats.get(key):
                print('  ' + key + ' relative to the label filter  ' + ', '.join(stats[key]))
    raw = report['occurrences']
    print(f"Overlapping file occurrences      {raw['cases']} / {raw['units']}")
    print('Reasoning units  ' + ', '.join(
        f'{k} {v}' for k, v in report['catalogues']['all.rdf']['types'].items()))
    print('No reasoning units  ' + ', '.join(report['noReasoningUnits']))
    print('Positive labels in all.rdf, grouped by exact combination')
    for key, groups in report['facets'].items():
        print(key + '  ' + ', '.join(f"{k} {v['cases']}/{v['units']}" for k, v in groups.items()))
    for name, view in report['scopes'].items():
        all_rows, approved = view['all'], view['approved']
        print(f"{name:14} all {all_rows['cases']:3}/{all_rows['units']:3}   "
              f"Approved {approved['cases']:3}/{approved['units']:3}")
    for name, p in report['profileIdentification'].items():
        missing = ' ' + ', '.join(p['unlabelled']) if p['unlabelled'] else ''
        print(f"Profile identification {name}   {p['positive']} positive, {p['negative']} negative, "
              f"{len(p['unlabelled'])} unlabelled{missing}")
    print(f"Repeated import documents {len(report['repeatedImportDocuments'])}, "
          f"repeated normative syntax labels {len(report['repeatedNormativeSyntax'])}")
    for error in report['errors']:
        print('ERROR  ' + error, file=sys.stderr)


def rdf_summary(report):
    """Distinguish the joint map, substitute meanings, and rule-only results."""
    if 'joint' in report:
        if 'rdfCombined' not in report:
            return
        for scope, counts in report['rdfCombined'].items():
            label = 'Approved' if scope == 'approved' else scope
            noun = 'disagreement' if counts['disagreements'] == 1 else 'disagreements'
            print(f"RDF-Based rules and parameterised joint map, {label} ({counts['total']} units)"
                  f"  {counts['rules']} rule matches, {counts['joint']} joint matches, "
                  f"{counts['intersection']} in both, {counts['matches']} distinct matches, "
                  f"{counts['disagreements']} {noun}, {counts['unknown']} unknown")
            pair = report['rdfPositive'][scope]
            print(f"  Positive matches with a premise model at this map, {label}  "
                  f"{pair['withPremiseModel']} of {pair['matches']}, {pair['unpaired']} unpaired")
            neg = report['rdfNegative'][scope]
            print(f"  Negative matches with a non-conclusion model at this map, {label}  "
                  f"{neg['withConclusionModel']} of {neg['matches']}, {neg['unpaired']} unpaired")
            evidence = report['rdfObligations'][scope]
            print(f"  Matches including the required model evidence, {label}  "
                  f"{evidence['covered']} of {counts['total']}, {evidence['outstanding']} outstanding")
        if report['rdfUnresolved']:
            print('Unresolved tasks by reason  ' + ', '.join(
                f'{reason} {n}' for reason, n in sorted(report['rdfUnresolved'].items())))
        for task in report['rdfMissingModels']:
            print(f"  Missing {task['role']} model  {task['status']} {task['id']} "
                  f"{task['type']} ({task['answerEvidence']})")
        report = report['joint']
    else:
        if report.get('jointMap'):
            scope, label, title = 'joint map', 'joint', 'Parameterised joint datatype map'
        elif report['exampleMap']:
            scope, label, title = 'example map', 'example', 'Substitute datatype map only'
        else:
            print(f"Checked {len(report['units'])} RDF-Based rule results against all.rdf")
            return
        print(f"Checked {len(report['units'])} RDF-Based {scope} results against all.rdf")
        outcomes = report['rdfOutcomes']
        print(f"{title}, {outcomes[label]} matches, {outcomes['disagreement']} disagreements, "
              f"{outcomes['unknown']} unknown")
    for u in report['units']:
        if u['outcome'] == 'disagreement':
            print(f"  {u['status']} {u['id']} {u['type']} ({u['evidence']})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dir', type=Path, default=DEFAULT)
    parser.add_argument('--json', action='store_true')
    logs = parser.add_mutually_exclusive_group()
    logs.add_argument('--structural-log', type=argparse.FileType('r', encoding='utf-8'))
    logs.add_argument('--mapping-log', type=argparse.FileType('r', encoding='utf-8'))
    logs.add_argument('--rdf-rule-table', type=argparse.FileType('r', encoding='utf-8'))
    logs.add_argument('--rdf-example-table', type=argparse.FileType('r', encoding='utf-8'))
    parser.add_argument('--rdf-joint-table', type=argparse.FileType('r', encoding='utf-8'))
    parser.add_argument('--strict-rdf', action='store_true',
                        help='Require a match and all §3.1.2 model evidence on every RDF-Based task')
    args = parser.parse_args()
    if args.strict_rdf and not (args.rdf_joint_table and args.rdf_rule_table):
        parser.error('--strict-rdf requires both --rdf-rule-table and --rdf-joint-table')
    if args.rdf_joint_table:
        if args.structural_log or args.mapping_log or args.rdf_example_table:
            parser.error('--rdf-joint-table can only be combined with --rdf-rule-table')
        if args.rdf_joint_table is args.rdf_rule_table:
            parser.error('Only one RDF-Based table can use standard input')
    try:
        report = audit(args.dir)
        if args.structural_log:
            report = reconcile_structural(report, args.structural_log.read())
        elif args.mapping_log:
            report = reconcile_mapping(report, args.mapping_log.read(), args.dir)
        elif args.rdf_joint_table and args.rdf_rule_table:
            report = reconcile_rdf_combined(report, args.rdf_rule_table.read(), args.rdf_joint_table.read())
            if args.strict_rdf and not report['errors']:
                scope = report['rdfObligations']['all']
                if scope['outstanding']:
                    report['errors'].append(
                        f"RDF-Based coverage incomplete on {scope['outstanding']} tasks "
                        f"including {scope['unpaired']} matches missing model evidence")
        elif args.rdf_joint_table:
            report = reconcile_rdf_rules(report, args.rdf_joint_table.read(), joint=True)
        elif args.rdf_rule_table:
            report = reconcile_rdf_rules(report, args.rdf_rule_table.read())
        elif args.rdf_example_table:
            report = reconcile_rdf_rules(report, args.rdf_example_table.read(), examples=True)
    except (ET.ParseError, OSError, ValueError, KeyError) as exc:
        report = {'errors': [str(exc)]}
    if args.json:
        print(json.dumps(report, sort_keys=True, indent=2))
    elif 'cases' in report:
        summary(report)
    elif 'units' in report or 'joint' in report:
        if 'rdfEvidence' in report or 'joint' in report:
            rdf_summary(report)
        elif 'documents' in report:
            print(f"Checked {len(report['documents'])} RDF/XML documents and "
                  f"{len(report['units'])} Direct DL results against all.rdf")
        else:
            print(f"Checked {len(report['units'])} structural results against all.rdf")
        for error in report['errors']:
            print('ERROR  ' + error, file=sys.stderr)
    else:
        print('ERROR  ' + report['errors'][0], file=sys.stderr)
    return int(bool(report['errors']))


if __name__ == '__main__':
    sys.exit(main())
