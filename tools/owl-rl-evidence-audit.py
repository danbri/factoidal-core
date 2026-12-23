#!/usr/bin/env python3
"""Audit independent RDF-Based evidence for the OWL 2 RL-labelled fixtures.

The run with l4owl-probe profile-RL.rdf is optional. Its summary checks
sample sizes and the number of matches by absence. It supplies no evidence
for an individual answer. The default uses the three single-document
reviews. An explicit import mode adds the audited premise comparisons,
only on tasks where the single-document readers excluded imports.
The separate --forward option uses strict prefix checks by default.
Use --prefix-mode tolerant to admit coherent repetitions of built-in bindings.
Use --omit-forward-facets to withhold forward proofs from the printed Table 5.7.
This measures fixture coverage, not completeness of the RL/RDF rules.
"""
import argparse
import csv
import json
import re
import runpy
import sys
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path

FORWARD = runpy.run_path(str(Path(__file__).with_name('owl-forward-audit.py')))
IMPORTS = FORWARD['IMPORTS']
PLAIN = IMPORTS['BASE']
APPLICABILITY = runpy.run_path(str(Path(__file__).with_name('owl-applicability-audit.py')))
CATALOGUE = PLAIN['CATALOGUE']
SLICE = 'profile-RL.rdf'
MODEL_TASKS = ('ConsistencyTest', 'NegativeEntailmentTest')
COLUMNS = ('id', 'type', 'status', 'rdfBased', 'approvedSample', 'reader', 'outcome',
           'source', 'missingModel', 'ruleEvidence', 'jointEvidence', 'exactEvidence', 'iri')


def inventory():
    census, imports = PLAIN['inventory']()
    if census['errors']:
        raise ValueError(' | '.join(census['errors']))
    path = CATALOGUE['DEFAULT'] / 'all.rdf'
    eligibility = APPLICABILITY['inventory'](census['cases'], APPLICABILITY['read_links'](path))
    # Count the actual fields, including available non-normative documents.
    # These are the inventory lines in the native probe, before execution.
    r, t = CATALOGUE['R'], CATALOGUE['T']
    fields = Counter()
    for node in ET.parse(path).findall(t + 'TestCase'):
        case = census['cases'][node.attrib[r + 'about']]
        if SLICE not in case['slices']:
            continue
        for label, role in [('RDF/XML premise', 'rdfXmlPremise'),
                            ('RDF/XML conclusion', 'rdfXmlConclusion'),
                            ('RDF/XML non-conclusion', 'rdfXmlNonConclusion'),
                            ('OWL functional-syntax premise', 'fsPremise')]:
            fields[label] += node.find(t + role + 'Ontology') is not None
        fields['functional-syntax only'] += (node.find(t + 'rdfXmlPremiseOntology') is None and
                                             node.find(t + 'fsPremiseOntology') is not None and
                                             'FUNCTIONAL' in case['normativeSyntax'])
    return census, imports, eligibility, fields


def evidence(census, imports, eligibility, rules, joint, plain, *, mode='single', tables=None, forward=None,
             prefix_mode='strict', omit_forward_facets=False):
    """Join on case IRI and task only after validating the entire catalogue."""
    documents = PLAIN['reconcile'](census, imports, plain, rules, joint)
    if documents['errors']:
        raise ValueError(' | '.join(documents['errors']))
    # The exact-document audit validates these same two inputs but exposes
    # aggregate counts only. Get the checked per-task model obligations.
    combined = CATALOGUE['reconcile_rdf_combined'](census, rules, joint)
    if combined['errors']:
        raise ValueError(' | '.join(combined['errors']))

    def index(units):
        return {(u['iri'], u['type']): u for u in units}

    comparisons = {}
    if mode != 'single':
        if mode not in IMPORTS['MODES']:
            raise ValueError(f'Unknown premise selection {mode}')
        if tables is None:
            tables = [(IMPORTS['RESULTS'] / f'owl-rdf-{stem}.tsv').read_text(encoding='utf-8')
                      for stem in ('imports', 'import-chains')]
        exclusions = IMPORTS['excluded_tasks'](imports, joint)
        comparisons = IMPORTS['validated_rows'](exclusions, *tables)

    mapped = FORWARD['validated_rows'](census, imports, forward) if forward is not None else {}
    left = index(combined['rules']['units'])
    right = index(combined['joint']['units'])
    missing = index(combined['rdfMissingModels'])
    exact = index(dict(zip(PLAIN['HEADER'].split('\t'), line.split('\t')))
                  for line in plain.splitlines()[1:])
    rows = []
    for iri, case in census['cases'].items():
        if (SLICE in case['slices']) != ('RL' in case['profile']):
            raise ValueError(f'RL slice disagrees with all.rdf for {iri}')
        if SLICE not in case['slices']:
            continue
        info = eligibility[iri]
        if info['rdfBased'] not in ('positive', 'negative'):
            raise ValueError(f'Unresolved RDF-BASED applicability for {iri}')
        for task in case['units']:
            key = iri, task
            row = dict(id=case['id'], iri=iri, type=task, status=info['status'],
                       rdfBased=info['rdfBased'], approvedSample=info['rlSample'],
                       reader='excluded', outcome='excluded', source='', missingModel='',
                       ruleEvidence='', jointEvidence='', exactEvidence='')
            rows.append(row)
            if info['rdfBased'] == 'negative':
                if key in left or key in right or key in exact:
                    raise ValueError(f'Evidence on excluded RDF-BASED task {key}')
                continue
            one, two, three = left[key], right[key], exact.get(key, {})
            reader = ('no normative RDF/XML' if 'RDFXML' not in case['normativeSyntax']
                      else 'import context' if iri in imports else 'eligible')
            for u in (one, two):
                reason = u['evidence'] if u['evidence'] in ('no normative RDF/XML', 'import context') else 'eligible'
                if reason != reader:
                    raise ValueError(f'Wrong reader eligibility for {key}')
            row.update(reader=reader, ruleEvidence=one['evidence'], jointEvidence=two['evidence'],
                       exactEvidence=three.get('evidence', ''))
            sources = [source for source, u, label in (
                ('rule', one, 'correct'), ('joint', two, 'joint'), ('exact', three, 'exact'))
                if u.get('outcome') == label]
            if two['outcome'] == 'disagreement':
                row.update(outcome='disagreement', source='joint')
            elif key in missing:
                row.update(outcome='unpaired', source='+'.join(sources), missingModel=missing[key]['role'])
            elif sources:
                row.update(outcome='match', source='+'.join(sources))
            else:
                row.update(outcome='unknown')
            if key in comparisons and comparisons[key][mode] != 'unknown':
                if reader != 'import context' or row['outcome'] != 'unknown':
                    raise ValueError(f'Import evidence overlaps single-document evidence for {key}')
                verdict = comparisons[key][mode]
                row.update(outcome='match' if verdict == IMPORTS['EXPECTED'][task] else 'disagreement',
                           source=f'import:{mode}')
            if key in mapped and mapped[key]['outcome'] == 'inconsistent':
                if reader != 'no normative RDF/XML' or row['outcome'] != 'unknown':
                    raise ValueError(f'Forward mapping overlaps earlier evidence for {key}')
                proof = mapped[key]
                verdict = FORWARD['verdict'](proof, prefix_mode, omit_forward_facets=omit_forward_facets)
                if verdict != 'unknown':
                    suffix = ':facets' if proof['evidence'] == FORWARD['FACETS'] else ''
                    row.update(outcome=verdict, source=f"forward:{proof['prefix']}{suffix}")
    keys = {(u['iri'], u['type']) for u in rows}
    if len(keys) != len(rows) or len(keys) != census['catalogues'][SLICE]['units']:
        raise ValueError('RL task inventory mismatch')
    return sorted(rows, key=lambda u: (u['id'], u['type']))


def score(rows):
    counts = Counter(u['outcome'] for u in rows)
    model = [u for u in rows if u['rdfBased'] == 'positive' and u['type'] in MODEL_TASKS]
    return dict(tasks=len(rows), applicable=len(rows) - counts['excluded'], excluded=counts['excluded'],
                eligible=sum(u['reader'] == 'eligible' for u in rows), matches=counts['match'],
                exactOnly=sum(u['source'] == 'exact' for u in rows), disagreements=counts['disagreement'],
                unknown=counts['unknown'], unpaired=counts['unpaired'], modelTasks=len(model),
                jointlyModelled=sum(u['outcome'] == 'match' and
                                    (u['source'] == 'joint' or u['source'].startswith('import:')) for u in model))


def forward_score(rows):
    used = [u for u in rows if u['source'].startswith('forward:')]
    return dict(proved=len(used), strictPrefixes=sum(u['source'].startswith('forward:strict') for u in used),
                facetCounted=sum(u['source'].endswith(':facets') for u in used),
                disagreements=sum(u['outcome'] == 'disagreement' for u in used))


def probe_lines(census, fields, rows):
    """The summary must describe one full, all-matching closure run."""
    cases = [c for c in census['cases'].values() if SLICE in c['slices']]
    units, n = len(rows), len(cases)
    kinds = Counter(u['type'] for u in rows)
    statuses = Counter(u['status'] for u in rows)
    types = CATALOGUE['TYPES'].values()
    identification = CATALOGUE['IDENTIFICATION']
    sample = score([u for u in rows if u['approvedSample']])

    def passed(label, total):
        return f'{label}: {total} pass, 0 fail, 0 skip, 0 unsupported (out of {total})'

    yield f'{SLICE}: {n} test cases'
    for field, count in fields.items():
        yield f'    {field}: {count} of {n}'
    yield f'    {identification}: {sum(identification in c["type"] for c in cases)} of {n}'
    for task in types:
        yield f'    {task}: {kinds[task]} of {n}'
        yield passed(f'{SLICE} {task}', kinds[task])
    dl = sum(len(c['units']) for c in cases if 'DL' in c['species'])
    full = sum(len(c['units']) for c in cases if 'DL' not in c['species'] and 'FULL' in c['species'])
    for name in (SLICE, 'TOTAL'):
        tag = f'{name} [rl-closure]'
        yield passed(name, units)
        for status in (*APPLICABILITY['STATUS'], 'other', 'conflict', 'unrecognised'):
            yield passed(f'BY-STATUS {tag} {status}', statuses[status])
        yield passed(f'BY-SPECIES {tag} DL', dl)
        yield passed(f'BY-SPECIES {tag} FULL-only', full)
        if dl + full < units:
            yield passed(f'BY-SPECIES {tag} none', units - dl - full)
        for profile in ('RL', 'not-RL', 'missing', 'conflict'):
            yield passed(f'BY-PROFILE {tag} {profile}', units if profile == 'RL' else 0)
        yield passed(f'IN-SCOPE {tag} status Approved, case annotated test:profile RL, semantics RDF-BASED',
                     sample['tasks'])
    yield f'FAILING-UNITS {SLICE} [rl-closure]: 0 (out of {units})'
    yield (f"IN-SCOPE EVIDENCE [rl-closure]: {sample['modelTasks']} consistency or negative matches "
           'without a required model')


def check_probe(census, fields, rows, log):
    expected = Counter(probe_lines(census, fields, rows))
    headers = [r'OWL 2 \(2012\) operation reasoning, corpus .+',
               r'regime: extended RL closure with comprehension, closure fuel [0-9]+, cap [0-9]+ ms',
               'conclusion matching: single blank-node mapping',
               'engine self-check: cax-sco fires = true, unrelated triple absent = true']
    diagnostics = {}
    for line in log.splitlines():
        if not line.strip() or line.startswith(('SCOPE [rl-closure]: ', 'Experimental scores include ',
                                                'Use --checked-direct ')):
            continue
        header = next((s for s in headers if re.fullmatch(s, line)), None)
        if header:
            headers.remove(header)
        elif line.startswith('HARNESS-DIAG-OWL '):
            name, _, raw = line.removeprefix('HARNESS-DIAG-OWL ').partition(': ')
            if name in diagnostics or name not in (SLICE, 'TOTAL'):
                raise ValueError(f'Unexpected or duplicate diagnostic {line}')
            data = diagnostics[name] = {}
            for field in raw.split():
                k, _, value = field.partition('=')
                if k in data or not re.fullmatch('[0-9]+', value):
                    raise ValueError(f'Malformed diagnostic {line}')
                data[k] = int(value)
        elif expected[line]:
            expected[line] -= 1
        else:
            raise ValueError(f'Unexpected or duplicate probe line {line}')
    if headers or +expected:
        raise ValueError(f'Missing probe records {headers} {list(+expected)}')
    total = diagnostics.get('TOTAL', {})
    fixture = diagnostics.get(SLICE, {})
    if fixture.pop('wall_ms', None) is None or total != fixture:
        raise ValueError('Inconsistent or missing RL probe diagnostics')
    zeros = ('cap_hits', 'parse_failures', 'refuter_passes', 'refuter_flips_to_fail',
             'pe_no_negation_goal', 'pe_refuter_budget', 'pe_countermodel', 'ne_refuter_checked')
    required = dict.fromkeys(zeros, 0)
    required.update(cases=census['catalogues'][SLICE]['cases'], units=len(rows),
                    clashes=sum(u['type'] == 'InconsistencyTest' for u in rows))
    if (total.keys() != required.keys() | {'closure_rounds', 'triples_parsed'} or
            any(total[k] != value for k, value in required.items()) or
            not total['closure_rounds'] or not total['triples_parsed']):
        raise ValueError(f'Invalid RL probe diagnostics {total}')


def write_tsv(rows, stream):
    writer = csv.DictWriter(stream, fieldnames=COLUMNS, delimiter='\t', lineterminator='\n')
    writer.writeheader()
    for row in rows:
        writer.writerow(dict(row, approvedSample=str(row['approvedSample']).lower()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--plain-table', type=Path, default=PLAIN['PLAIN'])
    parser.add_argument('--rdf-rule-table', type=Path, default=PLAIN['RULES'])
    parser.add_argument('--rdf-joint-table', type=Path, default=PLAIN['JOINT'])
    parser.add_argument('--import-mode', choices=('single', *IMPORTS['MODES']), default='single',
                        help='Single documents, roots only, all supplied graphs or the reachable selection')
    parser.add_argument('--forward', type=Path, nargs='?', const=FORWARD['TABLE'], metavar='TABLE',
                        help='Include mapped Functional Syntax evidence')
    parser.add_argument('--prefix-mode', choices=FORWARD['PREFIX_MODES'],
                        help='Prefix policy for --forward (default strict)')
    parser.add_argument('--omit-forward-facets', action='store_true',
                        help='Withhold forward proofs relying on the printed Table 5.7')
    parser.add_argument('--probe-log', type=Path,
                        help='Single native closure run on profile-RL.rdf (- for stdin)')
    parser.add_argument('--tsv', type=Path, nargs='?', const=Path('-'),
                        help='Write task evidence to a file, or to stdout when no file is given')
    parser.add_argument('--json', action='store_true')
    parser.add_argument('--strict', action='store_true', help='Require a paired match for every applicable task')
    args = parser.parse_args()
    if args.prefix_mode and not args.forward:
        parser.error('--prefix-mode requires --forward')
    if args.omit_forward_facets and not args.forward:
        parser.error('--omit-forward-facets requires --forward')
    if args.tsv == Path('-') and args.json:
        parser.error('Use a TSV file path with --json')
    try:
        census, imports, eligibility, fields = inventory()
        rows = evidence(census, imports, eligibility, *(p.read_text(encoding='utf-8') for p in
                        (args.rdf_rule_table, args.rdf_joint_table, args.plain_table)), mode=args.import_mode,
                        forward=args.forward.read_text(encoding='utf-8') if args.forward else None,
                        prefix_mode=args.prefix_mode or 'strict', omit_forward_facets=args.omit_forward_facets)
        if args.probe_log:
            log = sys.stdin.read() if args.probe_log == Path('-') else args.probe_log.read_text(encoding='utf-8')
            check_probe(census, fields, rows, log)
        if args.tsv == Path('-'):
            write_tsv(rows, sys.stdout)
        elif args.tsv:
            with args.tsv.open('w', encoding='utf-8', newline='') as stream:
                write_tsv(rows, stream)
    except (ET.ParseError, OSError, ValueError, KeyError) as exc:
        print(f'ERROR  {exc}', file=sys.stderr)
        return 1
    approved = [u for u in rows if u['status'] == 'Approved']
    report = dict(cases=census['catalogues'][SLICE]['cases'], taskCases=len({u['iri'] for u in rows}),
                  probeChecked=bool(args.probe_log), importMode=args.import_mode,
                  all=score(rows), approved=score(approved))
    if args.forward:
        report['forward'] = dict(prefixMode=args.prefix_mode or 'strict', omitForwardFacets=args.omit_forward_facets,
                                 all=forward_score(rows),
                                 approved=forward_score(approved))
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    elif args.tsv != Path('-'):
        print(f"OWL 2 RL-labelled fixtures  {report['cases']} cases, {len(rows)} reasoning tasks "
              f"across {report['taskCases']} cases, import mode {args.import_mode}")
        for name in ('all', 'approved'):
            s = report[name]
            print(f"{name}  {s['applicable']} RDF-Based applicable, {s['excluded']} excluded, "
                  f"{s['eligible']} reader-eligible, {s['matches']} matches ({s['exactOnly']} exact only), "
                  f"{s['disagreements']} disagreements, {s['unknown']} unknown, {s['unpaired']} unpaired")
            if args.forward:
                extra = report['forward'][name]
                policy = 'withheld' if args.omit_forward_facets else 'enabled'
                print(f"  Forward proofs counted in {report['forward']['prefixMode']} mode  "
                      f"{extra['proved']} ({extra['strictPrefixes']} with strict prefixes, "
                      f"{extra['disagreements']} disagreements). "
                      f"Table 5.7 {policy}, {extra['facetCounted']} counted")
        a = report['approved']
        print(f"Approved RDF-Based consistency and negative tasks  {a['modelTasks']}, "
              f"{a['jointlyModelled']} independently modelled")
        if args.probe_log:
            print(f"Native RL closure  {len(rows)} fixture matches, {a['modelTasks']} in-sample "
                  "matches without a required model. No native match adds independent evidence.")
    return int(args.strict and report['all']['matches'] != report['all']['applicable'])


if __name__ == '__main__':
    sys.exit(main())
