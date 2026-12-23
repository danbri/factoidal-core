#!/usr/bin/env python3
"""Check a Direct DL witness log against the audited family results.

Use --log PATH or --log - for standard input. The default checks the
reporting protocol, including the published singleton model for 909.
The regression gate also sets minimum total and Approved match counts.
--strict requires every catalogue answer to match. Lean verifies the
proofs. This audit checks labels, task selection and evidence metadata.
With --input-log a separate result compares Table 5 readings on the
parsed RDF/XML graphs, retaining the default score and strict condition.
"""
import argparse
import csv
import json
import runpy
import sys
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path

FAMILY = runpy.run_path(str(Path(__file__).with_name('owl-family-audit.py')))
CATALOGUE = FAMILY['CATALOGUE']
DEFAULT = FAMILY['DEFAULT']
PREFIX = 'L4Factoidal.OWL.'
# Pin the reviewed client separately from any normative restrictions.
CONFIG = dict(edition='2012', language='DL', semantics='DIRECT', syntax='RDFXML',
              support='partial', xmlLiteralMode='RDFXML-2004', maxAxioms=512, maxBits=6, maxAssignments=256,
              maxPairs=12, maxProposalSteps=128, maxProposalTerms=16384,
              maxDepth=6, maxChainLength=64, objectSizes=[1, 2, 3, 4],
              witnessTransfer=dict(rounds=2, maxLabels=24, maxAxioms=96),
              inverseTransfer=dict(maxDepth=3, maxLabels=24, maxAxioms=96, maxRoots=8, maxExistentials=4),
              finiteInclusion=dict(maxDepth=4, maxAxioms=128, maxOperands=8),
              fillerProposal=dict(maxObjects=24, maxTerms=256, maxAxioms=512),
              edgeProposal=dict(maxObjects=24, maxFrames=6, maxSteps=512,
                                maxTerms=16384, maxAxioms=512),
              membership=dict(maxRounds=8, maxIndividuals=64),
              booleanClass=dict(maxDepth=8, maxAxioms=128, maxOccurrences=128, maxAtoms=11))
MODEL = PREFIX + 'Finite.model'
COUNTERMODEL = PREFIX + 'Finite.countermodel'
XML_CLASH = PREFIX + 'XmlLiteralCheck.check'
FILLER_MODEL = PREFIX + 'Finite.FillerProposal.model'
EDGE_MODEL = PREFIX + 'Finite.EdgeProposal.model'
EDGE_COUNTERMODEL = PREFIX + 'Finite.EdgeProposal.countermodel'
CONSISTENCY = ('ConsistencyTest', 'InconsistencyTest')
ENTAILMENT = ('PositiveEntailmentTest', 'NegativeEntailmentTest')
# The answer is determined by the certificate, independently of the label.
EVIDENCE = {
    FILLER_MODEL: (CONSISTENCY, True),
    XML_CLASH: (CONSISTENCY, False),
    PREFIX + 'ProductCardinalityCheck.consistent': (CONSISTENCY, True),
    PREFIX + 'FiniteInclusionClash.checkEntails': (ENTAILMENT, True),
    PREFIX + 'InverseTransferClash.check': (CONSISTENCY, False),
    PREFIX + 'WitnessTransferCheck.check': (CONSISTENCY, False),
    PREFIX + 'DisjointFillersCheck.check': (CONSISTENCY, False),
    PREFIX + 'ComplementCoverCheck.check': (CONSISTENCY, False),
    PREFIX + 'DomainBoundCheck.check': (CONSISTENCY, False),
    PREFIX + 'FiniteInclusionClash.check': (CONSISTENCY, False),
    PREFIX + 'ProductCardinalityCheck.inconsistent': (CONSISTENCY, False),
    EDGE_MODEL: (CONSISTENCY, True),
    EDGE_COUNTERMODEL: (ENTAILMENT, False),
    MODEL: (CONSISTENCY, True),
    COUNTERMODEL: (ENTAILMENT, False),
    PREFIX + 'SharedSuccessorClash.check': (CONSISTENCY, False),
    PREFIX + 'UnionClash.check': (CONSISTENCY, False),
    PREFIX + 'NominalClauseClash.check': (CONSISTENCY, False),
    PREFIX + 'ImpliedClash.check': (CONSISTENCY, False),
    PREFIX + 'MembershipCheck.check': (ENTAILMENT, True),
    PREFIX + 'ChainAssertionCheck.check': (ENTAILMENT, True),
    PREFIX + 'DifferentCheck.check': (ENTAILMENT, True),
    PREFIX + 'RangeCheck.check': (ENTAILMENT, True),
    PREFIX + 'DisjointBoundsCheck.check': (ENTAILMENT, True),
    PREFIX + 'DisjointBoundsWitness.check': (ENTAILMENT, False),
    PREFIX + 'NominalRelationCheck.check': (ENTAILMENT, True),
    PREFIX + 'FunctionalEquivalenceCheck.check': (ENTAILMENT, True),
    PREFIX + 'BooleanClassCheck.check': (ENTAILMENT, True),
    PREFIX + 'CardinalBoundsCheck.check': (ENTAILMENT, True),
    PREFIX + 'SuccessorPathCheck.check': (ENTAILMENT, True),
    PREFIX + 'SuccessorCheck.check': (ENTAILMENT, True),
    PREFIX + 'EdgeClash.check': (CONSISTENCY, False),
    PREFIX + 'ObjectBoundClash.check': (CONSISTENCY, False),
    PREFIX + 'SelfClash.check': (CONSISTENCY, False),
}
# See docs/20261214-owl-direct-909.md. Never change the expected polarity.
DISPUTED = ('http://owl.semanticweb.org/id/TestCase-3AWebOnt-2Ddescription-2Dlogic-2D909',
            'InconsistencyTest')


def _object_count(evidence, size):
    if evidence == FILLER_MODEL:
        if type(size) is not int or not 1 <= size <= CONFIG['fillerProposal']['maxObjects']:
            raise ValueError('Object count outside the reported filler proposal search')
    elif evidence in (EDGE_MODEL, EDGE_COUNTERMODEL):
        if type(size) is not int or not 1 <= size <= CONFIG['edgeProposal']['maxObjects']:
            raise ValueError('Object count outside the reported edge proposal search')
    elif evidence in (MODEL, COUNTERMODEL):
        if type(size) is not int or size not in CONFIG['objectSizes']:
            raise ValueError('Object count outside the reported search')
    elif size is not None:
        raise ValueError('Unexpected object count')


def _unit(row, raw, prior):
    if row.keys() != raw.keys() | {'objects'}:
        raise ValueError('Invalid witness fields')
    for k in ('iri', 'type', 'id', 'status', 'expected', 'mapped'):
        if type(row[k]) is not type(raw[k]) or row[k] != raw[k]:
            raise ValueError(f'Changed family {k}')
    evidence, size = row['evidence'], row['objects']
    _object_count(evidence, size)
    if raw['answer'] is not None or not raw['mapped'] or row['answer'] is None:
        if row['answer'] is not raw['answer'] or evidence != raw['evidence']:
            raise ValueError('Changed family answer or evidence')
        return dict(prior, objects=None)
    if not isinstance(evidence, str) or evidence not in EVIDENCE:
        raise ValueError('Unrecognised witness evidence')
    tasks, answer = EVIDENCE[evidence]
    if row['type'] not in tasks or row['answer'] is not answer:
        raise ValueError('Evidence disagrees with task or answer')
    outcome = 'correct' if answer is row['expected'] else 'wrong'
    required = 'rdf-2004-xml-injective' if evidence == XML_CLASH else 'arbitrary'
    return dict(row, outcome=outcome, evidence=evidence.removeprefix(PREFIX), requiredMap=required)


def _summary(suffix, score):
    return (f'WITNESS DIRECT DL{suffix}: ' +
            '{correct} correct, {wrong} wrong, {unknown} unknown, {error} error '
            '(out of {total})').format(**score)


def reconcile_witness(census, log_text, directory=DEFAULT, strict=False, input_log=None):
    prior = FAMILY['reconcile_family'](census, log_text, directory)
    errors = list(prior['errors'])
    expected = {(u['iri'], u['type']): u for u in prior['units']}
    if len(expected) != 411:
        errors.append(f'Expected all 411 family Direct tasks, got {len(expected)}')

    # Family JSON uses short labels. Read the full evidence names from
    # the same validated stream before comparing old and new answers.
    previous, direct, scores, configs = {}, {}, [], []
    streams = {'FAMILY-DIRECT': previous, 'WITNESS-DIRECT': direct}
    for n, raw in enumerate(log_text.splitlines(), 1):
        line = raw.strip()
        if line.startswith('WITNESS DIRECT'):
            scores.append(line)
        elif line.startswith(('FAMILY-DIRECT', 'WITNESS')):
            marker, _, payload = line.partition(' ')
            try:
                row = json.loads(payload, object_pairs_hook=CATALOGUE['_unique_fields'])
                if marker == 'WITNESS-CONFIG':
                    configs.append(row)
                    continue
                if marker not in streams:
                    raise ValueError('Unexpected stream')
                if not isinstance(row, dict):
                    raise ValueError('Expected a JSON object')
                key = row.get('iri'), row.get('type')
                seen = streams[marker]
                if not all(isinstance(k, str) for k in key) or key not in expected or key in seen:
                    raise ValueError(f'Unexpected or duplicate key {key}')
                seen[key] = row
            except ValueError as exc:
                errors.append(f'{marker} line {n}: {exc}')
    # Canonical JSON also distinguishes integers from Booleans and floats.
    if json.dumps(configs, sort_keys=True) != json.dumps([CONFIG], sort_keys=True):
        errors.append('Missing, duplicate or unexpected witness configuration')
    for marker, rows in streams.items():
        for key in sorted(expected.keys() - rows.keys()):
            errors.append(f'Missing {marker} {key}')

    units, gains, disagreements = [], [], []
    for key, old in expected.items():
        if key not in previous or key not in direct:
            continue
        try:
            unit = _unit(direct[key], previous[key], old)
        except ValueError as exc:
            errors.append(f'WITNESS-DIRECT {key}: {exc}')
            continue
        units.append(unit)
        if unit['outcome'] == 'correct' and old['outcome'] == 'unknown':
            gains.append(unit)
        if unit['outcome'] == 'wrong':
            disagreements.append(unit)
            if key != DISPUTED:
                errors.append(f'Unexpected witness disagreement for {key}')
        if key == DISPUTED and (direct[key]['evidence'] != MODEL or unit['objects'] != 1):
            errors.append('Expected the singleton model for WebOnt-description-logic-909')

    total = CATALOGUE['_direct_score'](units)
    approved = CATALOGUE['_direct_score'](u for u in units if u['status'] == 'Approved')
    if sorted(scores) != sorted([_summary('', total), _summary(' Approved', approved)]):
        errors.append('Witness scores differ from per-task rows')
    if strict and total['correct'] != 411:
        errors.append('Strict witness audit requires all 411 correct answers')
    # The same DL case may have several profile labels. These groups
    # describe the selected tasks, independently of profile recognition.
    def score_where(test):
        return CATALOGUE['_direct_score'](u for u in units if test(u))
    task_scores = {task: score_where(lambda u: u['type'] == task)
                   for task in CONSISTENCY + ENTAILMENT}
    labels = {name: score_where(lambda u: name in census['cases'][u['iri']]['profile'])
              for name in CATALOGUE['PROFILES']}
    unresolved = Counter('reasoning' if u['mapped'] else 'input' for u in units
                         if u['outcome'] == 'unknown')
    by_map = Counter(u['requiredMap'] for u in units if u['outcome'] == 'correct')
    report = dict(config=configs[0] if len(configs) == 1 else None,
                units=units, mapped=sum(u['mapped'] for u in units), all=total, approved=approved,
                mappedScore=score_where(lambda u: u['mapped']),
                mappedApproved=score_where(lambda u: u['mapped'] and u['status'] == 'Approved'),
                byTask=task_scores, byProfileLabel=labels, unknownByStage=dict(unresolved),
                correctByRequiredMap=dict(by_map), gains=gains, disagreements=disagreements,
                errors=errors)
    if input_log is not None and not errors:
        lines = list(input_log)
        report['inputFindings'] = reconcile_inputs(report, lines, prior['documents'])
        report['listReading'] = reconcile_list_reading(report, lines)
        report['table5Alternative'] = reconcile_table5(report, lines, prior['documents'])
    return report


# The dated table is a regression record. It never supplies answers
# or expected polarities to the verifier or to catalogue reconciliation.
COLUMNS = ('id', 'type', 'status', 'expected', 'answer', 'outcome', 'mapped',
           'evidence', 'objects', 'requiredMap', 'iri')


def write_table(report, out, columns=COLUMNS):
    table = csv.DictWriter(out, fieldnames=columns, delimiter='\t', lineterminator='\n')
    table.writeheader()
    for row in sorted(report['units'], key=lambda u: (u['id'], u['iri'], u['type'])):
        table.writerow({k: row[k] for k in columns})


def preserve(report, stream):
    table = csv.DictReader(stream, delimiter='\t')
    if table.fieldnames != list(COLUMNS):
        raise ValueError('Unexpected review table columns')
    remaining = {(u['iri'], u['type']): u for u in report['units']}
    for old in table:
        key = old['iri'], old['type']
        now = remaining.pop(key, None)
        if now is None or None in old or None in old.values():
            raise ValueError(f'Unexpected or duplicate review row {key}')
        if any(str(now[k]) != old[k] for k in ('id', 'status', 'expected')):
            raise ValueError(f'Different task metadata in review row {key}')
        if old['outcome'] not in ('correct', 'wrong', 'unknown', 'error'):
            raise ValueError(f'Invalid outcome in review row {key}')
        if old['outcome'] == 'correct':
            if now['outcome'] != 'correct':
                report['errors'].append(f'Lost reviewed match for {key}')
            elif old['requiredMap'] == 'arbitrary' and now['requiredMap'] != 'arbitrary':
                report['errors'].append(f'New datatype assumption for {key}')
    if remaining:
        raise ValueError(f'Missing {len(remaining)} review rows')


# This stream is observational. It can explain unavailable input but
# cannot supply an answer or change the score of a reasoning task.
INPUT_REASONS = frozenset(('syntax', 'missingHeader', 'ambiguousHeader', 'importHeader',
                           'assignment', 'blankNode', 'listNoSequence', 'list',
                           'classAssignment', 'anonymousPropertyType'))


def _roles(unit):
    if unit['evidence'] == 'no normative RDF/XML':
        return ()
    goal = {'PositiveEntailmentTest': 'conclusion', 'NegativeEntailmentTest': 'nonConclusion'}
    task = unit['type']
    return ('premise', goal[task]) if task in goal else ('premise',)


def reconcile_inputs(report, lines, documents):
    # Both documents of an entailment test can fail. Check each role
    # separately, even when the family score names only the first one.
    docs = {(d['iri'], d['role']): d for d in documents}
    missing = {}
    for u in report['units']:
        if u['mapped'] or u['evidence'] == 'no normative RDF/XML':
            continue
        if u['answer'] is not None or u['outcome'] != 'unknown':
            raise ValueError('Unavailable input received a reasoning result')
        unavailable = [docs[u['iri'], role] for role in _roles(u) if docs[u['iri'], role]['reason'] is not None]
        if not unavailable:
            raise ValueError(f"No unavailable document for {u['id']}")
        for d in unavailable:
            missing[u['iri'], u['type'], d['role']] = (u['id'], d['route'] == 'syntax')

    findings = []
    for line in lines:
        if not line.startswith('UNMAPPED-INPUT '):
            continue
        row = json.loads(line.partition(' ')[2], object_pairs_hook=CATALOGUE['_unique_fields'])
        if (not isinstance(row, dict) or row.keys() != {'iri', 'id', 'type', 'role', 'reason'}
                or not all(isinstance(s, str) for s in row.values())
                or row['reason'] not in INPUT_REASONS):
            raise ValueError('Malformed input diagnostic')
        key = row['iri'], row['type'], row['role']
        if missing.pop(key, None) != (row['id'], row['reason'] == 'syntax'):
            raise ValueError(f'Unexpected, duplicate or mismatched input diagnostic for {key}')
        findings.append(row)
    if missing:
        raise ValueError(f'Missing input diagnostics for {sorted(missing)}')
    return findings


def reconcile_list_reading(report, lines):
    """Audit the alternative reading separately. Never mutate the witness scores."""
    def records(tag):
        return [json.loads(line.partition(' ')[2], object_pairs_hook=CATALOGUE['_unique_fields'])
                for line in lines if line.startswith(tag + ' ')]

    # Compare full task-role keys with the independently audited obstruction.
    # Other list failures (including a broken tail) have a different reason.
    blocked = [row for row in report['inputFindings'] if row['reason'] == 'list']
    expected = [{k: v for k, v in row.items() if k != 'reason'} for row in blocked]
    reviews = records('TABLE5-REVIEW')
    if len(expected) != 2 or len(reviews) != 2 or any(row not in reviews for row in expected):
        raise ValueError('Table 5 exceptions differ from the two list-type obstruction rows')
    iri, name = expected[0]['iri'], expected[0]['id']
    tasks = {'PositiveEntailmentTest', 'ConsistencyTest'}
    if ({r['type'] for r in expected} != tasks or
            any((r['iri'], r['id'], r['role']) != (iri, name, 'premise') for r in expected)):
        raise ValueError('Expected a single shared premise for the Table 5 comparison')
    units = [u for u in report['units'] if u['iri'] == iri and u['type'] in tasks]
    if len(units) != 2 or any(u['expected'] is not True or u['status'] != 'Approved' or
                              u['mapped'] or u['answer'] is not None for u in units):
        raise ValueError('Alternative must concern two unavailable Approved positive answers')
    result = dict(table5First='anyObject', excludedIriOrBlank=True, jointMapScope=True, dlSourceAndClosure=True,
                  consistency=True, positiveEntailment=True, standaloneScored=False)
    pair = dict(iri=iri, id=name, reversedAndRepeatedInputsAgree=True, result=result)
    if json.dumps(records('LIST-READING'), sort_keys=True) != json.dumps([pair], sort_keys=True):
        raise ValueError('Missing, duplicate or mismatched original-graph list reading')
    return pair


def reconcile_table5(report, lines, documents):
    """Compare the two readings on the same retrievals as FAMILY-UNIT.

    The family audit already checks routes and import keys. A premise
    shared by several tasks needs just one family check. Both roles of
    each entailment task must be covered before transferring an answer.
    """
    docs = {(d['iri'], d['role']): d for d in documents}
    uses = Counter((u['iri'], role) for u in report['units'] for role in _roles(u))
    pair = report['listReading']
    exception = (pair['iri'], 'premise')
    families = {}
    for line in lines:
        if not line.startswith('TABLE5-FAMILY'):
            continue
        tag, _, payload = line.partition(' ')
        row = json.loads(payload, object_pairs_hook=CATALOGUE['_unique_fields'])
        if (tag != 'TABLE5-FAMILY' or not isinstance(row, dict)
                or row.keys() != {'iri', 'id', 'role', 'route', 'agreement'}
                or not all(isinstance(row[k], str) for k in ('iri', 'id', 'role', 'route'))
                or type(row['agreement']) is not bool):
            raise ValueError('Malformed Table 5 family')
        key = row['iri'], row['role']
        if key in families or key not in uses or key not in docs:
            raise ValueError(f'Unexpected or duplicate Table 5 family {key}')
        d = docs[key]
        if row['id'] != d['id'] or row['route'] != d['route']:
            raise ValueError(f'Table 5 family differs from mapping for {key}')
        if row['agreement'] != (d['route'] != 'syntax' and key != exception):
            raise ValueError(f'Unexpected Table 5 agreement for {key}')
        families[key] = row
    if uses.keys() != families.keys():
        raise ValueError(f'Missing Table 5 families for {sorted(uses.keys() - families.keys())}')

    # The validated LIST-READING supplies its own two answers and datatype
    # assumptions. The default refusal cannot serve as their evidence.
    checks = {'ConsistencyTest': 'consistency', 'PositiveEntailmentTest': 'positiveEntailment'}
    units = []
    for u in report['units']:
        keys = [(u['iri'], role) for role in _roles(u)]
        alt = dict(u, table5First=pair['result']['table5First'])
        if not keys:
            alt['source'] = 'noNormativeRdfXml'
        elif exception in keys:
            if (u['type'] not in checks or any(docs[k]['route'] != 'standalone' or docs[k]['wrappers']
                                              for k in keys)
                    or any((docs[k]['reason'] is not None) != (k == exception) for k in keys)):
                raise ValueError('Table 5 check requires the standalone pair with only its premise blocked')
            field = checks[u['type']]
            answer = pair['result'][field]
            alt.update(source='listReading', evidence='LIST-READING.' + field, mapped=True,
                       answer=answer, outcome='correct' if answer is u['expected'] else 'wrong',
                       objects=None, requiredMap='joint')
        elif not u['mapped']:
            # Agreement can also mean failure under both mappings.
            alt['source'] = 'unmapped'
        elif all(families[k]['agreement'] for k in keys):
            alt['source'] = 'agreement'
        else:
            raise ValueError(f"Missing agreement for a mapped task {u['iri']} {u['type']}")
        units.append(alt)

    summary = CATALOGUE['_direct_score']
    normative = [u for u in units if u['source'] != 'noNormativeRdfXml']
    return dict(table5First=pair['result']['table5First'], units=units,
                roleUses=sum(uses.values()), families=len(families),
                roles=Counter(d['role'] for d in families.values()),
                routes=Counter(d['route'] for d in families.values()),
                agreements=sum(d['agreement'] for d in families.values()),
                sources=Counter(u['source'] for u in units),
                all=summary(units), approved=summary(u for u in units if u['status'] == 'Approved'),
                normative=summary(normative),
                normativeApproved=summary(u for u in normative if u['status'] == 'Approved'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log', type=argparse.FileType('r', encoding='utf-8'), required=True)
    parser.add_argument('--input-log', type=argparse.FileType('r', encoding='utf-8'),
                        help='require input diagnostics and a Table 5 comparison for every normative RDF/XML role')
    parser.add_argument('--strict', action='store_true')
    parser.add_argument('--min-correct', type=int, default=0, help='minimum matches over all tasks')
    parser.add_argument('--min-approved', type=int, default=0, help='minimum matches on Approved tasks')
    parser.add_argument('--preserve', type=argparse.FileType('r', encoding='utf-8'),
                        help='keep each previous match from a reviewed TSV file')
    fmt = parser.add_mutually_exclusive_group()
    fmt.add_argument('--json', action='store_true')
    fmt.add_argument('--tsv', action='store_true', help='write one row per task after validation')
    fmt.add_argument('--table5-tsv', action='store_true',
                     help='write the alternative anyObject reading separately (requires --input-log)')
    args = parser.parse_args()
    if args.table5_tsv and args.input_log is None:
        parser.error('--table5-tsv requires --input-log')
    try:
        report = reconcile_witness(CATALOGUE['audit'](DEFAULT), args.log.read(), strict=args.strict,
                                   input_log=args.input_log)
        if args.preserve and not report['errors']:
            preserve(report, args.preserve)
    except (ET.ParseError, OSError, KeyError, ValueError, csv.Error) as exc:
        report = {'errors': [str(exc)]}
    if 'units' in report:
        for group, floor in [('all', args.min_correct), ('approved', args.min_approved)]:
            correct = report[group]['correct']
            if correct < floor:
                report['errors'].append(f'{group} matches below regression minimum ({correct} < {floor})')
    if args.json:
        print(json.dumps(report, sort_keys=True, indent=2))
    else:
        if args.tsv or args.table5_tsv:
            if not report['errors']:
                if args.table5_tsv:
                    write_table(report['table5Alternative'], sys.stdout, COLUMNS + ('table5First', 'source'))
                else:
                    write_table(report, sys.stdout)
        elif 'units' in report:
            print(f"Checked {len(report['units'])} witness Direct DL results against all.rdf, "
                  f"{len(report['gains'])} new matches, disagreements {len(report['disagreements'])}")
            for key, name in [('all', 'All'), ('mappedScore', 'Mapped'),
                              ('mappedApproved', 'Mapped Approved')]:
                score = report[key]
                print(f"{name} Direct DL tasks: {score['correct']}/{score['total']} matches, "
                      f"{score['wrong']} disagreements, {score['unknown']} unknown, {score['error']} errors")
            if 'inputFindings' in report:
                rows = report['inputFindings']
                tasks = {(r['iri'], r['type']) for r in rows}
                counts = Counter(reason for _, _, reason in {(r['iri'], r['role'], r['reason']) for r in rows})
                print(f"Unmapped RDF/XML inputs affecting {len(tasks)} tasks by document {dict(sorted(counts.items()))}")
                alt = report['table5Alternative']
                print(f"Table 5 anyObject on parsed graphs, separate from the default scores. "
                      f"{alt['roleUses']} uses of {alt['families']} input families, "
                      f"{alt['agreements']} agreements. "
                      f"{report['listReading']['id']} has separate DL source, closure and reasoning checks.")
                for group in ('all', 'approved', 'normative', 'normativeApproved'):
                    s = alt[group]
                    print(f"Table 5 anyObject ({group})  {s['correct']}/{s['total']} matches, "
                          f"{s['wrong']} disagreements, {s['unknown']} unknown, {s['error']} errors")
            for u in report['disagreements']:
                print(f"DISAGREEMENT {u['id']} {u['type']} expected {u['expected']}, "
                      f"got {u['answer']} with {u['evidence']}")
        for error in report['errors']:
            print('ERROR  ' + error, file=sys.stderr)
    return int(bool(report['errors']))


if __name__ == '__main__':
    sys.exit(main())
