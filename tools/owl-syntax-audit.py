#!/usr/bin/env python3
"""Compare the Direct DL witness and Functional-Style Syntax experiments.

Pass the combined OwlMappingReview and OwlDirectExamples output with --log
PATH or --log - for stdin. OWL 2 Conformance §3.2.3 supplies the normative
forms. The aggregation policies here measure coverage only. They establish
neither conformance nor reader fidelity. Lean checks the axiom comparison
theorems independently of the two answer streams.

With --input-log, also count the Table 5 anyObject reading of RDF/XML
against the same Functional results. Alignment and validity reports
remain specific to the default mapping.
"""
import argparse
import csv
import json
import runpy
import sys
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path

WITNESS = runpy.run_path(str(Path(__file__).with_name('owl-witness-audit.py')))
CATALOGUE = WITNESS['CATALOGUE']
DEFAULT = WITNESS['DEFAULT']
RDF, FS = 'RDFXML', 'FUNCTIONAL'
GOALS = {'PositiveEntailmentTest': 'conclusion', 'NegativeEntailmentTest': 'nonConclusion'}
ACCEPTED = ('sameAxioms', 'sameLogical', 'sameChain', 'sameStrings')
COMPARISONS = (*ACCEPTED, 'countermodel', 'unproved', 'rdfUnavailable', 'functionalUnavailable', 'unresolvedImports')


def _roles(task):
    return ('premise', GOALS[task]) if task in GOALS else ('premise',)


def _alignments(cases, required, text):
    """required maps each paired (IRI, role) to whether a structural answer used it."""
    # reconcile_witness has already validated the mapping and family rows.
    # Use the standalone mapping for each document, not task-level availability.
    mapped, imports, seen, errors = {}, {}, {}, []
    for n, line in enumerate(text.splitlines(), 1):
        if not line.startswith(('ALIGNMENT', 'MAPPING-UNIT ', 'FAMILY-UNIT ')):
            continue
        marker, _, payload = line.partition(' ')
        try:
            row = json.loads(payload, object_pairs_hook=CATALOGUE['_unique_fields'])
            if not isinstance(row, dict):
                raise ValueError('Expected a JSON object')
            if marker in ('MAPPING-UNIT', 'FAMILY-UNIT'):
                key = row['iri'], row['role']
                if marker == 'MAPPING-UNIT':
                    mapped[key] = row['mapped'] is not None
                else:
                    imports[key] = bool(row['wrappers']) or row['route'] == 'imports'
                continue
            if marker != 'ALIGNMENT-UNIT' or row.keys() != {'iri', 'id', 'role', 'comparison'}:
                raise ValueError('Unexpected alignment stream or fields')
            if not all(isinstance(value, str) for value in row.values()):
                raise ValueError('Expected string fields')
            key = row['iri'], row['role']
            if key not in required or key in seen:
                raise ValueError(f'Unexpected or duplicate alignment {key}')
            if row['id'] != cases[key[0]]['id'] or row['comparison'] not in COMPARISONS:
                raise ValueError(f'Invalid identifier or comparison for {key}')
            seen[key] = row
        except ValueError as exc:
            errors.append(f'{marker} line {n}: {exc}')

    for key, used in sorted(required.items()):
        if key not in seen or key not in mapped or key not in imports:
            errors.append(f'Missing alignment or mapping input for {key}')
            continue
        result = seen[key]['comparison']
        if (result == 'rdfUnavailable') != (not mapped[key]):
            errors.append(f'Alignment contradicts standalone mapping for {key}')
        elif result == 'functionalUnavailable' and used:
            errors.append(f'Alignment contradicts structural evidence for {key}')
        elif result not in ('rdfUnavailable', 'functionalUnavailable'):
            # No unlinked imports occur in the paired Functional fixtures.
            if (result == 'unresolvedImports') != imports[key]:
                errors.append(f'Alignment contradicts fixture imports for {key}')
    return seen, errors


def _score(rows):
    score = CATALOGUE['_direct_score'](rows)
    score['correctByRequiredMap'] = dict(Counter(u['requiredMap'] for u in rows
                                                 if u['outcome'] == 'correct'))
    return score


def _rdf_score(rows):
    unresolved = Counter('reasoning' if r['mapped'] else 'input' for r in rows if r['outcome'] == 'unknown')
    return dict(_score(rows), unknownByStage=dict(unresolved))


def _coverage(units):
    rdf = [u['rdfXml'] for u in units if u['rdfXml']]
    fs = [u['functional'] for u in units if u['functional']]

    def aggregate(field):
        return CATALOGUE['_direct_score']({'outcome': u[field]} for u in units)

    return dict(cases=len({u['iri'] for u in units}), rdfXml=_rdf_score(rdf), functional=_score(fs),
                obligations=_score(rdf + fs), rdfFirst=_score([u['rdfXml'] or u['functional'] for u in units]),
                anyNormative=aggregate('anyNormative'), allNormative=aggregate('allNormative'))


def _summary(units, documents):
    pairs = [u for u in units if u['comparisons']]
    both = [u for u in pairs if u['allNormative'] == 'correct']
    equivalent = [u for u in pairs if all(v in ACCEPTED for v in u['comparisons'].values())]
    same = Counter(u['rdfXml']['requiredMap'] for u in both
                   if u['rdfXml']['requiredMap'] == u['functional']['requiredMap'])
    compared = Counter(d['comparison'] for d in documents)
    paired = dict(total=len(pairs), bothCorrect=len(both), sameRequiredMap=dict(same),
                  differentRequiredMap=len(both) - sum(same.values()),
                  rdfXmlOnlyCorrect=sum(u['rdfXml']['outcome'] == 'correct' for u in pairs) - len(both),
                  functionalOnlyCorrect=sum(u['functional']['outcome'] == 'correct' for u in pairs) - len(both),
                  sameAxioms=sum(all(v == 'sameAxioms' for v in u['comparisons'].values()) for u in pairs),
                  equivalent=len(equivalent),
                  arbitraryMap=sum('sameStrings' not in u['comparisons'].values() for u in equivalent),
                  stringLaws=sum('sameStrings' in u['comparisons'].values() for u in equivalent),
                  inequivalentInput=sum('countermodel' in u['comparisons'].values() for u in pairs),
                  equivalentBothCorrect=sum(u['allNormative'] == 'correct' for u in equivalent))
    by_syntax = {}
    for form in ([RDF], [FS], [FS, RDF]):
        group = [u for u in units if u['normativeSyntax'] == form]
        by_syntax[' + '.join(form)] = dict(
            cases=len({u['iri'] for u in group}), tasks=len(group),
            rdfXml=_rdf_score([u['rdfXml'] for u in group if u['rdfXml']]),
            functional=_score([u['functional'] for u in group if u['functional']]))

    return dict(_coverage(units), bySyntax=by_syntax,
                comparisons=dict(total=len(documents), **{k: compared[k] for k in COMPARISONS}),
                paired=paired)


def _index(cases, expected, rows, label):
    """Use the same independent task identities for both readings and both syntaxes."""
    indexed = {}
    for row in rows:
        key = row['iri'], row['type']
        if key not in expected or key in indexed:
            raise ValueError(f'Unexpected or duplicate {label} task {key}')
        case = cases[row['iri']]
        if (row['id'] != case['id'] or [row['status']] != (case['status'] or ['other'])
                or row['expected'] is not (row['type'] in ('ConsistencyTest', 'PositiveEntailmentTest'))):
            raise ValueError(f'Incompatible {label} label for {key}')
        indexed[key] = row
    if indexed.keys() != expected:
        raise ValueError(f'Missing {label} tasks {sorted(expected - indexed.keys())}')
    return indexed


def _readings(cases, rdf, fs, errors):
    units, disagreements = [], []
    for iri, task in sorted(rdf):
        forms = sorted(set(cases[iri]['normativeSyntax']))
        base = rdf[iri, task]  # The witness stream includes non-normative placeholders.
        r = base if RDF in forms else None
        f = fs.get((iri, task))
        outcomes = {row['outcome'] for row in (r, f) if row}
        # A disagreement remains visible even if the other form gave a match.
        if 'wrong' in outcomes and 'correct' in outcomes:
            errors.append(f'Conflicting answers for {iri} {task}')
        for syntax, row in ((RDF, r), (FS, f)):
            if row and row['outcome'] == 'wrong':
                disagreements.append(dict(row, syntax=syntax))
        fallback = 'wrong' if 'wrong' in outcomes else 'unknown'
        units.append(dict(iri=iri, id=base['id'], type=task, status=base['status'],
                          expected=base['expected'], normativeSyntax=forms, rdfXml=r, functional=f,
                          anyNormative='correct' if 'correct' in outcomes else fallback,
                          allNormative='correct' if outcomes == {'correct'} else fallback))
    return units, disagreements


def _blocked_inputs(findings, rdf, alt, fs, cases):
    """One task per row, even when both required documents are blocked.

    reconcile_inputs has already cross-checked each role against the family
    stream. Keep the alternative mapping and Functional answers separate.
    """
    required = {k for k, u in rdf.items()
                if RDF in cases[k[0]]['normativeSyntax'] and not u['mapped']}
    reasons = {}
    shared = {}
    for finding in findings:
        key = finding['iri'], finding['type']
        role, why = finding['role'], finding['reason']
        if (key not in required or role not in _roles(key[1]) or why not in WITNESS['INPUT_REASONS']
                or finding['id'] != rdf[key]['id'] or role in reasons.get(key, {})):
            raise ValueError(f'Invalid or duplicate input obstruction for {key} {role}')
        if shared.setdefault((key[0], role), why) != why:
            raise ValueError(f'Conflicting reasons for the same document {key[0]} {role}')
        reasons.setdefault(key, {})[role] = why
    if required != reasons.keys():
        raise ValueError(f'Missing input obstructions for {sorted(required - reasons.keys())}')
    rows = []
    for key, role_reasons in reasons.items():
        base, other = rdf[key], alt[key]
        if any(shared.get((key[0], role)) != role_reasons.get(role) for role in _roles(key[1])):
            raise ValueError(f'Omitted shared input obstruction for {key}')
        # Only the literal-cell case has an independently checked
        # alternative reading. A missing agreement is not a success.
        changed = other['source'] == 'listReading'
        if (base['outcome'] != 'unknown'
                or (changed and role_reasons != {'premise': 'list'})
                or changed != other['mapped']
                or (changed and other['outcome'] not in ('correct', 'wrong'))
                or (not changed and other['source'] != 'unmapped')):
            raise ValueError(f'Incompatible Table 5 obstruction or reading for {key}')
        rows.append(dict(id=base['id'], type=key[1], iri=key[0], status=base['status'],
                         **role_reasons, iriOrBlank='blocked',
                         anyObject=other['outcome'] if changed else 'blocked',
                         functional=fs.get(key, {}).get('outcome')))
    return sorted(rows, key=lambda row: (row['id'], row['iri'], row['type']))


def reconcile_syntax(census, log_text, directory=DEFAULT, strict=False, input_log=None):
    text = '\n'.join(line.strip() for line in log_text.splitlines())
    witness = WITNESS['reconcile_witness'](census, text, directory, input_log=input_log)
    structural = CATALOGUE['reconcile_structural'](census, text)
    errors = witness['errors'] + structural['errors']
    if errors:
        return dict(errors=errors)
    cases = census['cases']
    expected = {(iri, t) for iri, c in cases.items() if 'DIRECT' in c['semantics']
                and 'DL' in c['species'] for t in c['units']}
    try:
        rdf = _index(cases, expected, witness['units'], RDF)
        fs = _index(cases, {k for k in expected if FS in cases[k[0]]['normativeSyntax']},
                    structural['units'], FS)
        if input_log is not None:
            alternative = witness['table5Alternative']
            alt = _index(cases, expected, alternative['units'], 'Table 5')
            for key, row in alt.items():
                normative = RDF in cases[key[0]]['normativeSyntax']
                if (alternative['table5First'] != 'anyObject' or row['table5First'] != 'anyObject'
                        or (row['source'] == 'noNormativeRdfXml') == normative):
                    raise ValueError(f'Incompatible Table 5 reading for {key}')
                if row['source'] != 'listReading' and row != dict(
                        rdf[key], source=row['source'], table5First='anyObject'):
                    raise ValueError(f'Changed answer without a separate Table 5 check for {key}')
            blocked = _blocked_inputs(witness['inputFindings'], rdf, alt, fs, cases)
    except ValueError as exc:
        return dict(errors=[str(exc)])
    required = {}
    for key in sorted(expected):
        iri, task = key
        forms = set(cases[iri]['normativeSyntax'])
        if not forms or not forms <= {FS, RDF}:
            errors.append(f'Unexpected normative syntax for {key}')
        if forms == {FS, RDF}:
            for role in _roles(task):
                required[iri, role] = required.get((iri, role), False) or fs[key]['outcome'] != 'unknown'
    docs, issues = _alignments(cases, required, text)
    if issues or errors:
        return dict(errors=errors + issues)

    units, disagreements = _readings(cases, rdf, fs, errors)
    for u in units:
        u['comparisons'] = ({role: docs[u['iri'], role]['comparison'] for role in _roles(u['type'])}
                            if u['rdfXml'] and u['functional'] else {})
    documents = [docs[k] for k in sorted(docs)]
    total = _summary(units, documents)
    approved = _summary([u for u in units if u['status'] == 'Approved'],
                        [d for d in documents if 'Approved' in cases[d['iri']]['status']])
    if strict and total['obligations']['correct'] != total['obligations']['total']:
        errors.append('Strict audit requires a match in every normative form of every task')
    # A countermodel refutes equivalence of one input, not either task answer.
    counterexamples = [d for d in documents if d['comparison'] == 'countermodel']
    report = dict(witnessConfig=witness['config'], all=total, approved=approved, units=units, documents=documents,
                  counterexamples=counterexamples, disagreements=disagreements, errors=errors)
    if input_log is not None:
        # Never pool certificates across the two readings of the same RDF/XML input.
        rows, conflicts = _readings(cases, alt, fs, errors)
        report['table5Alternative'] = dict(
            table5First=alternative['table5First'], units=rows, blockedInputs=blocked,
            all=_coverage(rows), approved=_coverage([u for u in rows if u['status'] == 'Approved']),
            disagreements=conflicts)
        if strict and any(u['allNormative'] != 'correct' for u in rows):
            errors.append('Strict audit requires a match in every normative form under Table 5 anyObject')
    return report


POSITIVE, NEGATIVE = WITNESS['ENTAILMENT']


def _nonconclusion(term, size, form):
    """The same consistency procedure, applied to the other ontology."""
    general, _, certificates = CATALOGUE['_certificates']()
    if term in ('unavailable', general + 'unknown'):
        verdict, required = 'unknown', None
    elif term in certificates and certificates[term][0] in WITNESS['CONSISTENCY']:
        task, required = certificates[term]
        verdict = 'correct' if task == 'ConsistencyTest' else 'wrong'
    elif form == RDF and term in WITNESS['EVIDENCE']:
        tasks, answer = WITNESS['EVIDENCE'][term]
        if tasks != WITNESS['CONSISTENCY']:
            raise ValueError('Expected consistency evidence')
        verdict = 'correct' if answer else 'wrong'
        required = 'rdf-2004-xml-injective' if term == WITNESS['XML_CLASH'] else 'arbitrary'
    else:
        raise ValueError('Invalid consistency certificate')
    count = None if size == '-' else int(size)
    WITNESS['_object_count'](term, count)
    return dict(outcome=verdict, requiredMap=required,
                evidence=term.removeprefix(WITNESS['PREFIX']), objects=count)


def validity(units, text):
    """Conformance §3.1.2, conditional on each reading's scope and map laws.

    A positive test uses the consistency result on the *same* premise.
    A negative test needs an additional result on its non-conclusion.
    Missing results never count as evidence of satisfiability.
    """
    indexed = {(u['iri'], u['type'], form): u[field] for u in units
               for form, field in ((RDF, 'rdfXml'), (FS, 'functional')) if u[field]}
    needed = {(iri, form) for iri, task, form in indexed if task == NEGATIVE}
    extra, errors = {}, []
    for n, line in enumerate(text.splitlines(), 1):
        if not line.startswith('NONCONCLUSION'):
            continue
        try:
            marker, form, iri, term, size = line.split()
            key = iri, form
            if marker != 'NONCONCLUSION' or key not in needed or key in extra:
                raise ValueError(f'Unexpected or duplicate record {key}')
            if form == RDF and (term == 'unavailable') == indexed[iri, NEGATIVE, form]['mapped']:
                raise ValueError(f'Incompatible mapping status for {key}')
            extra[key] = _nonconclusion(term, size, form)
        except ValueError as exc:
            errors.append(f'NONCONCLUSION line {n}: {exc}')
    errors += [f'Missing non-conclusion record {k}' for k in sorted(needed - extra.keys())]
    if errors:
        return dict(errors=errors)
    rows = []
    for (iri, task, form), main in sorted(indexed.items()):
        if task == POSITIVE:
            side = indexed.get((iri, 'ConsistencyTest', form))
            role = 'premise'
        elif task == NEGATIVE:
            side = extra[iri, form]
            role = 'nonConclusion'
        else:
            side, role = None, None
        results = {main['outcome']}
        if role:
            results.add(side['outcome'] if side else 'unknown')
        verdict = 'rejected' if 'wrong' in results else 'open' if 'unknown' in results else 'supported'
        rows.append(dict(iri=iri, id=main['id'], type=task, syntax=form, status=main['status'],
                         answerOutcome=main['outcome'], requiredMap=main['requiredMap'],
                         sideRole=role, side=side, verdict=verdict))

    def summary(group):
        return dict(total=len(group), **{v: sum(r['verdict'] == v for r in group)
                                         for v in ('supported', 'rejected', 'open')})

    return dict(errors=[], all=summary(rows), approved=summary([r for r in rows if r['status'] == 'Approved']),
                byTask={t: summary([r for r in rows if r['type'] == t]) for t in sorted({r['type'] for r in rows})},
                readings=rows)


def write_validity(report, output):
    """Only entailment tasks require a second certificate."""
    cols = ('id', 'type', 'syntax', 'answerOutcome', 'requiredMap', 'sideRole', 'sideEvidence',
            'sideMap', 'sideObjects', 'verdict', 'iri')
    table = csv.DictWriter(output, fieldnames=cols, delimiter='\t', lineterminator='\n', extrasaction='ignore')
    table.writeheader()
    for row in report['readings']:
        if row['sideRole']:
            side = row['side'] or {}
            table.writerow(dict(row, sideEvidence=side.get('evidence'), sideMap=side.get('requiredMap'),
                                sideObjects=side.get('objects')))


def write_documents(report, output):
    """One checked comparison per required case and role, regardless of task overlap."""
    columns = ('iri', 'id', 'role', 'comparison')
    table = csv.DictWriter(output, fieldnames=columns, delimiter='\t', lineterminator='\n')
    table.writeheader()
    table.writerows(report['documents'])


def write_table5(alternative, output):
    """One task per row. An absent form has a blank result, distinct from unknown."""
    columns = ('id', 'type', 'status', 'expected', 'table5First', 'source', 'rdfXml', 'rdfXmlMap',
               'functional', 'functionalMap', 'anyNormative', 'allNormative', 'iri')
    table = csv.DictWriter(output, fieldnames=columns, delimiter='\t', lineterminator='\n',
                           extrasaction='ignore')
    table.writeheader()
    for u in sorted(alternative['units'], key=lambda r: (r['id'], r['iri'], r['type'])):
        rdf, fs = u['rdfXml'] or {}, u['functional'] or {}
        table.writerow(dict(u, table5First=alternative['table5First'], source=rdf.get('source', 'noNormativeRdfXml'),
                            rdfXml=rdf.get('outcome'), rdfXmlMap=rdf.get('requiredMap'),
                            functional=fs.get('outcome'), functionalMap=fs.get('requiredMap')))


def write_blocked(alternative, output):
    columns = ('id', 'type', 'status', 'premise', 'conclusion', 'nonConclusion',
               'iriOrBlank', 'anyObject', 'functional', 'iri')
    table = csv.DictWriter(output, fieldnames=columns, delimiter='\t', lineterminator='\n')
    table.writeheader()
    table.writerows(alternative['blockedInputs'])


def _print_coverage(summary, heading):
    views = [('rdfXml', 'normative RDF/XML'), ('functional', 'normative Functional Syntax'),
             ('rdfFirst', 'RDF/XML where normative'), ('anyNormative', 'at least one form'),
             ('allNormative', 'every form'), ('obligations', 'task and syntax pairs')]
    for name, label in views:
        s = summary[name]
        print(f"{heading} | {label} | {s['correct']}/{s['total']} matches, "
              f"{s['unknown']} unknown, {s['wrong']} wrong")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log', type=argparse.FileType('r', encoding='utf-8'), required=True)
    parser.add_argument('--input-log', type=argparse.FileType('r', encoding='utf-8'),
                        help='include the alternative Table 5 audit from OwlHeaderReview')
    output = parser.add_mutually_exclusive_group()
    output.add_argument('--json', action='store_true')
    output.add_argument('--tsv', action='store_true', help='write the reviewed document comparisons')
    output.add_argument('--table5-tsv', action='store_true',
                        help='write per-task normative coverage under anyObject (requires --input-log)')
    output.add_argument('--blocked-tsv', action='store_true',
                        help='write task and role obstructions for Direct DL RDF/XML (requires --input-log)')
    output.add_argument('--validity-tsv', action='store_true', help='write the §3.1.2 entailment side conditions')
    parser.add_argument('--validity', action='store_true', help='audit both consistency obligations on entailment tests')
    parser.add_argument('--strict', action='store_true', help='require every normative answer to match')
    parser.add_argument('--min-equivalent', type=int, default=0,
                        help='minimum paired tasks with equivalent axiom sets for every required input')
    args = parser.parse_args()
    if (args.table5_tsv or args.blocked_tsv) and args.input_log is None:
        parser.error('the Table 5 and blocked input tables require --input-log')
    try:
        text = '\n'.join(l.strip() for l in args.log.read().splitlines())
        report = reconcile_syntax(CATALOGUE['audit'](DEFAULT), text, strict=args.strict, input_log=args.input_log)
        if (args.validity or args.validity_tsv) and 'units' in report:
            review = validity(report['units'], text)
            report['validity'] = review
            report['errors'].extend(review['errors'])
            if args.strict and not review['errors'] and review['all']['supported'] != review['all']['total']:
                report['errors'].append('Some normative readings lack support for the complete test label')
    except (ET.ParseError, OSError, KeyError, ValueError) as exc:
        report = dict(errors=[str(exc)])
    if 'all' in report:
        equivalent = report['all']['paired']['equivalent']
        if equivalent < args.min_equivalent:
            report['errors'].append(f'Equivalent tasks below regression minimum ({equivalent} < {args.min_equivalent})')
    if args.json:
        print(json.dumps(report, sort_keys=True, indent=2))
    else:
        if args.blocked_tsv:
            if not report['errors']:
                write_blocked(report['table5Alternative'], sys.stdout)
        elif args.table5_tsv:
            if not report['errors']:
                write_table5(report['table5Alternative'], sys.stdout)
        elif args.tsv and not report['errors']:
            write_documents(report, sys.stdout)
        elif args.validity_tsv:
            if not report['errors']:
                write_validity(report['validity'], sys.stdout)
        elif not args.tsv and 'all' in report:
            print('Direct DL experimental coverage only. No conformance claim.')
            for group in ('all', 'approved'):
                summary = report[group]
                _print_coverage(summary, group.capitalize())
                p = summary['paired']
                print(f"{group.capitalize()} | paired tasks | {p['bothCorrect']}/{p['total']} match both ways, "
                      f"{p['equivalent']}/{p['total']} have equivalent readings "
                      f"({p['arbitraryMap']} arbitrary map, {p['stringLaws']} with string laws), "
                      f"{p['inequivalentInput']} with an inequivalent input")
                if 'table5Alternative' in report:
                    _print_coverage(report['table5Alternative'][group], group.capitalize() + ' | Table 5 anyObject')
            if 'validity' in report and not report['validity']['errors']:
                for group in ('all', 'approved'):
                    s = report['validity'][group]
                    print(f"{group.capitalize()} | §3.1.2 labels conditional on readings, scope and map | "
                          f"{s['supported']}/{s['total']} supported, {s['open']} open, {s['rejected']} rejected")
            for row in report['counterexamples']:
                print(f"INEQUIVALENT INPUT {row['id']} {row['role']}")
            for row in report['disagreements']:
                print(f"DISAGREEMENT {row['syntax']} {row['id']} {row['type']} {row['evidence']}")
        for error in report['errors']:
            print('ERROR  ' + error, file=sys.stderr)
    return int(bool(report['errors']))


if __name__ == '__main__':
    sys.exit(main())
