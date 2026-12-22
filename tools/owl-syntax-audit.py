#!/usr/bin/env python3
"""Compare the Direct DL witness and Functional-Style Syntax experiments.

Pass the combined OwlMappingReview and OwlDirectExamples output with --log
PATH or --log - for stdin. OWL 2 Conformance §3.2.3 supplies the normative
forms. The aggregation policies here measure coverage only. They establish
neither conformance nor reader fidelity. Lean checks the axiom comparison
theorems independently of the two answer streams.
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


def _summary(units, documents):
    rdf = [u['rdfXml'] for u in units if u['rdfXml']]
    fs = [u['functional'] for u in units if u['functional']]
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

    def aggregate(field):
        return CATALOGUE['_direct_score']({'outcome': u[field]} for u in units)

    return dict(cases=len({u['iri'] for u in units}), bySyntax=by_syntax,
                rdfXml=_rdf_score(rdf), functional=_score(fs),
                obligations=_score(rdf + fs), rdfFirst=_score([u['rdfXml'] or u['functional'] for u in units]),
                anyNormative=aggregate('anyNormative'), allNormative=aggregate('allNormative'),
                comparisons=dict(total=len(documents), **{k: compared[k] for k in COMPARISONS}),
                paired=paired)


def reconcile_syntax(census, log_text, directory=DEFAULT, strict=False):
    text = '\n'.join(line.strip() for line in log_text.splitlines())
    witness = WITNESS['reconcile_witness'](census, text, directory)
    structural = CATALOGUE['reconcile_structural'](census, text)
    errors = witness['errors'] + structural['errors']
    if errors:
        return dict(errors=errors)
    cases = census['cases']
    expected = {(iri, t) for iri, c in cases.items() if 'DIRECT' in c['semantics']
                and 'DL' in c['species'] for t in c['units']}
    rdf = {(u['iri'], u['type']): u for u in witness['units']}
    fs = {(u['iri'], u['type']): u for u in structural['units']}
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

    units, disagreements = [], []
    for iri, task in sorted(expected):
        forms = sorted(set(cases[iri]['normativeSyntax']))
        base = rdf[iri, task]  # The witness stream includes non-normative placeholders.
        r = base if RDF in forms else None
        f = fs.get((iri, task))
        comparisons = {role: docs[iri, role]['comparison'] for role in _roles(task)} if r and f else {}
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
                          allNormative='correct' if outcomes == {'correct'} else fallback,
                          comparisons=comparisons))
    documents = [docs[k] for k in sorted(docs)]
    total = _summary(units, documents)
    approved = _summary([u for u in units if u['status'] == 'Approved'],
                        [d for d in documents if 'Approved' in cases[d['iri']]['status']])
    if strict and total['obligations']['correct'] != total['obligations']['total']:
        errors.append('Strict audit requires a match in every normative form of every task')
    # A countermodel refutes equivalence of one input, not either task answer.
    counterexamples = [d for d in documents if d['comparison'] == 'countermodel']
    return dict(witnessConfig=witness['config'], all=total, approved=approved, units=units, documents=documents,
                counterexamples=counterexamples,
                disagreements=disagreements, errors=errors)


def write_documents(report, output):
    """One checked comparison per required case and role, regardless of task overlap."""
    columns = ('iri', 'id', 'role', 'comparison')
    table = csv.DictWriter(output, fieldnames=columns, delimiter='\t', lineterminator='\n')
    table.writeheader()
    table.writerows(report['documents'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log', type=argparse.FileType('r', encoding='utf-8'), required=True)
    output = parser.add_mutually_exclusive_group()
    output.add_argument('--json', action='store_true')
    output.add_argument('--tsv', action='store_true', help='write the reviewed document comparisons')
    parser.add_argument('--strict', action='store_true', help='require every normative answer to match')
    parser.add_argument('--min-equivalent', type=int, default=0,
                        help='minimum paired tasks with equivalent axiom sets for every required input')
    args = parser.parse_args()
    try:
        report = reconcile_syntax(CATALOGUE['audit'](DEFAULT), args.log.read(), strict=args.strict)
    except (ET.ParseError, OSError, KeyError, ValueError) as exc:
        report = dict(errors=[str(exc)])
    if 'all' in report:
        equivalent = report['all']['paired']['equivalent']
        if equivalent < args.min_equivalent:
            report['errors'].append(f'Equivalent tasks below regression minimum ({equivalent} < {args.min_equivalent})')
    if args.json:
        print(json.dumps(report, sort_keys=True, indent=2))
    else:
        if args.tsv and not report['errors']:
            write_documents(report, sys.stdout)
        elif not args.tsv and 'all' in report:
            print('Direct DL experimental coverage only. No conformance claim.')
            views = [('rdfXml', 'normative RDF/XML'), ('functional', 'normative Functional Syntax'),
                     ('rdfFirst', 'RDF/XML where normative'), ('anyNormative', 'at least one form'),
                     ('allNormative', 'every form'), ('obligations', 'task and syntax pairs')]
            for group in ('all', 'approved'):
                summary = report[group]
                for name, label in views:
                    s = summary[name]
                    print(f"{group.capitalize()} | {label} | {s['correct']}/{s['total']} matches, "
                          f"{s['unknown']} unknown, {s['wrong']} wrong")
                p = summary['paired']
                print(f"{group.capitalize()} | paired tasks | {p['bothCorrect']}/{p['total']} match both ways, "
                      f"{p['equivalent']}/{p['total']} have equivalent readings "
                      f"({p['arbitraryMap']} arbitrary map, {p['stringLaws']} with string laws), "
                      f"{p['inequivalentInput']} with an inequivalent input")
            for row in report['counterexamples']:
                print(f"INEQUIVALENT INPUT {row['id']} {row['role']}")
            for row in report['disagreements']:
                print(f"DISAGREEMENT {row['syntax']} {row['id']} {row['type']} {row['evidence']}")
        for error in report['errors']:
            print('ERROR  ' + error, file=sys.stderr)
    return int(bool(report['errors']))


if __name__ == '__main__':
    sys.exit(main())
