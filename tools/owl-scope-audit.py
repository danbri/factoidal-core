#!/usr/bin/env python3
"""Reconcile logical scope with OWL 2 Direct DL test evidence.

Feed both OwlDirectExamples and OwlMappingReview logs to --log.
The proof obligations concern the selected logical axiom sets on the
joint reference map. Parsing, datatype standards and DL document
conformance remain separate. The strict gate requires label support
with no outstanding per-reading premises in every normative form.
--strict-grammars applies the same gate with explicit XML and XSD
grammar laws. The two views use exactly the same answer evidence.
--typing-tsv gives the §5.8.1 typing and §5.8.2 declaration decisions
for each available axiom closure. --strict-typing requires the mandatory
conditions on every input, independently of logical answer evidence.
--structural-tsv records the 2012 global restrictions, axiom closure
and source checks, and two version conventions. --strict-global applies
§11.2, --strict-closures also requires typing and permitted vocabulary,
and --strict-structure adds the checked source conditions. Reference
map obligations and full document conformance remain separate.
--membership-tsv records DL, EL, QL and RL judgements for the selected
families on the joint map under the grammar laws. --strict-dl requires
certification of the DL conditions on every input. It is independent
of answer agreement, profile labels and document syntax.
"""
import argparse
import csv
import json
import runpy
import sys
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from pathlib import Path

SYNTAX = runpy.run_path(str(Path(__file__).with_name('owl-syntax-audit.py')))
CATALOGUE = SYNTAX['CATALOGUE']
RDF, FS = SYNTAX['RDF'], SYNTAX['FS']
FORMS = {RDF: 'rdfXml', FS: 'functional'}
STATES = ('checked', 'conditional', 'unsupported', 'outside', 'unavailable')
BASIC = ('headers', 'annotationNames', 'arity', 'entities', 'topData', 'typing', 'definitions', 'ordering')
GLOBAL = ('topData', 'definitions', 'ordering', 'simple', 'regular', 'anonymous')
CLOSURES = ('entities', 'typing', *GLOBAL)
MANDATORY = (*BASIC, 'simple', 'regular', 'anonymous')
CHECKS = {'basic': BASIC, 'global': GLOBAL, 'closures': CLOSURES, 'mandatory': MANDATORY}
CONVENTIONS = ('uniqueNames', 'compatibleVersions')
STRUCTURE = ('mandatory', 'basic', 'global', 'closures', *MANDATORY, *CONVENTIONS)
LANGUAGES = ('DL', *CATALOGUE['PROFILES'])
VERDICTS = ('certified', 'excluded', 'pending', 'unavailable')


def _json(item):
    return json.dumps(item, sort_keys=True, separators=(',', ':'))


def _state(reading):
    if reading is None:
        return 'unavailable'
    if reading['rejectedXml']:
        return 'outside'
    if 'unsupported' in reading['requires']:
        return 'unsupported'
    return 'conditional' if reading['requires'] else 'checked'


def _reading(d):
    if d is None:
        return None
    if not isinstance(d, dict) or d.keys() != {
            'axioms', 'requires', 'rejectedXml', 'grammar', 'typing', 'family', 'membership'}:
        raise ValueError('Expected scope observation or null')
    # Raw occurrences for comparison with FAMILY-UNIT only.
    if type(d['axioms']) is not int or d['axioms'] < 0:
        raise ValueError('Invalid occurrence count')
    typing = d['typing']
    if (not isinstance(typing, dict) or typing.keys() != {'covered', 'compatible', 'typed', 'consistent'}
            or any(type(x) is not bool for x in typing.values())):
        raise ValueError('Expected four Boolean typing observations')
    # Check the Lean protocol, including §5.8.2 entailing mandatory coverage.
    if (typing['typed'] != (typing['covered'] and typing['compatible'])
            or (typing['consistent'] and not typing['covered'])
            or (not d['axioms'] and not all(typing.values()))):
        raise ValueError('Contradictory typing observations')
    family = d['family']
    if (not isinstance(family, dict) or family.keys() != set(STRUCTURE)
            or any(type(x) is not bool for x in family.values())):
        raise ValueError('Expected Boolean structural observations')
    for key, fields in CHECKS.items():
        if family[key] != all(family[k] for k in fields):
            raise ValueError(f'Contradictory {key} observations')
    if not d['axioms'] and not (family['closures'] and family['arity']):
        raise ValueError('Empty axiom closure failed an axiom check')
    if family['typing'] and not typing['typed']:
        raise ValueError('Family typing requires root typing')
    needs, bad = d['requires'], d['rejectedXml']
    _requirements(needs, bad, d['grammar'])
    if not d['axioms'] and needs:
        raise ValueError('Unexpected requirements for empty axiom set')
    m = d['membership']
    if not isinstance(m, dict) or m.keys() != {'annotations', 'annotationGrammar', *LANGUAGES}:
        raise ValueError('Expected annotation and language observations')
    # Ontology annotations may be present even where there are no axioms.
    _requirements(m['annotations'], [], m['annotationGrammar'])
    if 'patterns' in m['annotations']:
        raise ValueError('Unexpected pattern facet in an annotation')
    # Check consistency of the Lean stream. Do not infer any of these
    # decisions from the catalogue, the answer, or other readings.
    if (m['DL'] not in VERDICTS[:3] or
            (m['DL'] == 'excluded') != (not family['mandatory'] or bool(bad)) or
            (m['DL'] == 'certified') != (family['mandatory'] and d['grammar'] and m['annotationGrammar'])):
        raise ValueError('Inconsistent DL membership observation')
    for p in CATALOGUE['PROFILES']:
        item = m[p]
        if (not isinstance(item, dict) or item.keys() != {'restrictions', 'status'} or
                type(item['restrictions']) is not bool or
                item['status'] != (m['DL'] if item['restrictions'] else 'excluded')):
            raise ValueError(f'Inconsistent {p} membership observation')
    return dict(d, requires=sorted(needs, key=_json), rejectedXml=sorted(bad),
                membership=dict(m, annotations=sorted(m['annotations'], key=_json)))


def _requirements(needs, bad, grammar):
    if not isinstance(needs, list) or not isinstance(bad, list):
        raise ValueError('Expected lists of requirements and rejections')
    for n in needs:
        if n in ('patterns', 'unsupported'):
            continue
        if isinstance(n, dict) and len(n) == 1:
            key, value = next(iter(n.items()))
            if isinstance(value, str) and (key == 'xml' or (key == 'langtag' and value)):
                continue
        raise ValueError('Unrecognised requirement')
    if any(not isinstance(x, str) or {'xml': x} not in needs for x in bad):
        raise ValueError('XML rejection without a corresponding form')
    if len(needs) != len(set(map(_json, needs))) or len(bad) != len(set(bad)):
        raise ValueError('Duplicate requirement or rejection')
    # Agreement with JointFragments.covers, preserves and disjoint. Only
    # XML acceptance needs the additional Lean decision in the stream.
    if type(grammar) is not bool:
        raise ValueError('Expected a Boolean grammar check')
    if grammar and (bad or 'unsupported' in needs or any('langtag' in n for n in needs)):
        raise ValueError('Grammar check contradicts a rejection or uncovered requirement')
    if not grammar and all(n == 'patterns' for n in needs):
        raise ValueError('Grammar check dropped an unconditional or pattern-only reading')


def _verdict(d, language):
    if d is None:
        return 'unavailable'
    m = d['membership']
    return m['DL'] if language == 'DL' else m[language]['status']


def _documents(units, text):
    expected = {(u['iri'], form, role) for u in units for form in u['normativeSyntax']
                for role in SYNTAX['_roles'](u['type'])}
    docs, counts, errors = {}, {}, []
    for i, line in enumerate(text.splitlines(), 1):
        if not line.startswith(('DIRECT-SCOPE', 'FAMILY-UNIT ')):
            continue
        marker, _, payload = line.partition(' ')
        try:
            d = json.loads(payload, object_pairs_hook=CATALOGUE['_unique_fields'])
            if marker == 'FAMILY-UNIT':  # Already checked independently by the family audit.
                name = d['iri'], d['role']
                if name in counts:
                    raise ValueError('Duplicate family observation')
                keys, axioms = d['keys'], d['axioms']
                if not ((keys is None and axioms is None) or
                        (type(keys) is int and keys > 0 and type(axioms) is int and axioms >= 0)):
                    raise ValueError('Invalid family counts')
                counts[name] = keys, axioms
                continue
            if marker != 'DIRECT-SCOPE' or not isinstance(d, dict) or d.keys() != {
                    'iri', 'syntax', 'role', 'reading'}:
                raise ValueError('Unexpected scope stream or fields')
            key = d['iri'], d['syntax'], d['role']
            if not all(isinstance(s, str) for s in key) or key not in expected or key in docs:
                raise ValueError(f'Unexpected or duplicate observation {key}')
            docs[key] = _reading(d['reading'])
        except (KeyError, ValueError, TypeError) as exc:
            errors.append(f'{marker} line {i}: {exc}')
    errors.extend(f'Missing scope record {key}' for key in sorted(expected - docs.keys()))
    for (iri, form, role), d in docs.items():
        keys = 1  # Functional Syntax harness currently accepts standalone inputs only.
        if form == RDF:
            keys, axioms = counts.get((iri, role), (None, -1))
            if axioms != (d['axioms'] if d else None):
                errors.append(f'Family and scope readings differ for {iri} {role}')
        if d:
            d['keys'] = keys
            if keys == 1 and d['family']['typing'] != d['typing']['typed']:
                errors.append(f'Single-source typing differs for {iri} {role}')
    return docs, errors


def _score(rows, scope, credit):
    tasks = defaultdict(list)
    for r in rows:
        tasks[r['iri'], r['type']].append(r[credit])
    states = Counter(r[scope] for r in rows)
    return dict(total=len(rows), scope={k: states[k] for k in STATES},
                labelSupported=sum(r['verdict'] == 'supported' for r in rows),
                credited=sum(r[credit] for r in rows), tasks=len(tasks),
                anyNormative=sum(map(any, tasks.values())), allNormative=sum(map(all, tasks.values())))


def _summary(rows):
    # Count once per task only after intersecting the evidence on the
    # same form. A well-typed premise cannot excuse a missing goal.
    tasks = defaultdict(list)
    for row in rows:
        tasks[row['iri'], row['type']].append(row)

    def checked(field):
        return dict(readings=sum(r[field] for r in rows),
                    everyForm=sum(all(r[field] for r in group) for group in tasks.values()),
                    withGrammarAndLabel=sum(all(r[field] and r['grammarCredited'] for r in group)
                                            for group in tasks.values()))

    return dict(_score(rows, 'scope', 'credited'), grammars=_score(rows, 'grammarScope', 'grammarCredited'),
                typing=checked('typed'), basic=checked('basic'), globals=checked('globals'),
                closures=checked('closures'), structure=checked('structural'),
                membership={lang: checked(lang) for lang in LANGUAGES})


def profile_labels(case):
    # Silence in the catalogue is distinct from a negative assertion.
    return {name: ('in' if name in case['profile'] else
                   'out' if name in case['negative'].get('profile', ()) else 'unlabelled')
            for name in CATALOGUE['PROFILES']}


def reconcile(units, text, strict=False, cases=None, strict_grammars=False, strict_typing=False,
              strict_structure=False, strict_global=False, strict_closures=False, strict_dl=False):
    """Use syntax-audited units. Each premise may serve several tasks."""
    validity = SYNTAX['validity'](units, text)
    docs, errors = _documents(units, text)
    errors.extend(validity['errors'])
    if errors:
        return dict(errors=errors)
    indexed = {(u['iri'], u['type']): u for u in units}
    rows = []
    for r in validity['readings']:
        iri, form, task = r['iri'], r['syntax'], r['type']
        evidence = indexed[iri, task][FORMS[form]]
        inputs = {role: docs[iri, form, role] for role in SYNTAX['_roles'](task)}
        available = all(d is not None for d in inputs.values())
        if form == RDF and available != evidence['mapped']:
            errors.append(f'Mapping and scope disagree for {iri} {task}')
        if not available and r['answerOutcome'] != 'unknown':
            errors.append(f'Answer without required inputs for {iri} {form} {task}')
        side = r['side'] or {}
        if r['sideRole'] and side.get('outcome', 'unknown') != 'unknown' and inputs[r['sideRole']] is None:
            errors.append(f'Side certificate without its input for {iri} {form} {task}')
        # The map required by evidence and the scope of literals are independent.
        extra = ['patterns'] if 'finite-pattern' in (r['requiredMap'], side.get('requiredMap')) else []
        states = {_state(d) for d in inputs.values()}
        if extra:
            states.add('conditional')
        scope = next(k for k in reversed(STATES) if k in states)
        # JointFragments.certificates discharges the evidence-side pattern
        # requirement for every interpretation of the expression grammar.
        covered = available and all(d['grammar'] for d in inputs.values())
        labels = profile_labels(cases[iri]) if cases is not None else {}
        typed = available and all(d['typing']['typed'] for d in inputs.values())
        checks = {k: available and all(d['family'][k] for d in inputs.values()) for k in CHECKS}
        certified = {lang: all(_verdict(d, lang) == 'certified' for d in inputs.values())
                     for lang in LANGUAGES}
        rows.append(dict(r, typed=typed, basic=checks['basic'], globals=checks['global'],
                         closures=checks['closures'], structural=checks['mandatory'], profiles=labels, inputs=inputs,
                         evidence=evidence['evidence'], certificateNeeds=extra,
                         scope=scope, credited=scope == 'checked' and r['verdict'] == 'supported',
                         grammarScope='checked' if covered else scope,
                         grammarCredited=covered and r['verdict'] == 'supported', **certified))
    if strict and not all(r['credited'] for r in rows):
        errors.append('Some normative readings lack a supported label with checked logical scope')
    if strict_grammars and not all(r['grammarCredited'] for r in rows):
        errors.append('Some normative readings lack support even with the XML and XSD grammar laws')
    if strict_typing and not all(r['typed'] for r in rows):
        errors.append('Some normative inputs lack a closure satisfying §5.8.1')
    if strict_global and not all(r['globals'] for r in rows):
        errors.append('Some normative inputs lack a family satisfying the 2012 §11.2 restrictions')
    if strict_closures and not all(r['closures'] for r in rows):
        errors.append('Some normative inputs lack a family satisfying the axiom closure conditions')
    if strict_structure and not all(r['structural'] for r in rows):
        errors.append('Some normative inputs lack a family satisfying the eleven structural checks')
    if strict_dl and not all(r['DL'] for r in rows):
        errors.append('Some normative inputs lack a certified DL family under the grammar laws')

    def typing_summary(form):
        inputs = [d for (_, f, _), d in docs.items() if f == form]
        checks = [d['typing'] for d in inputs if d]
        return dict(total=len(inputs), unavailable=len(inputs) - len(checks),
                    **{k: sum(t[k] for t in checks) for k in ('typed', 'covered', 'compatible', 'consistent')})

    def structural_summary(form):
        inputs = [d for (_, f, _), d in docs.items() if f == form]
        available = [d for d in inputs if d]
        return dict(total=len(inputs), unavailable=len(inputs) - len(available),
                    multipleSources=sum(d['keys'] > 1 for d in available),
                    **{k: sum(d['family'][k] for d in available) for k in STRUCTURE})

    def membership_summary(form):
        inputs = [d for (_, f, _), d in docs.items() if f == form]
        return {lang: dict(Counter(_verdict(d, lang) for d in inputs)) for lang in LANGUAGES}

    return dict(errors=errors, edition='2012', semantics='DIRECT', language='DL', support='partial',
                documents=dict(Counter(map(_state, docs.values()))),
                membership={f: membership_summary(f) for f in FORMS},
                typing={f: typing_summary(f) for f in FORMS},
                structure={f: structural_summary(f) for f in FORMS},
                grammarDocuments=dict(Counter('checked' if d and d['grammar'] else _state(d)
                                              for d in docs.values())),
                byStatus={k: _summary([r for r in rows if r['status'] == k])
                          for k in sorted({r['status'] for r in rows})},
                byProfileLabel={p: _summary([r for r in rows if r['profiles'].get(p) == 'in'])
                                for p in CATALOGUE['PROFILES']},
                all=_summary(rows), approved=_summary([r for r in rows if r['status'] == 'Approved']),
                bySyntax={f: _summary([r for r in rows if r['syntax'] == f]) for f in FORMS}, readings=rows)


def audit(text, strict=False, strict_grammars=False, strict_typing=False, strict_structure=False,
          strict_global=False, strict_closures=False, strict_dl=False):
    text = '\n'.join(line.strip() for line in text.splitlines())
    census = CATALOGUE['audit'](SYNTAX['DEFAULT'])
    if census['errors']:
        return dict(errors=census['errors'])
    syntax = SYNTAX['reconcile_syntax'](census, text)
    if syntax['errors']:
        return dict(errors=syntax['errors'])
    return reconcile(syntax['units'], text, strict, census['cases'], strict_grammars, strict_typing,
                     strict_structure, strict_global, strict_closures, strict_dl)


def write_tsv(report, output):
    columns = ('id', 'type', 'syntax', 'status', *CATALOGUE['PROFILES'], 'answerOutcome', 'evidence', 'requiredMap',
               'sideRole', 'sideMap', 'verdict', 'scope', 'credited', 'certificateNeeds', 'inputs', 'iri')
    table = csv.DictWriter(output, fieldnames=columns, delimiter='\t', lineterminator='\n', extrasaction='ignore')
    table.writeheader()
    for r in report['readings']:
        # Pin the sets and original spellings. Omit presentation-dependent counts.
        inputs = {k: None if d is None else {name: d[name] for name in ('requires', 'rejectedXml')}
                  for k, d in r['inputs'].items()}
        table.writerow(dict(r, **r['profiles'], sideMap=(r['side'] or {}).get('requiredMap'),
                            inputs=_json(inputs), certificateNeeds=_json(r['certificateNeeds'])))


def _inputs(report):
    """One row per required document, regardless of shared premise use."""
    documents = {}
    for r in report['readings']:
        for role, d in r['inputs'].items():
            documents[r['id'], r['iri'], r['syntax'], role] = r['status'], d
    return sorted(documents.items())


def write_structure(report, output):
    columns = ('id', 'syntax', 'role', 'status', 'keys', *STRUCTURE, 'iri')
    table = csv.DictWriter(output, fieldnames=columns, delimiter='\t', lineterminator='\n')
    table.writeheader()
    for (name, iri, form, role), (status, d) in _inputs(report):
        fields = d['family'] if d else dict.fromkeys(CHECKS, 'unavailable')
        table.writerow(dict(id=name, syntax=form, role=role, status=status,
                            keys=d['keys'] if d else None, **fields, iri=iri))


def write_membership(report, output):
    columns = ('id', 'syntax', 'role', 'status', 'keys', *LANGUAGES, 'mandatory', 'logicalGrammar',
               'rejectedXml', 'annotationGrammar', 'annotations',
               *(p + 'Restrictions' for p in CATALOGUE['PROFILES']), 'iri')
    table = csv.DictWriter(output, fieldnames=columns, delimiter='\t', lineterminator='\n')
    table.writeheader()
    for (name, iri, form, role), (status, d) in _inputs(report):
        fields = {lang: _verdict(d, lang) for lang in LANGUAGES}
        if d:
            m = d['membership']
            fields.update(keys=d['keys'], mandatory=d['family']['mandatory'], logicalGrammar=d['grammar'],
                          rejectedXml=_json(d['rejectedXml']), annotationGrammar=m['annotationGrammar'],
                          annotations=_json(m['annotations']))
            fields.update({p + 'Restrictions': m[p]['restrictions'] for p in CATALOGUE['PROFILES']})
        table.writerow(dict(id=name, syntax=form, role=role, status=status, iri=iri, **fields))


def write_typing(report, output):
    columns = ('id', 'syntax', 'role', 'status', 'typed', 'covered', 'compatible',
               'consistentDeclarations', 'iri')
    table = csv.DictWriter(output, fieldnames=columns, delimiter='\t', lineterminator='\n')
    table.writeheader()
    for (name, iri, form, role), (status, d) in _inputs(report):
        t = d['typing'] if d else {}
        table.writerow(dict(id=name, syntax=form, role=role, status=status,
                            typed=t.get('typed', 'unavailable'), covered=t.get('covered'),
                            compatible=t.get('compatible'), consistentDeclarations=t.get('consistent'), iri=iri))


def write_grammars(report, output):
    """The main table already pins each role and literal. Show which
    additional requirements the grammar contracts can discharge."""
    columns = ('id', 'type', 'syntax', 'status', 'scope', 'grammarScope', 'grammarCredited',
               'inputsChecked', 'certificateNeeds', 'iri')
    table = csv.DictWriter(output, fieldnames=columns, delimiter='\t', lineterminator='\n', extrasaction='ignore')
    table.writeheader()
    for r in report['readings']:
        if r['certificateNeeds'] or any(d and d['requires'] for d in r['inputs'].values()):
            checks = {k: d['grammar'] if d else None for k, d in r['inputs'].items()}
            table.writerow(dict(r, inputsChecked=_json(checks), certificateNeeds=_json(r['certificateNeeds'])))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log', required=True, type=argparse.FileType('r', encoding='utf-8'))
    parser.add_argument('--strict', action='store_true')
    parser.add_argument('--strict-grammars', action='store_true')
    parser.add_argument('--strict-typing', action='store_true')
    parser.add_argument('--strict-global', action='store_true')
    parser.add_argument('--strict-closures', action='store_true')
    parser.add_argument('--strict-structure', action='store_true')
    parser.add_argument('--strict-dl', action='store_true')
    out = parser.add_mutually_exclusive_group()
    out.add_argument('--json', action='store_true')
    out.add_argument('--tsv', action='store_true')
    out.add_argument('--grammar-tsv', action='store_true')
    out.add_argument('--typing-tsv', action='store_true')
    out.add_argument('--structural-tsv', action='store_true')
    out.add_argument('--membership-tsv', action='store_true')
    args = parser.parse_args()
    try:
        report = audit(args.log.read(), args.strict, args.strict_grammars, args.strict_typing,
                       args.strict_structure, args.strict_global, args.strict_closures, args.strict_dl)
    except (OSError, ValueError, KeyError, ET.ParseError) as exc:
        report = dict(errors=[str(exc)])
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    elif args.tsv or args.grammar_tsv or args.typing_tsv or args.structural_tsv or args.membership_tsv:
        if not report['errors']:
            if args.membership_tsv:
                write_membership(report, sys.stdout)
            elif args.structural_tsv:
                write_structure(report, sys.stdout)
            elif args.typing_tsv:
                write_typing(report, sys.stdout)
            elif args.grammar_tsv:
                write_grammars(report, sys.stdout)
            else:
                write_tsv(report, sys.stdout)
    elif 'all' in report:
        print('OWL 2 Direct DL logical readings on the joint map. No conformance claim.')
        print('Input roles', report['documents'])
        print('§5.8 typing and declaration checks by document', report['typing'])
        print('Family checks and version conventions by document', report['structure'])
        print('Selected families on the joint map under grammar laws', report['membership'])
        for group, s in [('all', report['all']), ('Approved', report['approved']), *report['bySyntax'].items()]:
            print(f"{group} | {s['credited']}/{s['total']} supported with scope checked | {s['scope']}")
            if group not in FORMS:
                print(f"{group} | {s['anyNormative']}/{s['tasks']} any form, {s['allNormative']}/{s['tasks']} every form")
            t = s['typing']
            print(f"{group} | mandatory typing {t['everyForm']}/{s['tasks']} tasks in every form, "
                  f"{t['withGrammarAndLabel']} also supported with scope under grammar laws")
            g = s['grammars']
            for lang, counts in s['membership'].items():
                print(f"{group} | {lang} certified {counts['everyForm']}/{s['tasks']} tasks in every form, "
                      f"{counts['withGrammarAndLabel']} also supported under grammar laws")
            for field, title in [('globals', '§11.2'), ('closures', 'axiom closures'),
                                 ('structure', 'eleven structural checks')]:
                family = s[field]
                print(f"{group} | {title} {family['everyForm']}/{s['tasks']} tasks in every form, "
                      f"{family['withGrammarAndLabel']} also supported with scope under grammar laws")
            print(f"{group} | with XML and XSD grammar laws {g['credited']}/{g['total']} pairs, "
                  f"{g['allNormative']}/{g['tasks']} tasks in every form")
        for r in report['readings']:
            if r['scope'] in ('conditional', 'unsupported', 'outside') or r['verdict'] == 'rejected':
                print(f"{r['syntax']} {r['id']} {r['type']} | scope {r['scope']} | "
                      f"answer {r['answerOutcome']} | credit {r['credited']} | with grammars {r['grammarCredited']}")
    if not args.json:
        for error in report['errors']:
            print('ERROR  ' + error, file=sys.stderr)
    return int(bool(report['errors']))


if __name__ == '__main__':
    sys.exit(main())
