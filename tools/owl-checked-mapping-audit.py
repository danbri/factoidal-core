#!/usr/bin/env python3
"""Check the Direct DL replay under each reading of OWL 2 Mapping Table 5.

Compare each RDF/XML role with the source availability and obstruction
tables. Check the two mapped documents with failed structural arity
against the catalogue XML. Check the Functional Syntax findings against
the written prefix declarations and mandatory typing of each required
document. Preserve structural answers and entailment model obligations
on unchanged inputs.

The JSON "functional" field records each required role. "names" and
"typing" exclude a reading under either datatype policy. "xml" records
rejected XML literal evidence and counts as an error only under the
fragment laws. "open" records no exclusion and preserves the baseline.

The audit checks the reported evidence. Lean checks the underlying proofs.
Use --strict to require every form of every task to match in all modes.
"""
import argparse
import csv
import json
import runpy
import sys
import xml.etree.ElementTree as ET
from collections import Counter, defaultdict
from pathlib import Path

STRUCTURAL = runpy.run_path(str(Path(__file__).with_name('owl-structural-audit.py')))
CATALOGUE = STRUCTURAL['CATALOGUE']
BASELINE = STRUCTURAL['TABLE']
TABLE = BASELINE.with_name('owl-checked-mapping.tsv')
FUNCTIONAL = BASELINE.with_name('owl-checked-functional.tsv')
TYPING = BASELINE.with_name('owl-direct-typing.tsv')
BLOCKED = BASELINE.with_name('owl-direct-blocked.tsv')
MEMBERSHIP = BASELINE.with_name('owl-direct-membership.tsv')
HEADER = 'id\ttype\tstatus\ttable5\tpremise\tgoal\tuniversal\tmodelUniversal\tfragments\tmodelFragments\tiri'
FS_HEADER = 'id\ttype\tstatus\tpremiseStrict\tgoalStrict\tpremiseTolerant\tgoalTolerant\tiri'
TYPING_HEADER = 'id\tsyntax\trole\tstatus\ttyped\tcovered\tcompatible\tconsistentDeclarations\tiri'
BLOCK_HEADER = 'id\ttype\tstatus\tpremise\tconclusion\tnonConclusion\tiriOrBlank\tanyObject\tfunctional\tiri'
READINGS = ('iriOrBlank', 'anyObject')
GOALS = {'PositiveEntailmentTest': 'conclusion', 'NegativeEntailmentTest': 'nonConclusion'}
REASONS = {'syntax', 'assignment', 'blankNode', 'list', 'listNoSequence', 'missingHeader',
           'ambiguousHeader', 'importHeader', 'classAssignment', 'anonymousPropertyType'}
ERROR_STATES = REASONS | {'mappedArity'}
PRIORITY = ('disagreements', 'errors', 'unpaired', 'unknown', 'matches')


def records(table, header):
    lines = table.splitlines()
    if not lines or lines[0] != header:
        raise ValueError(f'Missing or malformed header, expected {header}')
    count = len(header.split('\t'))
    # The membership table quotes embedded JSON using the TSV dialect.
    try:
        for n, fields in enumerate(csv.reader(lines[1:], delimiter='\t', strict=True), 2):
            if len(fields) != count:
                raise ValueError(f'Malformed row {n}, expected {count} fields')
            yield fields
    except csv.Error as exc:
        raise ValueError(f'Malformed TSV quoting: {exc}') from exc


def used_roles(task):
    return ('premise', GOALS[task]) if task in GOALS else ('premise',)


def documents_for(required):
    return {(iri, syntax, role): meta[:2] for (iri, task, syntax), meta in required.items()
            for role in used_roles(task)}


def document_evidence(required, membership):
    """Keep the original DL membership labels separate from the new replay."""
    documents = documents_for(required)
    evidence = {}
    rejected_xml = set()
    header = ('id\tsyntax\trole\tstatus\tkeys\tDL\tEL\tQL\tRL\tmandatory\tlogicalGrammar\trejectedXml\t'
              'annotationGrammar\tannotations\tELRestrictions\tQLRestrictions\tRLRestrictions\tiri')
    for fields in records(membership, header):
        ident, syntax, role, status, keys, dl, _el, _ql, _rl, mandatory, grammar, raw, *_, iri = fields
        doc = iri, syntax, role
        if documents.get(doc) != (ident, status) or doc in evidence:
            raise ValueError(f'Unexpected or duplicate membership document {doc}')
        # Even an excluded DL candidate can have a CP1–5 source.
        if dl == 'unavailable':
            valid = not any((keys, mandatory, grammar, raw))
        else:
            valid = dl in ('certified', 'excluded') and keys.isdecimal() and int(keys) > 0
            rejected = json.loads(raw)
            if (not {mandatory, grammar} <= {'True', 'False'}
                    or not isinstance(rejected, list) or not all(isinstance(x, str) for x in rejected)
                    or (rejected and grammar != 'False')
                    or (dl == 'excluded') != (mandatory == 'False' or bool(rejected))):
                raise ValueError(f'Inconsistent rejected XML literal evidence for {doc}')
            if rejected:
                rejected_xml.add(doc)
        if not valid:
            raise ValueError(f'Inconsistent source availability for {doc}')
        evidence[doc] = dl
    if evidence.keys() != documents.keys():
        raise ValueError('Missing membership documents')
    return evidence, rejected_xml


def typing_evidence(required, evidence, typing):
    """Check §5.8.1 independently of the optional §5.8.2 declaration test."""
    documents = documents_for(required)
    typed = {}
    for ident, syntax, role, status, ok, covered, compatible, consistent, iri in records(typing, TYPING_HEADER):
        doc = iri, syntax, role
        if documents.get(doc) != (ident, status) or doc in typed:
            raise ValueError(f'Unexpected or duplicate typing document {doc}')
        if evidence[doc] == 'unavailable':
            if (ok, covered, compatible, consistent) != ('unavailable', '', '', ''):
                raise ValueError(f'Typing without a source for {doc}')
            typed[doc] = None
        else:
            if (not {ok, covered, compatible, consistent} <= {'True', 'False'}
                    or (ok == 'True') != (covered == compatible == 'True')
                    or (consistent == 'True' and covered == 'False')
                    or (ok == 'False' and evidence[doc] != 'excluded')):
                raise ValueError(f'Contradictory typing evidence for {doc}')
            typed[doc] = ok == 'True'
    if typed.keys() != documents.keys():
        raise ValueError('Missing typing documents')
    return typed


def prefix_blocked(header, mode):
    return header == 'invalid' or (header == 'tolerant' and mode == 'strict')


def functional_states(required, cases, typed, rejected_xml, table):
    """Compare both policies by role before combining any task results."""
    keys = {key for key in required if key[2] == 'FUNCTIONAL'}
    headers = {}
    for iri in {key[0] for key in keys}:
        # fsHeaders follows catalogue order, independently of the order of tasks.
        roles = ['premise'] + [GOALS[t] for t in STRUCTURAL['ENTAILMENTS'] if (iri, t, 'FUNCTIONAL') in keys]
        headers[iri] = dict(zip(roles, cases[iri]['fsHeaders'], strict=True))
    states = {mode: {} for mode in STRUCTURAL['PREFIX_MODES']}
    for ident, task, status, ps, gs, pt, gt, iri in records(table, FS_HEADER):
        key = iri, task, 'FUNCTIONAL'
        if key not in keys or key in states['strict'] or required[key][:2] != (ident, status):
            raise ValueError(f'Unexpected, duplicate or mislabelled Functional task {key}')
        for mode, finding in [('strict', (ps, gs)), ('tolerant', (pt, gt))]:
            expected = {}
            for role in used_roles(task):
                # The pinned catalogue's non-strict headers have explicit
                # name violations. A general parser failure proves no such fact.
                if prefix_blocked(headers[iri][role], mode):
                    expected[role] = 'names'
                elif typed[iri, 'FUNCTIONAL', role] is False:
                    expected[role] = 'typing'
                elif (iri, 'FUNCTIONAL', role) in rejected_xml:
                    expected[role] = 'xml'
                else:
                    expected[role] = 'open'
            if finding != (expected['premise'], expected.get(GOALS.get(task), 'n/a')):
                raise ValueError(f'Wrong {mode} Functional role findings for {key}, expected {expected}')
            states[mode][key] = expected
    if states['strict'].keys() != keys:
        raise ValueError('Missing Functional tasks')
    return states


def arity_documents(tree):
    """Check the pinned XML witnesses for CP6, independently of the replay.

    These checks identify the fixtures. Lean must still prove that every
    permitted mapping has the offending axiom under each Table 5 reading.
    """
    rdf, owl, test = CATALOGUE['R'], CATALOGUE['O'], CATALOGUE['T']
    witnesses = {'WebOnt-I5.26-009': 'conclusion', 'WebOnt-description-logic-206': 'premise'}
    documents = set()
    for case in tree.findall(test + 'TestCase'):
        ident = case.findtext(test + 'identifier')
        if ident not in witnesses:
            continue
        role = witnesses[ident]
        field = test + 'rdfXml' + role.capitalize() + 'Ontology'
        sources = case.findall(field)
        if len(sources) != 1 or not sources[0].text:
            raise ValueError(f'Missing or repeated arity source for {ident} {role}')
        root = ET.fromstring(sources[0].text)
        if root.tag != rdf + 'RDF' or root.find('.//' + owl + 'imports') is not None:
            raise ValueError(f'Expected standalone RDF/XML for {ident} {role}')
        if role == 'conclusion':
            # The restriction is both ends of one equivalentClass edge.
            valid = any(node.get(rdf + 'nodeID')
                        and node.get(rdf + 'nodeID') == edge.get(rdf + 'nodeID')
                        and prop.get(rdf + 'about') == 'premises009#p'
                        and minimum.text == '1'
                        and minimum.get(rdf + 'datatype') == 'http://www.w3.org/2001/XMLSchema#int'
                        for node in root.findall(owl + 'Restriction')
                        for edge in node.findall(owl + 'equivalentClass')
                        for prop in node.findall(owl + 'onProperty/' + owl + 'ObjectProperty')
                        for minimum in node.findall(owl + 'minCardinality'))
        else:
            # Two list positions, one distinct named class in each pair.
            base = 'http://oiled.man.example.net/test#'
            path = '/'.join(owl + n for n in ('equivalentClass', 'Class', 'intersectionOf'))
            repeated = [node.get(rdf + 'about') for node in root.findall(owl + 'Class')
                        for pair in node.findall(path)
                        if pair.get(rdf + 'parseType') == 'Collection' and len(pair) == 2
                        and all(x.tag == owl + 'Class' and x.get(rdf + 'about') == base + 'TOP' for x in pair)]
            names = ('C40', 'C62', 'C84', 'C88', 'C114', 'C136')
            valid = Counter(repeated) == Counter(base + name for name in names)
        if not valid:
            raise ValueError(f'Changed XML arity witness for {ident} {role}')
        documents.add((case.attrib[rdf + 'about'], role))
    if len(documents) != len(witnesses):
        raise ValueError('Missing XML arity witnesses')
    return documents


def source_states(required, evidence, blocked, arity):
    """Join role-level mapping evidence to each task which needs that role."""
    roles = {key: used_roles(key[1]) for key in required if key[2] == 'RDFXML'}
    sources = {(iri, role): 'unknown' if dl == 'unavailable' else 'mapped'
               for (iri, syntax, role), dl in evidence.items() if syntax == 'RDFXML'}
    # A DL exclusion alone does not prove a CP6 obstruction. Conversely,
    # each reported arity failure must have a mapped, excluded source.
    for iri, role in arity:
        if evidence.get((iri, 'RDFXML', role)) != 'excluded':
            raise ValueError(f'Expected excluded DL source for arity failure {iri} {role}')
        sources[iri, role] = 'mappedArity'
    reasons = {}
    recovered = set()
    for ident, task, status, premise, conclusion, negative, narrow, broad, fs, iri in records(blocked, BLOCK_HEADER):
        key = iri, task, 'RDFXML'
        if key not in roles or key in reasons or required[key][:2] != (ident, status):
            raise ValueError(f'Unexpected or duplicate blocked task {key}')
        findings = {r: s for r, s in zip(('premise', 'conclusion', 'nonConclusion'),
                                         (premise, conclusion, negative)) if s}
        if not findings or not findings.keys() <= set(roles[key]) or not set(findings.values()) <= REASONS:
            raise ValueError(f'Wrong obstruction or goal direction for {key}')
        if any(sources[iri, role] != 'unknown' for role in findings):
            raise ValueError(f'Obstruction on a mapped role for {key}')
        alternative = 'list' in findings.values()
        if alternative:
            if ident != 'WebOnt-oneOf-004' or findings != {'premise': 'list'} or status != 'Approved':
                raise ValueError(f'Unexpected Table 5 exception for {key}')
            recovered.add(task)
        functional = 'correct' if (iri, task, 'FUNCTIONAL') in required else ''
        if (narrow, broad, fs) != ('blocked', 'correct' if alternative else 'blocked', functional):
            raise ValueError(f'Wrong reading or normative form in obstruction table for {key}')
        reasons[key] = findings
    if len(reasons) != 20 or sum(map(len, reasons.values())) != 21:
        raise ValueError('Expected 21 obstructed task roles across 20 RDF/XML tasks')
    if recovered != {'ConsistencyTest', 'PositiveEntailmentTest'}:
        raise ValueError('Missing WebOnt-oneOf-004 Table 5 comparison')

    states = {}
    for key, needed in roles.items():
        docs = {r: sources[key[0], r] for r in needed}
        docs.update(reasons.get(key, {}))
        premise = docs['premise']
        goal = docs[needed[1]] if len(needed) == 2 else 'n/a'
        states[key, 'iriOrBlank'] = premise, goal
        # A missing list sequence still obstructs both readings.
        states[key, 'anyObject'] = ('mapped' if premise == 'list' else premise), goal
    return states


def validated_rows(required, table, baseline, states):
    functional = {k: row for k, row in baseline.items() if k[2] == 'FUNCTIONAL'}
    rows = {reading: functional.copy() for reading in READINGS}
    for ident, task, status, reading, premise, goal, direct, model, extra, extra_model, iri in records(table, HEADER):
        key = iri, task, 'RDFXML'
        if (key, reading) not in states or key in rows[reading]:
            raise ValueError(f'Unexpected or duplicate mapping row {key} {reading}')
        if required[key][:2] != (ident, status) or states[key, reading] != (premise, goal):
            raise ValueError(f'Wrong metadata or mapping state for {key} {reading}')
        pairs = {'universal': (direct, model), 'fragments': (extra, extra_model)}
        if {premise, goal} & ERROR_STATES:
            if set(baseline[key].values()) != {('unknown', 'n/a')} or set(pairs.values()) != {('error', 'n/a')}:
                raise ValueError(f'Blocked task must change from unknown to error for {key} {reading}')
        elif 'unknown' in (premise, goal) and set(pairs.values()) != {('unknown', 'n/a')}:
            raise ValueError(f'Answer without a mapped source for {key} {reading}')
        elif reading == 'anyObject' and states[key, 'iriOrBlank'][0] == 'list':
            # The positive entailment also needs a model of the premise.
            side = 'true' if task == 'PositiveEntailmentTest' else 'n/a'
            if set(pairs.values()) != {('true', side)}:
                raise ValueError(f'Lost WebOnt-oneOf-004 answer or model for {key}')
        elif pairs != baseline[key]:
            raise ValueError(f'Changed structural answer or side model for {key} {reading}')
        rows[reading][key] = pairs
    for reading in READINGS:
        if rows[reading].keys() != required.keys():
            raise ValueError(f'Missing {reading} mapping rows {sorted(required.keys() - rows[reading].keys())}')
    return rows


def score(required, rows, policy, prefix_mode, approved, functional):
    tasks, forms = defaultdict(dict), defaultdict(Counter)
    exclusions = {'names', 'typing'}
    if policy == 'fragments':
        exclusions.add('xml')
    for (iri, task, syntax), pairs in rows.items():
        _, status, prefix = required[iri, task, syntax]
        if approved and status != 'Approved':
            continue
        answer, model = pairs[policy]
        blocked = prefix_blocked(prefix, prefix_mode)
        if blocked:
            forms[syntax]['prefixBlocked'] += 1
        findings = functional[iri, task, syntax].values() if syntax == 'FUNCTIONAL' else ()
        if answer == 'error' or exclusions.intersection(findings):
            result = 'errors'
        elif blocked:
            result = 'unknown'
        else:
            result = STRUCTURAL['outcome'](task, answer, model)
        forms[syntax][result] += 1
        tasks[iri, task][syntax] = result

    # A match on another normative form counts towards "any" even when
    # this form had an error. Preserve the error in the partition by task.
    counts = Counter()
    outstanding = []
    for (iri, task), results in sorted(tasks.items()):
        outcome = min(results.values(), key=PRIORITY.index)
        counts[outcome] += 1
        if outcome != 'matches':
            ident, status, _ = required[iri, task, next(iter(results))]
            outstanding.append(dict(iri=iri, id=ident, type=task, status=status,
                                    outcome=outcome, forms=results))
    by_syntax = {syntax: dict(total=sum(c[k] for k in PRIORITY), prefixBlocked=c['prefixBlocked'],
                              **{k: c[k] for k in PRIORITY}) for syntax, c in forms.items()}
    return dict(total=len(tasks), every=counts['matches'], any=sum('matches' in r.values() for r in tasks.values()),
                disagreements=counts['disagreements'], errors=counts['errors'], unpaired=counts['unpaired'],
                unknown=counts['unknown'], bySyntax=by_syntax, outstanding=outstanding)


def annotate(group, reading, required, evidence, states, functional):
    """Preserve the per-form evidence even when another form matched."""
    for entry in group['outstanding']:
        iri, task = entry['iri'], entry['type']
        roles = used_roles(task)
        entry['baselineDL'] = {
            form: {role: evidence[iri, form, role] for role in roles}
            for form in entry['forms']}
        if 'RDFXML' in entry['forms']:
            entry['mapping'] = dict(zip(roles, states[(iri, task, 'RDFXML'), reading]))
        if 'FUNCTIONAL' in entry['forms']:
            entry['prefix'] = required[iri, task, 'FUNCTIONAL'][2]
            entry['functional'] = functional[iri, task, 'FUNCTIONAL']


def reconcile(census, table, structural, membership, blocked, typing, functional):
    required = STRUCTURAL['inventory'](census)
    baseline = STRUCTURAL['validated_rows'](required, structural)
    evidence, rejected_xml = document_evidence(required, membership)
    typed = typing_evidence(required, evidence, typing)
    fs = functional_states(required, census['cases'], typed, rejected_xml, functional)
    arity = arity_documents(ET.parse(CATALOGUE['DEFAULT'] / 'all.rdf'))
    states = source_states(required, evidence, blocked, arity)
    rows = validated_rows(required, table, baseline, states)
    report = {}
    for reading in READINGS:
        report[reading] = {}
        for policy in STRUCTURAL['POLICIES']:
            report[reading][policy] = {}
            for prefix in STRUCTURAL['PREFIX_MODES']:
                groups = {group: score(required, rows[reading], policy, prefix, group == 'approved', fs[prefix])
                          for group in ('all', 'approved')}
                for group in groups.values():
                    annotate(group, reading, required, evidence, states, fs[prefix])
                report[reading][policy][prefix] = groups
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--table', type=Path, default=TABLE)
    parser.add_argument('--functional-table', type=Path, default=FUNCTIONAL)
    parser.add_argument('--json', action='store_true', help='Include each outstanding task and its inputs')
    parser.add_argument('--strict', action='store_true', help='Require every normative form to match')
    args = parser.parse_args()
    try:
        census = CATALOGUE['audit'](CATALOGUE['DEFAULT'])
        tables = (args.table, BASELINE, MEMBERSHIP, BLOCKED, TYPING, args.functional_table)
        report = reconcile(census, *(p.read_text(encoding='utf-8') for p in tables))
    except (ET.ParseError, OSError, KeyError, ValueError) as exc:
        print(f'ERROR  {exc}', file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        for reading, policies in report.items():
            for policy, modes in policies.items():
                for prefix, groups in modes.items():
                    for group, r in groups.items():
                        noun = 'disagreement' if r['disagreements'] == 1 else 'disagreements'
                        print(f"Direct DL {reading}, {policy}, {prefix} prefixes, {group}  "
                              f"{r['every']}/{r['total']} every form, {r['any']} at least one form, "
                              f"{r['errors']} errors, {r['disagreements']} {noun}, "
                              f"{r['unpaired']} unpaired, {r['unknown']} unknown")
    return int(args.strict and any(g['all']['every'] != g['all']['total'] for ps in report.values()
                                   for modes in ps.values() for g in modes.values()))


if __name__ == '__main__':
    sys.exit(main())
