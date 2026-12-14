#!/usr/bin/env python3
"""Reconcile an OWL mapping and family log with the pinned W3C catalogue.

Run python3 tools/owl-family-audit.py --log PATH_OR_DASH [--json].
Checks the emitted document provenance, availability, evidence polarity
and scores. Lean checks the proofs. The XML inspection here is specific
to the pinned all.rdf export and performs no network retrieval.

OWL 2 Conformance §3.2.7 and Structural Specification §3.6
https://www.w3.org/TR/2012/REC-owl2-conformance-20121211/
https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/
"""
import argparse
import json
import runpy
import sys
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path
from urllib.parse import urldefrag, urljoin

CATALOGUE = runpy.run_path(str(Path(__file__).with_name('owl-catalogue-audit.py')))
DEFAULT = CATALOGUE['DEFAULT']
R, O, T, BASE = (CATALOGUE[k] for k in ('R', 'O', 'T', 'BASE'))
XML_BASE = '{http://www.w3.org/XML/1998/namespace}base'
ROLES = ('premise', 'conclusion', 'nonConclusion', 'input')
IMPORT_ROLES = {
    ('WebOnt-imports-' + n, 'input') for n in ('004', '005', '006', '007', '008', '013', '014')
} | {
    ('WebOnt-imports-' + n, 'premise') for n in ('001', '003', '011', '012')
} | {
    ('WebOnt-miscellaneous-' + n, 'premise') for n in ('001', '002', '011')
}
# Hand counts for the small import examples, including the root.
# For 013 the headerless include supplies the only axiom.
AXIOMS = {'WebOnt-imports-' + n: size for n, size in
          [('005', 3), ('006', 2), ('007', 4), ('011', 4), ('013', 1)]}
PATH_EVIDENCE = 'L4Factoidal.OWL.Mapping.Inheritance.check'


def _references(root):
    """The pinned imports are resource attributes or nested ontology nodes."""
    targets = set()
    for elem in root.iter():
        if O + 'imports' in elem.attrib:
            raise ValueError('Unexpected owl:imports property attribute')
        if elem.tag != O + 'imports':
            continue
        if not len(elem) and R + 'resource' in elem.attrib:
            target = elem.attrib[R + 'resource']
        elif len(elem) == 1 and elem[0].tag == O + 'Ontology':
            target = elem[0].attrib[R + 'about']
        else:
            raise ValueError('Unexpected owl:imports shape')
        # All importing fixtures supply an absolute root xml:base.
        targets.add(urljoin(urldefrag(root.attrib[XML_BASE]).url, target))
    return sorted(targets)


def _wrappers(root):
    """Check each wrapper independently, including repeated descriptions."""
    records, docs, repeated = {}, {}, []
    for node in root.findall(O + 'Thing'):
        key = node.attrib[R + 'about']
        fields = CATALOGUE['fields'](node)
        if key in records:
            if records[key] != fields:
                raise ValueError(f'Conflicting wrapper records for {key}')
            repeated.append(key)
            continue
        records[key] = fields
        if (sorted(n.tag for n in node) != sorted(T + tag for tag in
                ('normativeSyntax', 'importedOntologyIRI', 'rdfXmlInputOntology'))
                or node.find(T + 'normativeSyntax').get(R + 'resource') != BASE + 'RDFXML'):
            raise ValueError(f'Expected one normative RDF/XML input on wrapper {key}')
        location = node.find(T + 'importedOntologyIRI').get(R + 'resource')
        source = node.findtext(T + 'rdfXmlInputOntology')
        if not location or not source or any(d['iri'] == location for d in docs.values()):
            raise ValueError(f'Missing input or invalid wrapper location for {key}')
        xml = ET.fromstring(source)
        if urldefrag(xml.attrib[XML_BASE]).url != location:
            raise ValueError(f'Unexpected wrapper base for {key}')
        docs[key] = dict(iri=location, imports=_references(xml),
                         headers=len(list(xml.iter(O + 'Ontology'))))
    if len(docs) != 14 or len(set(repeated)) != 2 or len(repeated) != 2:
        raise ValueError('Expected 14 distinct wrappers and two identical repetitions')
    return docs


def _closure(targets, links, wrappers):
    """Follow only linked locations, counting headerless includes separately.

    This checks the reachable keys of the pinned fixtures. No included
    document here contains further import statements.
    """
    available = {wrappers[k]['iri']: wrappers[k] for k in links}
    todo = list(targets)
    seen, imports, includes, unresolved = set(), [], [], []
    while todo:
        iri = todo.pop()
        if iri in seen:
            continue
        seen.add(iri)
        doc = available.get(iri)
        if doc is None:
            unresolved.append(iri)
        elif doc['headers']:
            imports.append(iri)
            todo.extend(doc['imports'])
        else:
            if doc['imports']:
                raise ValueError(f'Unexpected nested include in {iri}')
            includes.append(iri)
    return dict(targets=targets, imports=sorted(imports), includes=sorted(includes),
                unresolved=sorted(unresolved))


def inventory(directory):
    root = ET.parse(directory / 'all.rdf')
    wrappers = _wrappers(root)
    links, details, roles = {}, {}, set()
    for node in root.findall(T + 'TestCase'):
        iri = node.attrib[R + 'about']
        refs = [x.attrib[R + 'resource'] for x in node.findall(T + 'importedOntology')]
        if len(set(refs)) != len(refs) or not set(refs) <= wrappers.keys():
            raise ValueError(f'Invalid wrapper links for {iri}')
        links[iri] = refs
        syntax = node.findall(T + 'normativeSyntax')
        if not any(x.get(R + 'resource') == BASE + 'RDFXML' for x in syntax):
            continue
        for role in ROLES:
            field = T + 'rdfXml' + role[0].upper() + role[1:] + 'Ontology'
            for n in node.findall(field):
                # A wrapper link alone is not an import. In particular the
                # non-entailment control WebOnt-imports-002 has no imports.
                targets = _references(ET.fromstring(n.text or ''))
                if targets:
                    roles.add((node.findtext(T + 'identifier'), role))
                    details[iri, role] = _closure(targets, refs, wrappers)
    if roles != IMPORT_ROLES or len(details) != 14:
        raise ValueError(f'Unexpected import-bearing roles {roles ^ IMPORT_ROLES}')
    if set(wrappers) != {k for refs in links.values() for k in refs}:
        raise ValueError('Unlinked wrapper')
    return wrappers, links, details


def _document(row, prior, links, detail):
    if row.keys() != {'id', 'iri', 'role', 'route', 'keys', 'axioms', 'reason', 'wrappers'}:
        raise ValueError('Invalid document fields')
    if row['wrappers'] != links:
        raise ValueError('Wrapper links differ from catalogue')
    route = 'imports' if detail else 'syntax' if prior['status'] == 'syntax' else 'standalone'
    if row['route'] != route:
        raise ValueError(f'Expected {route} route')
    keys, axioms, reason = row['keys'], row['axioms'], row['reason']
    if reason is None:
        if type(keys) is not int or keys < 1 or type(axioms) is not int or axioms < 0:
            raise ValueError('Invalid document or axiom count')
    elif not (isinstance(reason, str) and reason.strip() and keys is None and axioms is None):
        raise ValueError('Invalid refusal')
    if detail:
        if prior['status'] == 'syntax' or prior['mapped'] is not None:
            raise ValueError('Import-bearing input disagrees with prior standalone stream')
        if reason is None:
            if detail['unresolved'] or keys != 1 + len(detail['imports']):
                raise ValueError('Reachable keys disagree with linked import locations')
            if row['id'] in AXIOMS and axioms != AXIOMS[row['id']]:
                raise ValueError('Wrong written axiom count for import example')
    else:
        expected = (1, prior['mapped']['axioms']) if prior['mapped'] is not None else (None, None)
        if (keys, axioms) != expected:
            raise ValueError('Standalone result differs from prior mapping')


def _direct(row, case, available, certificates, unknown):
    iri, task = row['iri'], row['type']
    expected = task in ('ConsistencyTest', 'PositiveEntailmentTest')
    status = next((s for s in ('Approved', 'Proposed', 'Extracredit') if s in case['status']), 'other')
    if (row.keys() != {'id', 'iri', 'type', 'status', 'expected', 'answer', 'mapped', 'evidence'}
            or row['expected'] is not expected or row['status'] != status
            or not isinstance(row['evidence'], str)):
        raise ValueError('Invalid Direct metadata')
    goal = {'PositiveEntailmentTest': 'conclusion', 'NegativeEntailmentTest': 'nonConclusion'}
    reason = None
    if 'RDFXML' not in case['normativeSyntax']:
        reason = 'no normative RDF/XML'
    elif (iri, 'premise') not in available:
        reason = 'premise outside mapping fragment'
    elif task in goal and (iri, goal[task]) not in available:
        reason = 'goal outside mapping fragment'
    if row['mapped'] is not (reason is None):
        raise ValueError('Mapping availability mismatch')
    term, answer = row['evidence'], row['answer']
    certified, required = certificates.get(term, (None, None))
    if answer is None and term == (reason or unknown):
        outcome = 'unknown'
    elif reason is None and certified == task and answer is expected:
        outcome = 'correct'
    else:
        outcome = 'wrong'
    label = 'Inheritance.check' if term == PATH_EVIDENCE else term.rsplit('.', 1)[-1]
    return dict(row, outcome=outcome, evidence=label, requiredMap=required)


def reconcile_family(census, log_text, directory=DEFAULT):
    prior = CATALOGUE['reconcile_mapping'](census, log_text, directory)
    errors = list(prior['errors'])
    wrappers, links, details = inventory(directory)
    old = {(d['iri'], d['role']): d for d in prior['documents']}
    tasks = {(iri, task) for iri, c in census['cases'].items() if 'DIRECT' in c['semantics']
             and 'DL' in c['species'] for task in c['units']}
    docs, direct, scores = {}, {}, []
    streams = {'FAMILY-UNIT': ('role', old.keys(), docs), 'FAMILY-DIRECT': ('type', tasks, direct)}
    for n, raw in enumerate(log_text.splitlines(), 1):
        line = raw.strip()
        if line.startswith(('Family mapping available', 'FAMILY DIRECT', 'Checked mapping for ')):
            scores.append(line)
        if not line.startswith('FAMILY-'):
            continue
        marker, _, payload = line.partition(' ')
        try:
            if marker not in streams:
                raise ValueError('Unknown family stream')
            row = json.loads(payload, object_pairs_hook=CATALOGUE['_unique_fields'])
            if not isinstance(row, dict):
                raise ValueError('Expected a JSON object')
            field, expected, seen = streams[marker]
            key = row.get('iri'), row.get(field)
            if not all(isinstance(k, str) for k in key) or key not in expected or key in seen:
                raise ValueError(f'Unexpected or duplicate key {key}')
            if row.get('id') != census['cases'][key[0]]['id']:
                raise ValueError(f'Identifier differs from catalogue for {key}')
            if field == 'role':
                _document(row, old[key], links[key[0]], details.get(key))
            seen[key] = row
        except ValueError as exc:
            errors.append(f'{marker} line {n}: {exc}')
    for marker, (_, expected, seen) in streams.items():
        for key in sorted(expected - seen.keys()):
            errors.append(f'Missing {marker} {key}')

    available = {k for k, d in docs.items() if d['reason'] is None}
    general, _, certificates = CATALOGUE['_certificates']()
    certificates[PATH_EVIDENCE] = ('PositiveEntailmentTest', 'arbitrary')
    established = {(u['iri'], u['type']): u for u in prior['units'] if u['outcome'] == 'correct'}
    units = []
    for (iri, task), row in direct.items():
        try:
            unit = _direct(row, census['cases'][iri], available, certificates, general + 'unknown')
            units.append(unit)
            # The family client reuses every definite standalone proof.
            old_unit = established.get((iri, task))
            if old_unit and any(old_unit[k] != unit[k] for k in ('answer', 'evidence', 'requiredMap')):
                errors.append(f'Lost standalone evidence for {iri} {task}')
            if unit['outcome'] == 'wrong':
                errors.append(f'Wrong family answer or evidence for {iri} {task}')
        except ValueError as exc:
            errors.append(f'FAMILY-DIRECT {iri} {task}: {exc}')
    mapped = sum(u['mapped'] for u in units)
    total = CATALOGUE['_direct_score'](units)
    approved = CATALOGUE['_direct_score'](u for u in units if u['status'] == 'Approved')
    imported_count = len(available & details.keys())
    required = [f"Checked mapping for {imported_count}/{len(details)} import-bearing documents",
                f"Family mapping available for {mapped}/{total['total']} Direct DL tasks"]
    for suffix, s in [('', total), (' Approved', approved)]:
        required.append((f'FAMILY DIRECT DL{suffix}: ' +
                         '{correct} correct, {wrong} wrong, {unknown} unknown, {error} error '
                         '(out of {total})').format(**s))
    if sorted(scores) != sorted(required):
        errors.append('Family Direct scores differ from per-task rows')
    by_map = Counter(u['requiredMap'] for u in units if u['outcome'] == 'correct')
    routes = Counter(d['route'] for d in docs.values())
    summary = dict(inputs=len(docs), mapped=len(available), routes=dict(routes),
                   mappedImports=imported_count)
    imported = [dict(docs[k], **info) for k, info in details.items() if k in docs]
    import_cases = {iri for iri, _ in details}
    return dict(all=total, approved=approved, mapped=mapped, correctByRequiredMap=dict(by_map),
                documentSummary=summary, documents=list(docs.values()), units=units,
                wrappers=wrappers, importDocuments=imported,
                importUnits=[u for u in units if u['iri'] in import_cases], errors=errors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log', type=argparse.FileType('r', encoding='utf-8'), required=True)
    parser.add_argument('--json', action='store_true')
    args = parser.parse_args()
    try:
        report = reconcile_family(CATALOGUE['audit'](DEFAULT), args.log.read())
    except (ET.ParseError, OSError, KeyError, ValueError) as exc:
        report = {'errors': [str(exc)]}
    if args.json:
        print(json.dumps(report, sort_keys=True, indent=2))
    else:
        if 'documents' in report:
            print(f"Checked {len(report['documents'])} RDF/XML documents and "
                  f"{len(report['units'])} family Direct DL results against all.rdf")
        for error in report['errors']:
            print('ERROR  ' + error, file=sys.stderr)
    return int(bool(report['errors']))


if __name__ == '__main__':
    sys.exit(main())
