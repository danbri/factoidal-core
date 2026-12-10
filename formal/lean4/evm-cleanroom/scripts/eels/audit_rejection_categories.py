#!/usr/bin/env python3
"""Audit rejection labels in scoreboard evidence, not Ethereum semantics."""
import argparse
import collections
import gzip
import json
import zipfile

PREFIX = 'TransactionException.'
# Source-connected candidate label correspondence, not an independent oracle.
LABELS = {
    'below-intrinsic-gas': ('INTRINSIC_GAS_TOO_LOW',),
    'insufficient-upfront-balance': ('INSUFFICIENT_ACCOUNT_FUNDS',),
    'below-calldata-floor': ('INTRINSIC_GAS_BELOW_FLOOR_GAS_COST',),
    'invalid-signature': ('INVALID_SIGNATURE_VRS',),
    'chain-id-mismatch': ('INVALID_CHAINID',),
    'price-below-base-fee': ('INSUFFICIENT_MAX_FEE_PER_GAS',),
    'sender-has-code': ('SENDER_NOT_EOA',),
    'gas-limit-above-cap': ('GAS_LIMIT_EXCEEDS_MAXIMUM',),
    'invalid-versioned-hash': ('TYPE_3_TX_INVALID_BLOB_VERSIONED_HASH',),
    'invalid-sender-nonce': ('NONCE_IS_MAX', 'NONCE_MISMATCH_TOO_LOW', 'NONCE_MISMATCH_TOO_HIGH'),
    'block-gas-exhausted': ('GAS_ALLOWANCE_EXCEEDED',),
    'priority-exceeds-fee-cap': ('PRIORITY_GREATER_THAN_MAX_FEE_PER_GAS',),
    'signed-envelope:blob-creation': ('TYPE_3_TX_CONTRACT_CREATION',),
    'missing-blob': ('TYPE_3_TX_ZERO_BLOBS',),
    'blob-cap-below-current-fee': ('INSUFFICIENT_MAX_FEE_PER_BLOB_GAS',),
    'too-many-blobs': ('TYPE_3_TX_MAX_BLOB_GAS_ALLOWANCE_EXCEEDED', 'TYPE_3_TX_BLOB_COUNT_EXCEEDED'),
}


def classify(row):
    expected = row.get('expectException')
    reason = row.get('decisionReason')
    if not isinstance(expected, str) or not expected:
        return 'missing-expected-label'
    if not isinstance(reason, str) or reason not in LABELS:
        return 'unmapped-reason'
    alternatives = expected.split('|')
    if any(not x.startswith(PREFIX) or len(x) == len(PREFIX) for x in alternatives):
        return 'unrecognised-expected-format'
    candidates = {PREFIX + x for x in LABELS[reason]}
    if not candidates.intersection(alternatives):
        return 'label-disagreement'
    if len(candidates) > 1:
        return 'compatible-coarse-reason'
    return 'mapped-label-agreement'


def audit(rows):
    counts = collections.Counter()
    pairs = collections.Counter()
    seen = set()
    non_exact = []
    for row in rows:
        key = tuple(row[k] for k in ('file', 'id', 'fork', 'index'))
        if key in seen:
            raise ValueError('duplicate identity: ' + repr(key))
        seen.add(key)
        if row.get('verdict') == 'pass' and row.get('decision') == 'rejected':
            status = classify(row)
            counts[status] += 1
            pairs[status, str(row.get('expectException')), str(row.get('decisionReason'))] += 1
            if status != 'mapped-label-agreement':
                non_exact.append(dict(identity=key, status=status, expected=row.get('expectException'),
                                      reason=row.get('decisionReason')))
    return {'fixtureCount': len(seen), 'rejectedPassCount': sum(counts.values()),
            'categories': dict(sorted(counts.items())), 'nonExact': non_exact,
            'pairs': [dict(status=s, expected=e, reason=r, count=n)
                      for (s, e, r), n in sorted(pairs.items())]}


def selftest():
    def row(label, reason):
        return dict(expectException=label, decisionReason=reason)
    checks = [
        (row(PREFIX+'INTRINSIC_GAS_TOO_LOW', 'below-intrinsic-gas'), 'mapped-label-agreement'),
        (row(PREFIX+'INVALID_CHAINID|'+PREFIX+'INVALID_SIGNATURE_VRS', 'invalid-signature'), 'mapped-label-agreement'),
        (row(PREFIX+'INVALID_CHAINID', 'invalid-signature'), 'label-disagreement'),
        (row(PREFIX+'NONCE_MISMATCH_TOO_LOW', 'invalid-sender-nonce'), 'compatible-coarse-reason'),
        (row(PREFIX+'NONCE_IS_MAX', 'invalid-sender-nonce'), 'compatible-coarse-reason'),
        (row(PREFIX+'INVALID_CHAINID', 'invalid-sender-nonce'), 'label-disagreement'),
        (row(PREFIX+'INVALID_CHAINID', 'new-reason'), 'unmapped-reason'),
        (row(None, 'invalid-signature'), 'missing-expected-label'),
        (row(PREFIX+'INVALID_CHAINID|', 'chain-id-mismatch'), 'unrecognised-expected-format'),
    ]
    for value, expected in checks:
        assert classify(value) == expected, (value, expected)
    a = dict(file='a', id='b', fork='Prague', index=0, verdict='pass', decision='rejected', **checks[0][0])
    assert audit([a, dict(a, index=1, verdict='unsupported')])['rejectedPassCount'] == 1
    try:
        audit([a, a])
    except ValueError:
        pass
    else:
        raise AssertionError('duplicate identity accepted')
    return len(checks) + 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('artifact', nargs='?', help='scoreboard ZIP containing cases.jsonl.gz')
    parser.add_argument('--selftest', action='store_true')
    args = parser.parse_args()
    if args.selftest:
        print(json.dumps({'selftestCount': selftest()}))
    if args.artifact:
        with zipfile.ZipFile(args.artifact) as archive, archive.open('cases.jsonl.gz') as member:
            with gzip.GzipFile(fileobj=member) as source:
                print(json.dumps(audit(json.loads(line) for line in source), indent=2))
    elif not args.selftest:
        parser.error('provide an artifact or --selftest')


if __name__ == '__main__':
    main()
