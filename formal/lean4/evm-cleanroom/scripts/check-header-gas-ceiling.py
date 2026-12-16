#!/usr/bin/env python3
"""Test-only Cancun/Prague header gas-ceiling regression for evm-header-rlp.

Header data extracted from ethereum/tests c67e485ff8b5be9abc8ad15345ec21aa22e290d9:
BlockchainTests/InvalidBlocks/bcInvalidHeaderTest/GasLimitHigherThan2p63m1.json
(blob a77dd3e7209d1c5d2489b6eef738eb75129bef41), and
BlockchainTests/ValidBlocks/bcBlockGasLimitTest/BlockGasLimit2p63m1.json
(blob 3ab66a571572ff6a6b7ad8b3daae6341833cf94a).
Only the header slice is tested, not block validity. OpenSSL 3.5+ is a
separate test oracle, not a runtime dependency. No native pass without --native.
"""
import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

CAP = 2**63 - 1
EMPTY = '56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421'
OMMERS = '1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347'
TX = 'c33a0be2fd6c2ee1701d2adbba07b9eb9d7e3e881f2b5cae34d3379f2ce31301'
RECEIPTS = ('056b23fbba480696b65fe5a59b8f2148a1299103c4f57df839233af2cf4ca2d2',
            '642cd2bcdba228efb3996bf53981250d3608289522b80754c4e3c085c93c806f')
# fork, negative, parent state, child state, original parent/child hash, adapted parent/child hash
FIXTURES = [
    ('Cancun', True, '2a6a16a49a8bbbfc4470111e5e3a3afa354be7e6863b2104bc0bb43c4c060aec', 'bb53d5c36c16ca7b36712233b61733465db0a0e366b44c56b54dc3b214856567', 'dc7183cd355435d51146664a548cb5ea71ae5c004ef8103b22e4030612c48f24', 'ff21423f0857c036e4a1342903ca2b6793c3bfae44f1e269ddfdd787277a6fb2', 'a9fb1090d0642add877d7c52681ec0c0ed030c47d307eb8c5badd6f14e3dd759', '55c5c701d864e651eae0cc370f4b3a95f73a400762a9984841d872a1c43a038c'),
    ('Prague', True, 'e2de8d309382dd0f14e26e38da05daeed798a2dc76ae5733344ad7b772279ec7', 'fa5bb53c5db538a809c359aefa748bbb0a62d797be1c3f5be682cdb27e0c7eb6', '158507a603b2bd17dee7b4e27f4ee107b05e46796cf3fac754fd50e8e3d0038a', '762107d8445aae6126426e09c8e976c2e1a810836b01e1a48ff7357705401580', 'b2b79dfa332506eeb31a3db1a935b37648fb0a9bfad076f68541a648136fdd20', '555a414f8e985f47c9349d2ec6a0e68e0fe0cce0601dcd2cbef4d658feed035f'),
    ('Cancun', False, 'ddb58e2c42a9c584402e10b7fd904317c6e87def2c208cb549577d44a1bb6e31', 'a6f245c9bf1b3cd62ed4aba050b2e3fbc0db83af56e5f1975552e6950cb7a676', 'a85dba21ae34652546ce486a53bceb5b3b2186d082874e336cfd94fd8ab9daa6', 'cde1befca3dbfecffb9a447367280dfaa0ff7fcc8084dc03769ded6e1f1b6cd7', 'cf645af95b187b243511ef1e2023903292236af2753d73877fa646c443372e25', 'a461dcc36b31d86bbf925923ef6ce036495b084572aced5e10c0215c33bc72c9'),
    ('Prague', False, '7b8237b65fe02dd73069c56d8449f6997b00480a83651aabce7b5ad6891d3da3', 'c90a46dba1294bc4f28c605680c0aa95643d468018571e9f304bbaa689d9058b', '9455672c3550939b0114121e1f699d75b588cd08aa591de8858700178d03ee2b', '87160f42c0e5d348d6ec2e0df41d48a5c654f75143a03132a36a1f46668e00d2', '0112b5920f556c16aa0356539cb4370ae9bf51d46e1fecb47302d68a4d10b63d', '3bda2be081607c3579a57074c4f7001d7bb4d5e2a762ea3aae4c470c241f41d3'),
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def nat(n):
    return n.to_bytes((n.bit_length() + 7) // 8, 'big')


def prefix(n, short, long):
    return bytes([short + n]) if n <= 55 else bytes([long + len(nat(n))]) + nat(n)


def wire(fields):
    body = b''.join(b if len(b) == 1 and b[0] < 128 else prefix(len(b), 128, 183) + b for b in fields)
    return prefix(len(body), 192, 247) + body


def digest(data):
    return subprocess.run(['openssl', 'dgst', '-keccak-256', '-binary'], input=data,
                          capture_output=True, check=True, timeout=10).stdout


def header(fork, neg, state, parent, child):
    h = [parent, bytes.fromhex(OMMERS), bytes.fromhex('8888f1f195afa192cfee860698584c030f4c9db1'),
         bytes.fromhex(state), bytes.fromhex(TX if child else EMPTY),
         bytes.fromhex(RECEIPTS[neg] if child else EMPTY), bytes(256), b'', nat(int(child)),
         nat(CAP + int(child and neg)), nat(21000 if child else 0), nat(0x54c99069 if child else 0x54c98c81),
         b'B', (0x20000).to_bytes(32, 'big'), bytes(8), nat(14 if child else 16), bytes.fromhex(EMPTY),
         b'', b'', bytes(32)]
    if fork == 'Prague':
        h.append(bytes.fromhex('e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'))
    return h


def rows():
    require(digest(b'').hex() == 'c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470', 'Keccak empty')
    require(digest(b'\x80').hex() == EMPTY, 'Keccak empty trie')
    result = []
    ok = {'status': 'ok', 'fee': '14'}
    blob = dict(ok, blobFee='1', stack='1', gas='0')
    err = lambda reason: {'status': 'error', 'reason': reason}
    fields = lambda h: '\t'.join('0x' + b.hex() for b in h)

    def add(name, op, p, c, expected):
        line = op + '\t' + fields(p) + ('|' + fields(c) if c is not None else '')
        require(len(line) <= 8192, 'CLI line limit')
        result.append((name + '/' + op, line, expected))

    def pair(name, p, c, expected):
        add(name, 'P', p, c, expected)
        add(name, 'B', p, c, blob if expected == ok else expected)

    for fork, neg, ps, cs, ph, ch, aph, ach in FIXTURES:
        name = fork + ('/negative' if neg else '/positive')
        p = header(fork, neg, ps, bytes(32), False)
        c = header(fork, neg, cs, bytes.fromhex(ph), True)
        require(digest(wire(p)).hex() == ph and digest(wire(c)).hex() == ch, name + ' original hashes')
        height, stamp = (22431084, 1746612311) if fork == 'Prague' else (19426589, 1710338135)
        p[8], p[11] = nat(height), nat(stamp)
        c[8], c[11], c[0] = nat(height + 1), nat(stamp + 12), digest(wire(p))
        require(c[0].hex() == aph and digest(wire(c)).hex() == ach, name + ' adapted hashes')
        for label, h in [('parent', p), ('child', c)]:
            add(name + '/' + label, 'H', h, None, {'status': 'ok', 'wire': wire(h).hex(), 'hash': str(int.from_bytes(digest(wire(h)), 'big'))})
        pair(name, p, c, err('fee-check') if neg else ok)
        for label, index, value, verdict in [
            ('width', 9, nat(2**64), err('invalid-shape')),
            ('nonminimal', 9, b'\0' + nat(CAP), err('invalid-shape')),
            ('cap-minus-one', 9, nat(CAP - 1), ok),
            ('relative-upper', 9, nat(CAP + CAP//1024), err('fee-check')),
            ('relative-lower', 9, nat(CAP - CAP//1024), err('fee-check')),
            ('bad-link-before-cap', 0, bytes([c[0][0] ^ 1]) + c[0][1:], err('parent-hash-mismatch')),
            ('bad-time-before-cap', 11, p[11], err('timestamp-mismatch')),
            ('bad-number-before-cap', 8, p[8], err('number-mismatch')),
        ]:
            altered = c.copy()
            altered[9] = nat(CAP + 1 if label.endswith('before-cap') else CAP)
            altered[index] = value
            pair(name + '/' + label, p, altered, verdict)
    require(len(result) == 80 and len({r[0] for r in result}) == 80, 'row inventory')
    return result


def strict_object(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, 'duplicate response key: ' + key)
        require(type(value) is str, 'non-string response field: ' + key)
        obj[key] = value
    return obj


def compare(samples, output):
    lines = output.splitlines()
    require(len(lines) == len(samples), 'response row count')
    mismatches = []
    for (name, _, expected), line in zip(samples, lines):
        actual = json.loads(line, object_pairs_hook=strict_object)
        if type(actual) is not dict or actual != expected:
            mismatches.append(name + ': expected ' + json.dumps(expected, sort_keys=True) +
                              '; actual ' + json.dumps(actual, sort_keys=True))
    require(not mismatches, '\n'.join(mismatches))


def execute(command, samples):
    proc = subprocess.run(command, capture_output=True, text=True, timeout=120)
    require(proc.returncode == 0, 'native process exit ' + str(proc.returncode))
    compare(samples, proc.stdout)


def selftest(samples):
    good = [json.dumps(r[2]) for r in samples]
    compare(samples, '\n'.join(good))
    rejected = 0
    for i, row in enumerate(samples):
        expected = row[2]
        mutants = [dict(expected, extra='x'), dict(expected, status='forged'), [], None]
        for key in expected:
            mutants.extend([{k: v for k, v in expected.items() if k != key}, dict(expected, **{key: 1})])
        raw = [json.dumps(x) for x in mutants] + ['{"status":"wrong",' + good[i][1:]]
        for mutation in raw:
            altered = good.copy()
            altered[i] = mutation
            try:
                compare(samples, '\n'.join(altered))
            except ValueError:
                rejected += 1
            else:
                raise ValueError('accepted malformed response: ' + row[0])
    for altered in [good[:-1], good + [good[-1]], list(reversed(good))]:
        try:
            compare(samples, '\n'.join(altered))
        except ValueError:
            rejected += 1
        else:
            raise ValueError('accepted row inventory mutation')
    # Exercise real process exit handling, without calling a Lean binary.
    try:
        execute([sys.executable, '-c', 'raise SystemExit(2)'], samples)
    except ValueError as exc:
        require(str(exc) == 'native process exit 2', 'wrong exit refusal')
        rejected += 1
    else:
        raise ValueError('accepted failed process')
    return rejected


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--selftest', action='store_true')
    mode.add_argument('--native', type=Path)
    args = parser.parse_args()
    samples = rows()
    controls = selftest(samples)
    if args.selftest:
        print(json.dumps({'status': 'host-selftest-only', 'rows': len(samples), 'controls': controls, 'nativeNotRun': len(samples)}))
    else:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'cases.tsv'
            path.write_text('\n'.join(r[1] for r in samples) + '\n')
            execute([str(args.native.resolve()), '--dangerously-enable-unverified-keccak', '--batch', str(path)], samples)
        print(json.dumps({'status': 'native-match', 'cases': len(samples), 'controls': controls, 'nativeNotRun': 0}))
