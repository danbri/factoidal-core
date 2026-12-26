"""Test-only raw transport regression. No runtime protocol implementation."""
import hashlib
import json
import pathlib
import sys
import tempfile
from pinned_process import run_pinned, strict_json, sha_file

K = '--dangerously-enable-unverified-keccak'
S = '--dangerously-enable-unverified-secp256k1'
I = '--inspect-raw-signed'
FLAGS = [K, S, I]
LIMIT = 16777216


def wire(x):
    return json.dumps(x, separators=(',', ':')).encode()


def report(status, opt=True, **fields):
    return dict(schemaVersion=3, status=status, keccakOptIn=opt, secpOptIn=opt, **fields)


def bad(reason):
    return dict(status='malformed', reason=reason)


def rlp(x):
    # Fixture construction only; the reference recovery outputs are fixed below.
    if isinstance(x, int):
        x = x.to_bytes((x.bit_length()+7)//8, 'big')
    if isinstance(x, list):
        data = b''.join(map(rlp, x))
        offset = 192
    else:
        data = x
        offset = 128
        if len(data) == 1 and data[0] < 128:
            return data
    n = len(data)
    if n < 56:
        return bytes([offset+n]) + data
    length = n.to_bytes((n.bit_length()+7)//8, 'big')
    return bytes([offset+55+len(length)]) + length + data


def cases():
    out = []
    def add(name, raw, expected, rc=0, args=FLAGS):
        out.append(dict(name=name, input=raw, expected=expected, rc=rc, args=list(args)))
    def fail(name, raw, reason, args=FLAGS, opt=True):
        add(name, raw, report('inputError', opt, reason=reason), 2, args)
    def batch(name, rows, expected):
        add(name, wire([x.hex() for x in rows]), report('inspected', rows=expected))
    for name, args in [('no-flags',[I]),('keccak-only',[K,I]),('secp-only',[S,I]),('reversed',[S,K,I]),('duplicated-keccak',[K,K,I]),('extra-flag',[K,S,I,'--extra'])]:
        fail(name,b'\xff','both experimental crypto flags required',args,False)
    fail('unknown-mode',b'\xff','unknown mode',[K,S,'--unknown'])
    add('empty-batch',b'[]',report('inspected',rows=[]))
    add('hex-prefixes',wire(['','0x','0X']),report('inspected',rows=[bad('empty envelope')]*3))
    for name, raw, reason in [
        ('odd-hex',wire(['1']),'odd-length hex bytecode'),
        ('invalid-hex',wire(['zz']),'invalid hex bytecode'),
        ('later-invalid-hex',wire(['','zz']),'invalid hex bytecode'),
        ('utf8',b'\xff','transaction-list input must be UTF-8'),
        ('duplicate-field',b'{"a":0,"a":1}','duplicate JSON field: a'),
        ('escaped-duplicate',b'{"a":0,"\\u0061":1}','duplicate JSON field: a'),
        ('numeric-token',b'['+b'1'*97+b']','json-number-token-limit'),
        ('exponent',b'[1e79]','json-exponent-limit'),
        ('nesting',b'['*65+b']'*65,'json-nesting-limit'),
        ('member-width',wire({'a'*255:1}),'json-member-name-limit'),
        ('member-count',wire({f'k{i}':0 for i in range(257)}),'json-object-member-limit'),
        ('batch-cap-plus-one',wire(['']*1025),'too many raw entries'),
        ('input-cap-plus-one',b'[]'+b' '*(LIMIT-1),'transaction-list input exceeds the byte limit')]:
        fail(name,raw,reason)
    fail('caller-sender',b'{"sender":"1"}','unexpected field: sender',[K,S,'--raw-signed-list'])
    fail('caller-decoded-transaction',b'{"decodedTransaction":{}}','unexpected field: decodedTransaction',[K,S,'--raw-signed-list'])
    add('batch-cap',wire(['']*1024),report('inspected',rows=[bad('empty envelope')]*1024))
    add('input-cap',b'[]'+b' '*(LIMIT-2),report('inspected',rows=[]))
    r = 64895404200747275507805960375112312568921524703806182423110366959637115088919
    s = 35986073971704546224697932378846815198963047443472239609372646721567894747436
    # Public signature scalars reused under different signing domains. Expected
    # sender addresses were independently recovered and ECDSA-checked in the
    # 22 December transport-boundary evidence, not obtained from Lean output.
    for name, vectors in [
        ('raw-envelope-4096-boundary',[(3990,411324331862655520540124063537157977055267609534),(3991,738539309522524045797169926444755133225723857788),(3992,1097717415306490236893580092698010615635480435593)]),
        ('long-canonical-data',[(4095,1026500736088231946340889546515412152598488898695),(4096,683076652154655314334726883990513898924814539342),(4097,190771282437269440315372272744379295911026259398),(8192,309509834987434859093849086200400511241571701911)])]:
        rows, expected = [], []
        for size, sender in vectors:
            data = b'\x01'*size
            fields = [1,0,1,2,1000000,bytes(20),0,data,[]]
            raw = b'\x02'+rlp(fields+[0,r,s])
            assert len(raw) == size+105
            rows.append(raw)
            expected.append(dict(status='recovered',sender=str(sender),kind=2,chainId='1',to='0',signingHex=(b'\x02'+rlp(fields)).hex(),nonce='0',gasLimit='1000000',gasPriceCap='2',priorityFeeCap='1',value='0',dataHex=data.hex(),accessList=[],blobVersionedHashes=None,maxFeePerBlobGas=None))
        batch(name,rows,expected)
    assert len(out)==28 and len({c['name'] for c in out})==28
    return out


def compare(c, output):
    # JSON token types and every field must match; bool is not an integer.
    if wire_sorted(strict_json(output)) != wire_sorted(c['expected']):
        raise ValueError('response mismatch: '+c['name'])


def wire_sorted(x):
    return json.dumps(x,sort_keys=True,separators=(',', ':')).encode()


def digest(x):
    return hashlib.sha256(x).hexdigest()


def main():
    if not __debug__:
        raise SystemExit('assertions required')
    if len(sys.argv)!=3:
        raise SystemExit('usage: native_transport_subset.py BINARY BUILD_SHA256SUMS')
    binary = pathlib.Path(sys.argv[1])
    record = pathlib.Path(sys.argv[2])
    record_bytes = record.read_bytes()
    pins = [f[0] for line in record_bytes.decode("utf-8", errors="strict").splitlines() if len(f:=line.split())==2 and f[1]==str(binary)]
    if len(pins)!=1 or sha_file(binary)!=pins[0]:
        raise ValueError('missing or mismatched build digest')
    results = []
    with tempfile.TemporaryDirectory(prefix='raw-transport-') as folder:
        path = pathlib.Path(folder)/'input.json'
        for c in cases():
            path.write_bytes(c['input'])
            rc, output = run_pinned(binary,pins[0],c['args'],path,c['input'],expected_rc=c['rc'],timeout=180)
            compare(c,output)
            results.append(dict(name=c['name'],exit_status=rc,input_sha256=digest(c['input']),response_sha256=digest(output)))
    if sha_file(binary)!=pins[0]:
        raise ValueError('binary changed after suite')
    if record.read_bytes() != record_bytes:
        raise ValueError("build record changed after suite")
    print(json.dumps(dict(binary_sha256=pins[0],build_record_sha256=digest(record_bytes),actual_native_cases=len(results),results=results),sort_keys=True))


if __name__=='__main__':
    main()
