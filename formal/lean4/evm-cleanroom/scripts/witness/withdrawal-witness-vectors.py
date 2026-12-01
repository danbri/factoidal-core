"""Test-only fixed-shape EIP-1186 vectors; Python/OpenSSL never enters the client."""
import json
import subprocess
from functools import lru_cache

@lru_cache(None)
def k(b):
    return subprocess.run(['openssl', 'dgst', '-keccak-256', '-binary'], input=b,
                          capture_output=True, check=True).stdout

def rlp(x):
    if isinstance(x, int):
        x = x.to_bytes((x.bit_length()+7)//8, 'big')
    is_list = isinstance(x, list)
    b = b''.join(map(rlp, x)) if is_list else x
    if not is_list and len(b) == 1 and b[0] < 128:
        return b
    off = 192 if is_list else 128
    if len(b) < 56:
        return bytes([off+len(b)])+b
    size = len(b).to_bytes((len(b).bit_length()+7)//8, 'big')
    return bytes([off+55+len(size)])+size+b

def item(b, i=0):
    """Independent bounded RLP reader for the generated proof nodes."""
    if i >= len(b):
        raise ValueError('truncated')
    t = b[i]
    if t < 128:
        return b[i:i+1], i+1
    is_list = t >= 192
    n = t-(192 if is_list else 128)
    j = i+1
    if n > 55:
        width = n-55
        if j+width > len(b) or b[j] == 0:
            raise ValueError('length')
        n = int.from_bytes(b[j:j+width], 'big')
        j += width
        if n < 56:
            raise ValueError('long short')
    end = j+n
    if end > len(b):
        raise ValueError('truncated payload')
    if not is_list:
        if n == 1 and b[j] < 128:
            raise ValueError('noncanonical byte')
        return b[j:end], end
    out = []
    while j < end:
        v, j = item(b, j)
        out.append(v)
    if j != end:
        raise ValueError('list boundary')
    return out, end

def lookup(root, key, proof):
    """Returns bytes or authenticated absence; unavailable/malformed raises."""
    if len(root) != 32 or len(key) != 32:
        raise ValueError('width')
    bag = {k(n): n for n in proof}
    ref, rest = root, key.hex()
    for step in range(65):
        if ref == b'':
            return None
        if not isinstance(ref, bytes) or len(ref) != 32 or ref not in bag:
            raise ValueError('missing reference')
        raw = bag[ref]
        if step and len(raw) < 32:
            raise ValueError('hashed short child')
        node, end = item(raw)
        if end != len(raw) or not isinstance(node, list):
            raise ValueError('node')
        if len(node) == 17:
            if not rest:
                return node[16] or None
            ref, rest = node[int(rest[0],16)], rest[1:]
        elif len(node) == 2 and isinstance(node[0], bytes) and node[0]:
            p = node[0].hex()
            flag = int(p[0],16)
            if flag > 3 or (flag%2 == 0 and p[1] != '0'):
                raise ValueError('compact')
            p = p[1:] if flag%2 else p[2:]
            if flag >= 2:
                if len(p) != len(rest) or not isinstance(node[1],bytes) or not node[1]:
                    raise ValueError('leaf shape')
                return node[1] if p == rest else None
            if not p or len(p)>len(rest):
                raise ValueError('extension shape')
            if not rest.startswith(p):
                return None
            ref, rest = node[1], rest[len(p):]
        else:
            raise ValueError('node shape')
    raise ValueError('steps')

A,B,C,D = map(bytes.fromhex, ['00'+'12'*19,'34'*20,'00'*20,'ab'*20])
empty = k(rlp(b''))
code = bytes.fromhex('60006000fd')
slot = k((7).to_bytes(32,'big'))
storage_node = rlp([b'\x20'+slot, rlp(42)])
sr = k(storage_node)
base = {A:(3,123,sr,k(code)),B:(0,2,empty,k(b'')),D:(8,99,empty,k(b''))}
ws = [(A,1),(C,2),(A,3),(B,2**64-1)]

def credit(s):
    s = dict(s)
    for address, amount in ws:
        n,b,r,c = s.get(address,(0,0,empty,k(b'')))
        s[address] = (n,b+amount*10**9,r,c)
    return s

def fixed(s):
    """Fixed topology: A/B/D below f, C below 5. Only A/B/C paths returned."""
    assert all(k(a).hex()[0]=='f' for a in (A,B,D)) and k(C).hex()[0]=='5'
    assert len({k(a).hex()[1] for a in (A,B,D)})==3
    leaves = {}
    branch = [b'']*17
    for a in (A,B,D):
        if a in s:
            leaves[a] = rlp([bytes.fromhex('20'+k(a).hex()[2:]),rlp(list(s[a]))])
            branch[int(k(a).hex()[1],16)] = k(leaves[a])
    sub = rlp(branch)
    if C in s:
        leaves[C] = rlp([bytes.fromhex('3'+k(C).hex()[1:]),rlp(list(s[C]))])
        top = [b'']*17
        top[5],top[15] = k(leaves[C]),k(sub)
        top = rlp(top)
    else:
        top = rlp([b'\x1f',k(sub)])
    paths = {a:[top,sub]+([leaves[a]] if a in s else []) for a in (A,B)}
    paths[C] = [top]+([leaves[C]] if C in s else [])
    assert leaves[D] not in [n for p in paths.values() for n in p]
    assert all(len(n)>=32 for n in leaves.values())
    return k(top), paths

snapshots = {'initial':base, 'settled':credit(base), 'postTx':{A:(4,100,sr,k(code)),D:base[D]}}
snapshots['postTxThenWithdrawals'] = credit(snapshots['postTx'])
expected = {'initial':'8ca19d6bcb94bf003dcc15831742d784fd0a3404e4ac2415df3ddf823cc7f150',
            'settled':'f69f8cdf82e01b46fa18c60787f8d9cb7101587a7c3cea978b891271cc748235',
            'postTx':'a096aca8f1eb733a3f381633d728879f7b81566ffa300329089c54c0755cd725',
            'postTxThenWithdrawals':'218b323d453d99c623ce1bbe027040f2b483931130d141e16a6a0a10dcf21f14'}
result = {}
member = absent = controls = 0
for name,s in snapshots.items():
    root,paths = fixed(s)
    assert root.hex()==expected[name]
    accounts = []
    for a,p in paths.items():
        value = lookup(root,k(a),p)
        assert value == (rlp(list(s[a])) if a in s else None)
        if a in s:
            member += 1
        else:
            absent += 1
        accounts.append({'address':str(int.from_bytes(a,'big')),'codeHex':code.hex() if a==A else '',
                         'accountProof':[n.hex() for n in p],
                         'storage':[{'key':'7','proof':[storage_node.hex()]}] if a==A else []})
    assert lookup(s[A][2],slot,[storage_node])==rlp(42)
    result[name] = {'stateRoot':root.hex(),'accounts':accounts}
    p = paths[A]
    bad = [(root,k(A),p[:-1]),(root,k(A),p[1:]),(root,k(A),p[:-1]+[p[-1][:-1]+bytes([p[-1][-1]^1])]),
           (bytes([root[0]^1])+root[1:],k(A),p),(root,k(D),p), (root,k(A),paths[C])]
    for args in bad:
        try:
            lookup(*args)
        except ValueError:
            controls += 1
        else:
            raise AssertionError('unavailable proof accepted as membership or absence')
assert (member,absent,controls)==(9,3,24)
print(json.dumps({'snapshots':result,'accountMembership':member,'accountAbsence':absent,
                  'storageMembership':4,'unavailableControls':controls},indent=2))
