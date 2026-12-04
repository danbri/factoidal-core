"""Test-only three-block Cancun replay with nontrivial state at every step."""
import contextlib
import io
import json
import runpy
import sys
from pathlib import Path

wrap = len(sys.argv) > 1 and sys.argv[1] == 'wrap'
bounded = len(sys.argv) > 1 and sys.argv[1] == 'bounded'
saved = sys.argv[:]
sys.argv = [str(Path(__file__).with_name('beacon-prelude-request.py')), 'replace']
try:
    with contextlib.redirect_stdout(io.StringIO()):
        g = runpy.run_path(sys.argv[0])
finally:
    sys.argv = saved
k, rlp, build, root, proof, storage, state_rows, be = (
    g[n] for n in ('k','rlp','build','root','proof','storage','state_rows','be'))
address, code, empty, ec = (g[n] for n in ('address','code','empty','ec'))
first = g['request']
previous = list(g['child'])
state = dict(g['after'])
slots = dict(g['new_slots'])
blocks = [first]
for step in (range(2, 17) if bounded else (2, 3)):
    parent_root, bag = build(state_rows(state))
    assert parent_root == previous[3]
    nxt = list(previous)
    nxt[0] = k(rlp(previous))
    nxt[4:7] = [empty, empty, bytes(256)]
    nxt[8] = be(int.from_bytes(previous[8], 'big') + 1)
    nxt[10] = b''
    timestamp = int.from_bytes(previous[11], 'big') + (12 * 8191 if (wrap and step == 2) or (bounded and step in (2, 3)) else 12)
    nxt[11] = be(timestamp)
    limit, used, fee = (int.from_bytes(previous[i], 'big') for i in (9,10,15))
    target = limit // 2
    nxt[15] = be(fee + max(1, fee*(used-target)//target//8) if used > target
                 else fee - fee*(target-used)//target//8)
    nxt[17] = b''
    nxt[18] = be(max(0, int.from_bytes(previous[17], 'big') +
                     int.from_bytes(previous[18], 'big') - 3*131072))
    nxt[19] = bytes(32) if (wrap or bounded) and step == 2 else bytes([0x19 + step - 1])*32
    index = timestamp % 8191
    keys = (index, index + 8191)
    if (wrap or bounded) and step == 2:
        assert slots[index] == int.from_bytes(previous[11], 'big')
        assert slots[index+8191] != 0
    elif bounded and step == 3:
        assert slots[index] == int.from_bytes(previous[11], 'big')
        assert slots[index+8191] == 0
    else:
        assert all(i not in slots for i in keys)
    st, store = build(storage(slots))
    assert st == state[address][2]
    # Include existing slots and proofs of absence for the two new keys.
    witnesses = [dict(address=str(int.from_bytes(address,'big')), codeHex=code.hex(),
                      accountProof=proof(parent_root,k(address),bag,rlp(list(state[address]))),
                      storage=[dict(key=str(i),proof=proof(st,k(i.to_bytes(32,'big')),store,
                                    rlp(slots[i]) if slots.get(i) else None))
                               for i in sorted(set(slots).union(keys))])]
    slots[index] = timestamp
    slots[index+8191] = int.from_bytes(nxt[19], 'big')
    n,b,_,c = state[address]
    state[address] = (n,b,root(storage(slots)),c)
    ws = []
    if step == 2:
        recipient = nxt[2]
        n,b,s,c = state[recipient]
        assert s == empty and c == ec and recipient != address
        witnesses.append(dict(address=str(int.from_bytes(recipient,'big')),codeHex='',
                              accountProof=proof(parent_root,k(recipient),bag,rlp([n,b,s,c])),storage=[]))
        ws = [(131,132,recipient,4)]
        state[recipient] = (n,b+4*10**9,s,c)
    nxt[16] = root([(rlp(i),rlp(list(w))) for i,w in enumerate(ws)])
    nxt[3] = root(state_rows(state))
    assert nxt[3] != parent_root
    assert slots[20000] == 42
    if wrap:
        first_index = int(first['childHeader'][11], 16) % 8191
        assert slots[first_index] == int(first['childHeader'][11], 16) + 12 * 8191
        assert slots[first_index+8191] == 0
        assert k((first_index+8191).to_bytes(32,'big')) not in dict(storage(slots))
    blocks.append(dict(schemaVersion=3,parentHeader=[v.hex() for v in previous],
                       childHeader=[v.hex() for v in nxt],expectedParentHash=nxt[0].hex(),
                       blockHash=k(rlp(nxt)).hex(),transactions=[],accounts=witnesses,
                       withdrawals=[dict(index=str(i),validatorIndex=str(v),addressHex=a.hex(),
                                         amount=str(m)) for i,v,a,m in ws]))
    previous = nxt
count = 16 if bounded else 3
assert len({b['childHeader'][3] for b in blocks}) == count
assert [len(b['transactions']) for b in blocks] == [1]+[0]*(count-1)
assert [len(b['withdrawals']) for b in blocks] == [4,1]+[0]*(count-2)
print(json.dumps(blocks,indent=2))
