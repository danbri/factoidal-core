"""Test-only EIP-4788 commitment variants using the retained signed fixture.
No reference execution at runtime; the retained transaction facts are unchanged.
"""
import contextlib
import io
import json
import runpy
import sys
from pathlib import Path

with contextlib.redirect_stdout(io.StringIO()):
    g = runpy.run_path(str(Path(__file__).with_name('signed-withdrawal-request.py')))
globals().update({name: g[name] for name in (
    'k', 'rlp', 'build', 'root', 'proof', 'storage', 'state_rows', 'be',
    'accounts', 'absent', 'base', 'post', 'ws', 'request', 'parent', 'child', 'empty', 'ec')})

replay = sys.argv[1] == 'replay'
chain = sys.argv[1] == 'chain' or replay
mode = 'no-code' if chain else sys.argv[1]
assert mode in ('replace', 'insert', 'no-code', 'other-code')
address = bytes.fromhex('000f3df6d732807ef1319fb7b8bb8522d0beac02')
runtime = bytes.fromhex('3373fffffffffffffffffffffffffffffffffffffffe14604d57602036146024575f5ffd5b5f35801560495762001fff810690815414603c575f5ffd5b62001fff01545f5260205ff35b5f5ffd5b62001fff42064281555f359062001fff015500')
assert len(runtime) == 97
timestamp = int.from_bytes(child[11], 'big')
index = timestamp % 8191
root_index = index + 8191
beacon = bytes.fromhex('19' * 32)
old_slots = {index: timestamp - 8191, root_index: 99, 20000: 42}
if mode == 'insert':
    old_slots[index] = old_slots[root_index] = 0
code = b'' if mode == 'no-code' else b'\x00' if mode == 'other-code' else runtime
new_slots = dict(old_slots)
if mode in ('replace', 'insert'):
    new_slots[index] = timestamp
    new_slots[root_index] = int.from_bytes(beacon, 'big')
if mode == 'no-code':
    old_slots = new_slots = {}
before = dict(base)
after = dict(post)
if mode != 'no-code':
    before[address] = (1, 13, root(storage(old_slots)), k(code))
    after[address] = (1, 13, root(storage(new_slots)), k(code))
parent_root, bag = build(state_rows(before))
inputs = []
for a,n,b,c,s in accounts + [(absent,0,0,b'',{}), (address,1,13,code,old_slots)]:
    st, store = build(storage(s))
    slots = []
    for i,v in s.items():
        slots.append({'key':str(i), 'proof':proof(st,k(i.to_bytes(32,'big')),store,rlp(v) if v else None)})
    inputs.append({'address':str(int.from_bytes(a,'big')), 'codeHex':c.hex(),
                   'accountProof':proof(parent_root,k(a),bag,rlp(list(before[a])) if a in before else None),
                   'storage':slots})
for _,_,a,m in ws:
    n,b,s,c = after.get(a,(0,0,empty,ec))
    after[a] = (n,b+m*10**9,s,c)
parent = list(parent); child = list(child)
parent[3] = parent_root
anchor = k(rlp(parent))
child[0] = anchor
child[3] = root(state_rows(after))
child[19] = beacon
request.update(parentHeader=[v.hex() for v in parent], childHeader=[v.hex() for v in child],
               accounts=inputs, expectedParentHash=anchor.hex(), blockHash=k(rlp(child)).hex())
assert child[4:7] == g['child'][4:7]
assert child[16] == g['child'][16]
if mode in ('replace','insert'):
    assert new_slots[20000] == old_slots[20000] and child[3] != g['child'][3]
if mode == 'no-code':
    assert child[3] == g['child'][3]
if chain:
    # Independently rebuild the post-first-block trie and authenticate absence.
    r, nodes = build(state_rows(after))
    assert r == child[3]
    nxt = list(child)
    nxt[0] = k(rlp(child))
    nxt[4:7] = [empty, empty, bytes(256)]
    nxt[8] = be(int.from_bytes(child[8], 'big') + 1)
    nxt[10] = b''
    nxt[11] = be(int.from_bytes(child[11], 'big') + 12)
    limit, used, fee = (int.from_bytes(child[i], 'big') for i in (9,10,15))
    target = limit // 2
    nxt[15] = be(fee + max(1, fee*(used-target)//target//8) if used > target
                 else fee - fee*(target-used)//target//8)
    nxt[16] = empty
    nxt[17] = b''
    nxt[18] = be(max(0, int.from_bytes(child[17], 'big') +
                     int.from_bytes(child[18], 'big') - 3*131072))
    nxt[19] = bytes.fromhex('20'*32)
    successor = dict(schemaVersion=3, parentHeader=[v.hex() for v in child],
                     childHeader=[v.hex() for v in nxt], expectedParentHash=nxt[0].hex(),
                     blockHash=k(rlp(nxt)).hex(), transactions=[], withdrawals=[],
                     accounts=[dict(address=str(int.from_bytes(address,'big')), codeHex='',
                                    accountProof=proof(r,k(address),nodes,None), storage=[])])
    if replay:
        third = list(nxt)
        third[0] = k(rlp(nxt))
        third[8] = be(int.from_bytes(nxt[8], 'big') + 1)
        third[11] = be(int.from_bytes(nxt[11], 'big') + 12)
        fee2 = int.from_bytes(nxt[15], 'big')
        third[15] = be(fee2 - fee2 // 8)
        third[18] = be(max(0, int.from_bytes(nxt[17], 'big') +
                          int.from_bytes(nxt[18], 'big') - 3*131072))
        third[19] = bytes.fromhex('21'*32)
        last = dict(successor, parentHeader=[v.hex() for v in nxt],
                    childHeader=[v.hex() for v in third],
                    expectedParentHash=third[0].hex(), blockHash=k(rlp(third)).hex())
        print(json.dumps(dict(first=request,second=successor,third=last),indent=2))
    else:
        print(json.dumps(dict(first=request,second=successor),indent=2))
else:
    print(json.dumps(request,indent=2))
