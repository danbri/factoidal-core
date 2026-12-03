"""Test-only consecutive signed Cancun blocks with fresh authenticated state."""
import contextlib
import io
import json
import runpy
import sys
from pathlib import Path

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
sender, recipient = g['g']['sender'], g['g']['other']
first = g['request']
parent = list(g['child'])
state = dict(g['after'])
slots = dict(g['new_slots'])
parent_root, bag = build(state_rows(state))
assert parent_root == parent[3]
child = list(parent)
child[0] = k(rlp(parent))
child[8] = be(int.from_bytes(parent[8], 'big') + 1)
timestamp = int.from_bytes(parent[11], 'big') + 12
child[11] = be(timestamp)
limit, used, fee = (int.from_bytes(parent[i], 'big') for i in (9,10,15))
target = limit // 2
assert used < target
base_fee = fee - fee*(target-used)//target//8
child[15] = be(base_fee)
child[17] = b''
child[18] = be(max(0, int.from_bytes(parent[17], 'big') + int.from_bytes(parent[18], 'big') - 3*131072))
child[19] = bytes.fromhex('20'*32)
beneficiary = child[2]
assert len({sender, recipient, beneficiary, address}) == 4
index = timestamp % 8191
keys = (index, index+8191)
assert all(i not in slots for i in keys)
st, store = build(storage(slots))
assert st == state[address][2]
witnesses = [dict(address=str(int.from_bytes(address,'big')), codeHex=code.hex(),
                  accountProof=proof(parent_root,k(address),bag,rlp(list(state[address]))),
                  storage=[dict(key=str(i),proof=proof(st,k(i.to_bytes(32,'big')),store,
                                rlp(slots[i]) if slots.get(i) else None))
                           for i in sorted(set(slots).union(keys))])]
for a in (sender,recipient,beneficiary):
    assert state[a][2:] == (empty,ec)
    witnesses.append(dict(address=str(int.from_bytes(a,'big')), codeHex='',
                          accountProof=proof(parent_root,k(a),bag,rlp(list(state[a]))),storage=[]))
# Fixed test-only key 1, EIP-155 chain ID 1, low-S signatures for nonce 8 and 7.
# The locked EthereumJS test oracle separately recovers both senders in CI.
raw = bytes.fromhex('f85f0805825208942b5ad5c4795c026514f8317c7a215e218dccd6cf118026a0a0434d9e47f3c86235477c7b1ae6ae5d3442d49b1943c2b752a68e2a47e247c7a0077112dee5e58d90396040b07d079572b6400bc406b2f4077e376c6c3fc5bd07')
wrong = bytes.fromhex('f85f0705825208942b5ad5c4795c026514f8317c7a215e218dccd6cf118026a0acd484e2f0c7f65309ad178a9f559abde09796974c57e714c35f110dfc27ccbea0484211c3c87812c9999db9a4d987daea7e79099ae9e3e0e4da7adaca71207ccd')
slots[index] = timestamp
slots[index+8191] = int.from_bytes(child[19], 'big')
n,b,_,c = state[address]
state[address] = (n,b,root(storage(slots)),c)
assert slots[20000] == 42
n,b,s,c = state[sender]
assert n == 8 and b >= 21000*5+17 and base_fee == 2
state[sender] = (9,b-21000*5-17,s,c)
n,b,s,c = state[recipient]
state[recipient] = (n,b+17,s,c)
n,b,s,c = state[beneficiary]
state[beneficiary] = (n,b+21000*(5-base_fee)+4*10**9,s,c)
ws = [(131,132,beneficiary,4)]
child[10] = be(21000)
child[3:7] = [root(state_rows(state)), root([(rlp(0),raw)]),
              root([(rlp(0),rlp([1,21000,bytes(256),[]]))]), bytes(256)]
child[16] = root([(rlp(0),rlp(list(ws[0])))])
assert child[3] != parent_root
second = dict(schemaVersion=3,parentHeader=[v.hex() for v in parent],
              childHeader=[v.hex() for v in child],expectedParentHash=child[0].hex(),
              blockHash=k(rlp(child)).hex(),transactions=[dict(rawHex=raw.hex(),fuel='1000')],
              accounts=witnesses,withdrawals=[dict(index='131',validatorIndex='132',
                                                  addressHex=beneficiary.hex(),amount='4')])
print(json.dumps(dict(first=first,second=second,wrongNonceRaw=wrong.hex()),indent=2))
