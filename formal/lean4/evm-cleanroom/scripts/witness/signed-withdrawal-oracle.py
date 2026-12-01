"""Test-only restricted signed Cancun fixture; no runtime client dependency."""
import json
import subprocess
from functools import lru_cache

@lru_cache(None)
def k(b):
    return subprocess.run(['openssl','dgst','-keccak-256','-binary'], input=b, capture_output=True, check=True).stdout

def be(n): return n.to_bytes((n.bit_length()+7)//8,'big')
def rlp(x):
    if isinstance(x,int): x=be(x)
    L=isinstance(x,list); b=b''.join(map(rlp,x)) if L else x
    if not L and len(b)==1 and b[0]<128: return b
    o=192 if L else 128
    return bytes([o+len(b)])+b if len(b)<56 else bytes([o+55+len(be(len(b)))])+be(len(b))+b

def compact(p,leaf):
    return bytes.fromhex(str(2*leaf+len(p)%2)+('' if len(p)%2 else '0')+p)
def ref(n): return n if len(rlp(n))<32 else k(rlp(n))
def trie(rows):
    if not rows: return b''
    if len(rows)==1: return [compact(rows[0][0],True),rows[0][1]]
    p=0
    while all(len(s)>p and s[p]==rows[0][0][p] for s,v in rows): p+=1
    if p: return [compact(rows[0][0][:p],False),ref(trie([(s[p:],v) for s,v in rows]))]
    return [ref(trie([(s[1:],v) for s,v in rows if s and s[0]==i])) if any(s and s[0]==i for s,v in rows) else b'' for i in '0123456789abcdef']+[next((v for s,v in rows if not s),b'')]
def root(rows): return k(rlp(trie([(p.hex(),v) for p,v in rows])))
def addr(n): return n.to_bytes(20,'big')
def storage(slots): return root([(k(i.to_bytes(32,'big')),rlp(v)) for i,v in slots.items() if v])
empty=root([]); assert empty.hex()=='56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421'
# Exact retained single-blobhash raw signed envelope and dated reference roots.
raw=bytes.fromhex('03f88601070307830186a09400000000000000000000000000000000000000c10780c006e1a001001326394c5f728598abbed1e4f70a1d304356697c8fa2b5c8dbee0114273a01a06c0cc511fcc3fa0873ef4a7a65c9bc223745df8c6d455a78470ec67dc5056452a0775759589449efe90ba49854a93c0dd0146a8fe002010d96e7f647f877b2a95d')
assert root([(rlp(0),raw)]).hex()=='5aff3e9f790dba52062ba51fb072ee57d7332896e7d8a2ef311a6d41c2965658'
sender=bytes.fromhex('7e5f4552091a69125d5dfcb7b8c2659029395bdf'); other=bytes.fromhex('2b5ad5c4795c026514f8317c7a215e218dccd6cf')
recipient,coinbase=addr(193),addr(196); absent=addr(0)
blob=bytes.fromhex('01001326394c5f728598abbed1e4f70a1d304356697c8fa2b5c8dbee0114273a')
code=bytes.fromhex('5f49805f555f52610abc60205fa160205ff3'); slots={0:7,1:9}
sr=storage(slots); ec=k(b'')
base={sender:(7,10**15,empty,ec),other:(9,10**15,empty,ec),recipient:(1,5000,sr,k(code)),addr(194):(1,100,sr,ec),coinbase:(1,11,empty,ec),addr(197):(1,100,sr,k(code[:-1]+b'\xfd')),addr(198):(1,100,sr,k(code[:-1]+b'\xfe')),addr(199):(1,100,sr,k(bytes.fromhex('5f4000')))}
def state(s): return root([(k(a),rlp(list(v))) for a,v in s.items()])
# Independent arithmetic for this fixed, successful, retained transaction.
gas=27037; price=5; base_fee=2; blob_fee=131072; value=7
post=dict(base)
post[sender]=(8,10**15-gas*price-blob_fee-value,empty,ec)
post[recipient]=(1,5000+value,storage({0:int.from_bytes(blob,'big'),1:9}),k(code))
post[coinbase]=(1,11+gas*(price-base_fee),empty,ec)
assert state(post).hex()=='3323b2020e8d92a2a28cc32a4b5d3a686cfc8f8cdf07760151aff9bdb2c2854a'
# Typed receipt commitment independently reconstructed from the logged data.
bloom=0
for x in [recipient,(2748).to_bytes(32,'big')]:
    h=k(x)
    for i in (0,2,4): bloom |= 1 << (int.from_bytes(h[i:i+2],'big')&2047)
bloom=bloom.to_bytes(256,'big')
receipt=b'\x03'+rlp([1,gas,bloom,[[recipient,[(2748).to_bytes(32,'big')],blob]]])
assert root([(rlp(0),receipt)]).hex()=='dec17d695276a539a45b6b6383002c6083718659d264a0b7eea781c6e82b2f3c'
ws=[(127,128,recipient,1),(128,129,sender,2),(129,130,recipient,3),(130,131,absent,2**64-1)]
def credit(s,rows,scale=10**9):
    s=dict(s)
    for _,_,a,amount in rows:
        n,b,r,c=s.get(a,(0,0,empty,ec)); s[a]=(n,b+amount*scale,r,c)
    return s
def wr(rows): return root([(rlp(i),rlp(list(w))) for i,w in enumerate(rows)])
settled=credit(post,ws)
assert settled[sender][0]==8 and settled[recipient][2:]==post[recipient][2:]
assert settled[recipient][1]==5007+4*10**9 and settled[absent]==(0,(2**64-1)*10**9,empty,ec)
assert sum(v[1] for v in settled.values())-sum(v[1] for v in post.values())==sum(w[3] for w in ws)*10**9
assert state(credit(post,ws[::-1]))==state(settled) and wr(ws[::-1])!=wr(ws)
roots={'initial':state(base),'transactionOnly':state(post),'settled':state(settled),'wrongUnits':state(credit(post,ws,1)),'creditInitialInstead':state(credit(base,ws)),'skipRepeated':state(credit(post,[ws[0],ws[1],ws[3]])),'withdrawals':wr(ws),'reverseBody':wr(ws[::-1])}
assert len(set(roots.values()))==len(roots)
print(json.dumps({'roots':{n:r.hex() for n,r in roots.items()},'transactionRoot':root([(rlp(0),raw)]).hex(),'receiptsRoot':root([(rlp(0),receipt)]).hex(),'logsBloom':bloom.hex(),'withdrawals':[{'index':str(i),'validatorIndex':str(v),'addressHex':a.hex(),'amount':str(m)} for i,v,a,m in ws]},indent=2))
