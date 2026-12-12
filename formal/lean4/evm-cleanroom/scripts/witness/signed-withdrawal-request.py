"""Test-only complete schema-3 request; Python/OpenSSL do not enter client logic."""
import json
import subprocess
import os
from functools import lru_cache

@lru_cache(None)
def k(b):
    node_oracle = os.environ.get('ETHEREUM_TEST_KECCAK_NODE')
    command = ['node', node_oracle] if node_oracle else ['openssl', 'dgst', '-keccak-256', '-binary']
    return subprocess.run(command, input=b,
                          capture_output=True, check=True).stdout

def be(n): return n.to_bytes((n.bit_length()+7)//8, 'big')
def rlp(x):
    if isinstance(x, int): x = be(x)
    seq = isinstance(x, list)
    b = b''.join(map(rlp, x)) if seq else x
    if not seq and len(b) == 1 and b[0] < 128: return b
    off = 192 if seq else 128
    return (bytes([off+len(b)]) if len(b)<56 else bytes([off+55+len(be(len(b)))])+be(len(b)))+b

def decode(raw, pos=0):
    t = raw[pos]; pos += 1
    if t < 128: return bytes([t]), pos
    seq = t >= 192; size = t - (192 if seq else 128)
    if size > 55:
        width = size-55; size = int.from_bytes(raw[pos:pos+width], 'big'); pos += width
    end = pos+size
    if end > len(raw): raise ValueError('truncated')
    if not seq: return raw[pos:end], end
    values = []
    while pos < end:
        v,pos = decode(raw,pos); values.append(v)
    if pos != end: raise ValueError('boundary')
    return values,end

def compact(p, leaf): return bytes.fromhex(str(2*leaf+len(p)%2)+('' if len(p)%2 else '0')+p)

def build(rows):
    bag = {}
    def record(n):
        raw = rlp(n); h = k(raw); bag[h] = raw
        return n if len(raw)<32 else h
    def node(items):
        if not items: return b''
        if len(items)==1: return [compact(items[0][0],True),items[0][1]]
        p = 0
        while all(len(s)>p and s[p]==items[0][0][p] for s,v in items): p += 1
        if p: return [compact(items[0][0][:p],False),record(node([(s[p:],v) for s,v in items]))]
        return [record(node([(s[1:],v) for s,v in items if s and s[0]==i])) if any(s and s[0]==i for s,v in items) else b'' for i in '0123456789abcdef']+[next((v for s,v in items if not s),b'')]
    top = rlp(node([(p.hex(),v) for p,v in rows])); root = k(top); bag[root] = top
    return root,bag

def walk(root,key,bag):
    ref,rest = root,key.hex(); used=[]
    for _ in range(66):
        if ref == b'': return None,used
        if isinstance(ref,list): n=ref
        else:
            if ref not in bag: raise ValueError('missing node')
            raw=bag[ref]
            if k(raw)!=ref: raise ValueError('hash mismatch')
            n,end=decode(raw)
            if end!=len(raw) or rlp(n)!=raw: raise ValueError('encoding')
            used.append(raw)
        if len(n)==17:
            if not rest: return n[16] or None,used
            ref,rest=n[int(rest[0],16)],rest[1:]
        elif len(n)==2:
            p=n[0].hex(); flag=int(p[0],16); p=p[1:] if flag%2 else p[2:]
            if not rest.startswith(p): return None,used
            rest=rest[len(p):]
            if flag>=2: return (n[1] if not rest else None),used
            ref=n[1]
        else: raise ValueError('node shape')
    raise ValueError('step bound')

def proof(root,key,bag,expected):
    value,nodes=walk(root,key,bag); assert value==expected
    restricted={k(n):n for n in nodes}; assert walk(root,key,restricted)[0]==expected
    for bad in ({k(n):n for n in nodes[1:]},{**restricted,root:restricted[root]+b'\x00'}):
        try: walk(root,key,bad)
        except ValueError: pass
        else: raise AssertionError('unavailable witness accepted')
    return [n.hex() for n in nodes]

def root(rows): return build(rows)[0]
def addr(n): return n.to_bytes(20,'big')
def storage(slots): return [(k(i.to_bytes(32,'big')),rlp(v)) for i,v in slots.items() if v]
empty=root([]); ec=k(b''); assert empty.hex()=='56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421'
raw=bytes.fromhex('03f88601070307830186a09400000000000000000000000000000000000000c10780c006e1a001001326394c5f728598abbed1e4f70a1d304356697c8fa2b5c8dbee0114273a01a06c0cc511fcc3fa0873ef4a7a65c9bc223745df8c6d455a78470ec67dc5056452a0775759589449efe90ba49854a93c0dd0146a8fe002010d96e7f647f877b2a95d')
sender=bytes.fromhex('7e5f4552091a69125d5dfcb7b8c2659029395bdf'); other=bytes.fromhex('2b5ad5c4795c026514f8317c7a215e218dccd6cf')
recipient,coinbase,absent=addr(193),addr(196),addr(0)
blob=bytes.fromhex('01001326394c5f728598abbed1e4f70a1d304356697c8fa2b5c8dbee0114273a')
code=bytes.fromhex('5f49805f555f52610abc60205fa160205ff3'); slots={0:7,1:9,2:0,3:0}
accounts=[(sender,7,10**15,b'',{}),(other,9,10**15,b'',{}),(recipient,1,5000,code,slots),(addr(194),1,100,b'',slots),(addr(197),1,100,code[:-1]+b'\xfd',slots),(addr(198),1,100,code[:-1]+b'\xfe',slots),(addr(199),1,100,bytes.fromhex('5f4000'),slots),(coinbase,1,11,b'',{})]
base={a:(n,b,root(storage(s)),k(c)) for a,n,b,c,s in accounts}
def state_rows(s): return [(k(a),rlp(list(v))) for a,v in s.items()]
parent_root,bag=build(state_rows(base)); assert parent_root.hex()=='9981a41197774c60e21c050ff425b1805f8e95a7e52cda492154f09016be0617'
inputs=[]; membership=absence=0
for a,n,b,c,s in accounts+[(absent,0,0,b'',{})]:
    st,store=build(storage(s)); keys=[]
    for i,v in s.items():
        keys.append({'key':str(i),'proof':proof(st,k(i.to_bytes(32,'big')),store,rlp(v) if v else None)})
        membership+=bool(v); absence+=not v
    inputs.append({'address':str(int.from_bytes(a,'big')),'codeHex':c.hex(),'accountProof':proof(parent_root,k(a),bag,rlp(list(base[a])) if a in base else None),'storage':keys})
assert (len(inputs),membership,absence)==(9,10,10)
gas=27037; post=dict(base)
post[sender]=(8,10**15-gas*5-131072-7,empty,ec)
post[recipient]=(1,5007,root(storage({0:int.from_bytes(blob,'big'),1:9})),k(code))
post[coinbase]=(1,11+gas*3,empty,ec)
assert root(state_rows(post)).hex()=='3323b2020e8d92a2a28cc32a4b5d3a686cfc8f8cdf07760151aff9bdb2c2854a'
ws=[(127,128,recipient,1),(128,129,sender,2),(129,130,recipient,3),(130,131,absent,2**64-1)]
settled=dict(post)
for _,_,a,m in ws:
    n,b,s,c=settled.get(a,(0,0,empty,ec)); settled[a]=(n,b+m*10**9,s,c)
final=root(state_rows(settled)); assert final.hex()=='ccc68a82b20fff429004c04cf125d17f89961e5521397982a56f94fd9426c9e6'
wr=root([(rlp(i),rlp(list(w))) for i,w in enumerate(ws)]); assert wr.hex()=='eee72f1048e05a8d02fef6d12a4f2d89eb0dc1614c962e29cd6340132e92b3e1'
tx=root([(rlp(0),raw)]); assert tx.hex()=='5aff3e9f790dba52062ba51fb072ee57d7332896e7d8a2ef311a6d41c2965658'
bloom=0
for value in (recipient,(2748).to_bytes(32,'big')):
    h=k(value)
    for i in (0,2,4): bloom |= 1<<(int.from_bytes(h[i:i+2],'big')&2047)
bloom=bloom.to_bytes(256,'big')
receipt=b'\x03'+rlp([1,gas,bloom,[[recipient,[(2748).to_bytes(32,'big')],blob]]])
rr=root([(rlp(0),receipt)]); assert rr.hex()=='dec17d695276a539a45b6b6383002c6083718659d264a0b7eea781c6e82b2f3c'
ommers=k(rlp([])); assert ommers.hex()=='1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347'
def header(number,time,used,blobs):
    return [bytes(32),ommers,coinbase,bytes(32),bytes(32),bytes(32),bytes(256),b'',be(number),be(30000000),be(used),be(time),b'',(9).to_bytes(32,'big'),bytes(8),be(2),bytes(32),be(blobs),b'',bytes(32)]
parent=header(19500000,1710338235,15000000,3*131072); parent[3]=parent_root
child=header(19500001,1710338236,gas,131072); anchor=k(rlp(parent)); child[0]=anchor
child[3:7]=[final,tx,rr,bloom]; child[16]=wr
request={'schemaVersion':3,'parentHeader':[v.hex() for v in parent],'childHeader':[v.hex() for v in child],'accounts':inputs,'transactions':[{'rawHex':raw.hex(),'fuel':'1000'}],'expectedParentHash':anchor.hex(),'blockHash':k(rlp(child)).hex(),'withdrawals':[{'index':str(i),'validatorIndex':str(v),'addressHex':a.hex(),'amount':str(m)} for i,v,a,m in ws]}
assert len(request['parentHeader'])==len(request['childHeader'])==20
print(json.dumps(request,indent=2))
