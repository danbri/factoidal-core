import subprocess,json
from functools import lru_cache
@lru_cache(None)
def k(x): return subprocess.run(['openssl','dgst','-keccak-256','-binary'],input=x,check=True,capture_output=True).stdout
def be(x): return x.to_bytes((x.bit_length()+7)//8,'big')
def enc(x):
 if isinstance(x,int): return enc(be(x))
 L=isinstance(x,list); b=b''.join(map(enc,x)) if L else x
 if not L and len(b)==1 and b[0]<128:return b
 o=192 if L else 128
 return bytes([o+len(b)])+b if len(b)<56 else bytes([o+55+len(be(len(b)))])+be(len(b))+b
def path(p,leaf):
 a=(2 if leaf else 0)+len(p)%2
 return bytes.fromhex(str(a)+('' if len(p)%2 else '0')+p)
def ref(n):return n if len(enc(n))<32 else k(enc(n))
def trie(rows):
 if not rows:return b''
 if len(rows)==1:return [path(rows[0][0],True),rows[0][1]]
 p=0
 while all(len(s)>p and s[p]==rows[0][0][p] for s,v in rows):p+=1
 if p:return [path(rows[0][0][:p],False),ref(trie([(s[p:],v) for s,v in rows]))]
 return [ref(trie([(s[1:],v) for s,v in rows if s and s[0]==i])) if any(s and s[0]==i for s,v in rows) else b'' for i in '0123456789abcdef']+[next((v for s,v in rows if not s),b'')]
def root(rows):return k(enc(trie([(p.hex(),v) for p,v in rows])))
empty=root([]);assert empty.hex()=='56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421'
def wr(ws,g=False):return root([(enc(w[0] if g else i),enc(list(w))) for i,w in enumerate(ws)])
A,B,C,D=map(bytes.fromhex,['00'+'12'*19,'34'*20,'00'*20,'ab'*20]);old=[(127,128,A,1),(128,2**64-1,B,2**64-1)]
assert wr(old).hex()=='bd6deb7afdce9b4e7ba2c950a575907c114756cf44b740ca6b6be524734b8eb0'
assert wr(old,True).hex()=='54971d7e97db06bcde3cfcdb69dac64fc445425da33858629bb4bafb4c320c2d'
assert wr(old[::-1]).hex()=='fa225ff78d8d96c9b523c271fa88c47ae5b9c87a67f1953b2150996603e38817'
code=bytes.fromhex('60006000fd'); sr=root([(k((7).to_bytes(32,'big')),enc(42))]);base={A:(3,123,sr,k(code)),B:(0,2,empty,k(b'')),D:(8,99,empty,k(b''))}
ws=[(127,128,A,1),(128,129,C,2),(129,130,A,3),(130,131,B,2**64-1)]
def state(s):return root([(k(a),enc(list(v))) for a,v in s.items()])
def credit(s,ws,scale=10**9,overwrite=False,clear=False):
 s=dict(s)
 for _,_,a,amount in ws:
  n,b,r,c=s.get(a,(0,0,empty,k(b'')));s[a]=(n,(0 if overwrite else b)+amount*scale,empty if clear else r,k(b'') if clear else c)
 return s
post=credit(base,ws)
assert post[A]==(3,4000000123,sr,k(code)) and post[C]==(0,2000000000,empty,k(b'')) and post[B][1]==2+(2**64-1)*10**9 and post[D]==base[D]
assert sum(v[1] for v in post.values())-sum(v[1] for v in base.values())==sum(w[3] for w in ws)*10**9
assert state(credit(base,ws[::-1]))==state(post) and wr(ws[::-1])!=wr(ws)
after={A:(4,100,sr,k(code)),D:base[D]}
roots={'initial':state(base),'withdrawals':wr(ws),'settled':state(post),'postTx':state(after),'postTxThenWithdrawals':state(credit(after,ws)),'wrongUnits':state(credit(base,ws,scale=1)),'overwrite':state(credit(base,ws,overwrite=True)),'clearCodeStorage':state(credit(base,ws,clear=True)),'dropUnrelated':state(credit({a:v for a,v in base.items() if a!=D},ws)),'skipRepeated':state(credit(base,[ws[0],ws[1],ws[3]])),'reverseBody':wr(ws[::-1]),'globalKeys':wr(ws,True)}
assert len(set(roots.values()))==len(roots)
print(json.dumps({'storageRoot':sr.hex(),'codeHash':k(code).hex(),'roots':{n:r.hex() for n,r in roots.items()},'balances':{a.hex():str(v[1]) for a,v in post.items()}},indent=2))
# Independent fixed-shape cross-check: A/B/D all share first nibble f;
# their second nibbles differ. C has first nibble 5. No generic trie traversal.
def fixed_state(s):
    def leaf(a,skip):return k(enc([path(k(a).hex()[skip:],True),enc(list(s[a]))]))
    f=[b'']*17
    for a in (A,B,D):
        if a in s:f[int(k(a).hex()[1],16)]=leaf(a,2)
    if C not in s:return k(enc([bytes.fromhex('1f'),k(enc(f))]))
    top=[b'']*17;top[5]=leaf(C,1);top[15]=k(enc(f));return k(enc(top))
for snapshot in [base,post,after,credit(after,ws)]:assert fixed_state(snapshot)==state(snapshot)
print('four fixed-shape state-root cross-checks passed')
