import math, random, hashlib, json, time
p=0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
r=0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
x=-0xd201000000010000
beta=0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe
G=(0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)
factors={2:32,3:1,11:1,19:1,10177:1,906349:2,2508409:1,125527:1,859267:1,2529403:1,52437899:1,254760293:2}
assert math.prod(q**e for q,e in factors.items())==r-1
for q in factors: assert q>=2 and all(q%d for d in range(2,math.isqrt(q)+1))
a=next(a for a in range(2,100) if pow(a,r-1,r)==1 and all(math.gcd(pow(a,(r-1)//q,r)-1,r)==1 for q in factors))
assert r*r>p+1+math.isqrt(4*p)
assert x**4-x*x+1==r and beta!=1 and (beta*beta+beta+1)%p==0
print('Lucas witness',a,'factors',factors,'Hasse upper',p+1+math.isqrt(4*p),'r^2',r*r)
# Independent affine reference.
def neg(P): return None if P is None else (P[0],(-P[1])%p)
def add(P,Q):
    if P is None:return Q
    if Q is None:return P
    a,b=P;c,d=Q
    if a==c and (b+d)%p==0:return None
    m=((d-b)*pow((c-a)%p,-1,p) if a!=c else 3*a*a*pow(2*b%p,-1,p))%p
    u=(m*m-a-c)%p
    return u,(m*(a-u)-b)%p
def mul(n,P):
    out=None
    while n:
        if n&1:out=add(out,P)
        P=add(P,P);n>>=1
    return out
# Model of existing repository-owned Jacobian double/addMixed; candidate uses same operations.
I=(0,1,0)
def dbl(P):
    X,Y,Z=P
    if Z==0 or Y==0:return I
    A=X*X%p;B=Y*Y%p;C=B*B%p;D=4*X*B%p;E=3*A%p
    X1=(E*E-2*D)%p
    return X1,(E*(D-X1)-8*C)%p,2*Y*Z%p
def mix(P,Q):
    X,Y,Z=P;u,v=Q
    if Z==0:return u,v,1
    zz=Z*Z%p;h=(u*zz-X)%p;s=(v*zz*Z-Y)%p
    if h==0:return dbl(P) if s==0 else I
    hh=h*h%p;hhh=h*hh%p;V=X*hh%p;X1=(s*s-hhh-2*V)%p
    return X1,(s*(V-X1)-Y*hhh)%p,Z*h%p
def jmul(n,Q):
    P=I
    for i in range(n.bit_length()-1,-1,-1):
        P=dbl(P)
        if n>>i&1:P=mix(P,Q)
    return P
def norm(P):
    X,Y,Z=P
    if Z==0:return None
    z=pow(Z,-1,p)
    return X*z*z%p,Y*z*z*z%p
def pred(Q,P,wrong=False):
    X,Y,Z=P;u,v=Q
    return Z!=0 and X==beta*u*Z*Z%p and Y==(-v*Z*Z*(1 if wrong else Z))%p
assert mul(r,G) is None and jmul(r,G)[2]==0
assert pred(G,jmul(x*x,G))
rng=random.Random(1436);rows=[]
for i in range(64):
    Q=mul(rng.randrange(1,r),G)
    while True:
        u=rng.randrange(p);rhs=(u**3+4)%p;v=pow(rhs,(p+1)//4,p)
        if v*v%p==rhs:R=(u,v);break
    rows.extend([Q,neg(Q),R,add(Q,R)])
rows.extend([G,neg(G),(0,2),(0,p-2)])
records=[];mismatches=0;scale_cases=0;wrong=0;identities=0
start=time.perf_counter()
for Q in rows:
    assert Q and (Q[1]*Q[1]-Q[0]**3-4)%p==0
    R=jmul(r,Q);S=jmul(x*x,Q)
    assert norm(R)==mul(r,Q) and norm(S)==mul(x*x,Q)
    ref=R[2]==0;fast=pred(Q,S)
    assert ref==fast
    if S[2]==0:identities+=1
    for z in (1,2,rng.randrange(2,p)):
        X,Y,Z=S;T=X*z*z%p,Y*z*z*z%p,Z*z%p
        assert norm(T)==norm(S) and pred(Q,T)==ref
        wrong+=pred(Q,T,True)!=ref
        scale_cases+=1
    records.append([str(Q[0]),str(Q[1]),ref,fast])
assert not pred(G,I)
assert wrong>0
print('points',len(rows),'accepted',sum(t[2] for t in records),'rejected',sum(not t[2] for t in records),'scaled comparisons',scale_cases,'wrong z^2 mismatches',wrong,'identity cases',identities,'hash',hashlib.sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest(),'elapsed',time.perf_counter()-start)
for n in (r,x*x):
    start=time.perf_counter()
    for Q in rows:jmul(n,Q)
    print('scalar',n.bit_length(),n.bit_count(),'elapsed',time.perf_counter()-start)
