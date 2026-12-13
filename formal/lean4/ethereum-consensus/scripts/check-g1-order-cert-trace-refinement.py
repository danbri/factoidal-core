# Development-only independent affine comparator; not a protocol implementation.
from math import gcd
P=int('1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab',16)
R=int('73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001',16)
G=tuple(int(x,16) for x in ('17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb','08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1'))
O=(0,1,0)
def trace(p,k,g):
    def f(x):return x%p
    def unit(x):return gcd(x,p)==1
    def valid(a):
        x,y,z=a
        return all(0<=v<p for v in a) and (a==O if z==0 else unit(z) and f(y*y-x*x*x-4*z**6)==0)
    def double(a):
        x,y,z=a
        if z==0 or y==0:return O
        if not unit(y):raise ValueError('nonunit')
        aa=f(x*x); b=f(y*y); c=f(b*b); d=f(4*x*b); e=f(3*aa); X=f(e*e-2*d)
        return X,f(e*(d-X)-8*c),f(2*y*z)
    def mixed(a):
        x,y,z=a;u,v=g
        if z==0:return u,v,1
        U=f(u*z*z); S=f(v*z*z*z); h=f(U-x); t=f(S-y)
        if h==0:
            if t==0:return double(a)
            if not unit(t) or f(S+y)!=0:raise ValueError('nonunit')
            return O
        if not unit(h):raise ValueError('nonunit')
        hh=f(h*h); hhh=f(h*hh); V=f(x*hh); X=f(t*t-hhh-2*V)
        return X,f(t*(V-X)-y*hhh),f(z*h)
    def affine(a):
        x,y,z=a
        if not z:return None
        return f(x*pow(z,-2,p)),f(y*pow(z,-3,p))
    def add(A,B):
        if A is None:return B
        if B is None:return A
        x,y=A;u,v=B
        if x==u and f(y+v)==0:return None
        m=f((3*x*x)*pow(2*y,-1,p)) if x==u else f((v-y)*pow(u-x,-1,p))
        X=f(m*m-x-u);return X,f(m*(x-X)-y)
    assert gcd(p,6)==1 and valid((*g,1))
    a=O; ref=None; rows=[]; comparisons=0
    for bit in bin(k)[2:]:
        a=double(a)
        if not valid(a):raise ValueError('nonunit')
        ref=add(ref,ref);assert affine(a)==ref;comparisons+=1
        if bit=='1':
            a=mixed(a)
            if not valid(a):raise ValueError('nonunit')
            ref=add(ref,g);assert affine(a)==ref;comparisons+=1
        rows.append(a)
    return rows,comparisons
rows,n=trace(P,R,G);assert len(rows)==255 and rows[-1]==O and all(a[2]!=0 for a in rows[:-1]);print('fixed prefixes',len(rows),'affine comparisons',n)
for k in [R-1,R+1]:assert trace(P,k,G)[0][-1]!=O
assert trace(P,R,(G[0],P-G[1]))[0][-1]==O
assert trace(P,R,(0,2))[0][-1]!=O
try:trace(35,2,(21,5));raise AssertionError('accepted nonunit')
except ValueError:pass
print('five controls passed')
