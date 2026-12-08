# Development-only independent terminal-identity inventory and affine comparator.
from itertools import product
from math import gcd
checks=valid=mutants=collapse=0
for m in range(2,65):
    for d in range(2,m+1):
        if m%d:continue
        for x,y in product(range(m),repeat=2):
            checks+=1
            a=(x,y,0)
            if a==(0,1,0):
                valid+=1
                assert tuple(v%d for v in a)==(0,1,0)
            else:mutants+=1
        for z in range(1,m):
            if z%d==0:
                collapse+=1
                assert gcd(z,m)!=1
assert (checks,valid,mutants,collapse)==(361076,216,360860,1107)
print(checks,valid,mutants,collapse)
p=int('1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab',16)
r=int('73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001',16)
g=tuple(int(x,16) for x in ('17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb','08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1'))
def add(a,b):
    if a is None:return b
    if b is None:return a
    x,y=a;u,v=b
    if x==u and (y+v)%p==0:return None
    m=((3*x*x)*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
    X=(m*m-x-u)%p
    return X,(m*(x-X)-y)%p
for k in (r-1,r,r+1):
    a=None
    for b in bin(k)[2:]:
        a=add(a,a)
        if b=='1':a=add(a,g)
    assert (a is None)==(k==r)
print('actual order return and two neighbouring-scalar controls passed')
