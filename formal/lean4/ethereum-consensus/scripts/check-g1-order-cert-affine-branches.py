"""Development-only exact integer comparison; not a Lean runtime oracle."""
from math import gcd
c=[0]*5
for d in range(2,19):
    for z in range(d):
        for x in range(d):
            for q in range(d):
                h=(q*z*z-x)%d
                t=(q*z*z*z-x)%d
                if gcd(z,d)==1:
                    i=pow(z,-1,d)
                    px=x*i*i%d
                    py=x*i*i*i%d
                    assert (h==0)==(px==q) and (t==0)==(py==q)
                    c[0]+=1
                    c[1]+=h==0
                    c[2]+=t==0
                    c[3]+=(t==0)!=(px==q)
                elif q!=x and (z*z*q)%d==(z*z*x)%d:
                    c[4]+=1
assert c==[17068,1242,1242,1840,5098]
print(','.join(map(str,c)))
