# Independent bounded brute-force inverse and direct power oracle.
from math import gcd
pairs=coords=wrong=nonunit=0
for d in range(2,49):
    for z in range(d):
        inv=[i for i in range(d) if i*z%d==1]
        assert len(inv)==int(gcd(z,d)==1)
        if not inv:
            nonunit+=1
            continue
        pairs+=1
        i=inv[0]
        for x in range(d):
            for k in (2,3):
                n=x*pow(i,k,d)%d
                assert 0<=n<d and n*pow(z,k,d)%d==x
                coords+=1
        for j in range(d):
            if j!=i:
                assert j*z%d!=1
                wrong+=1
assert (pairs,coords,wrong,nonunit)==(711,45924,22251,464)
print(dict(pairs=pairs,coords=coords,wrong=wrong,nonunit=nonunit))
