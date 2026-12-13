import json
from math import gcd
counts = [0]*6
for d in range(2,25):
    for z in range(d):
        unit = gcd(z,d)==1
        i = pow(z,-1,d) if unit else 0
        for x in range(d):
            for y in range(d):
                h = (y*y-x*x*x-4*z**6)%d==0
                u,v = x*pow(i,2,d)%d,y*pow(i,3,d)%d
                a = (v*v-u*u*u-4)%d==0
                if unit:
                    assert h==a
                    counts[0]+=1
                    counts[1]+=h
                    counts[2]+=not h
                    counts[3]+=h and (y*pow(i,2,d)%d)**2%d!=(u**3+4)%d
                elif h:
                    counts[4]+=1
                    counts[5]+=not a
assert all(counts)
print(json.dumps(counts,separators=(',',':')))
