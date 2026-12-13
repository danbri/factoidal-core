counts = [0, 0, 0, 0]
for d in (5, 7, 11, 13, 17, 19, 23, 29, 31):
    pts = [(x,y) for x in range(d) for y in range(d) if (y*y-x*x*x-4)%d == 0]
    for x,y in pts:
        for z in range(1,d):
            X,Y = x*z*z%d,y*z*z*z%d
            i = pow(z,-1,d)
            assert (X*i*i%d,Y*i*i*i%d)==(x,y)
            for u,v in pts:
                if u != x: continue
                h,t = (u*z*z-X)%d,(v*z*z*z-Y)%d
                assert h==0 and (t==0)==(y==v)
                if y == v: counts[0]+=1
                else:
                    assert y+v==d
                    counts[1]+=1
            for v in range(d):
                if (x,v) not in pts and v!=y and v+y!=d: counts[2]+=1
for d in (8,9,15,21,25,27):
    for x in range(d):
        ys=[y for y in range(d) if (y*y-x*x*x-4)%d==0]
        counts[3]+=sum(y!=v and y+v!=d for y in ys for v in ys)
assert all(counts)
print(','.join(map(str,counts)))
