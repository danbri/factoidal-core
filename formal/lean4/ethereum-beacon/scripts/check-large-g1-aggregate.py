import hashlib
import pathlib
import subprocess
import sys

P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
G = (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
     0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)

def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    m = ((3*x*x * pow(2*y, -1, P)) if x == u else ((v-y)*pow((u-x) % P, -1, P))) % P
    z = (m*m-x-u) % P
    return z, (m*(x-z)-y) % P

def enc(a):
    x,y = a
    return ((1<<383) + ((1<<381) if y > (P-1)//2 else 0) + x).to_bytes(48,'big')

def cases():
    points = []
    q = None
    for _ in range(1025):
        q = add(q,G)
        assert (q[1]*q[1]-q[0]**3-4)%P == 0
        points.extend([q,(q[0],(-q[1])%P)])
    assert len(set(points)) == 2050
    perm = points[:2049]
    perm[-2],perm[-1] = perm[-1],perm[-2]
    expected_hashes = ['a03f30fb897914a71d1e646517390c1ffeea0453b414feb1d2530ca6f91fcc35','01fc5c155eb2250a93bef239ace1446c2b7fe55235e1a39ea8a03da9f213042c','ab88fc197346fbe9da0f1d52cb129e975645891e4de309b520e42a69027c8d30','91adf67aaacd69f5886362ed822783edcc128a3af53b7585f112e6179d4fb00a','097bedb20e60fdc26d56e22c7d5dcd67761284f7e044c64919595494c89a24ed']
    rows = []
    for n, seq, digest in zip(['prefix2047','prefix2048','ordered2049','permuted2049','zero2050'], [points[:2047],points[:2048],points[:2049],perm,points], expected_hashes):
        acc = None
        for pt in seq:
            acc = add(acc,pt)
        raw = b''.join(map(enc,seq))
        assert hashlib.sha256(raw).hexdigest() == digest
        rows.append((n,raw,'none' if acc is None else str(int.from_bytes(enc(acc),'big'))))
    assert rows[2][2] == rows[3][2] != 'none'
    assert rows[1][2] == rows[4][2] == 'none'
    rows.extend([('empty',b'','none'),('infinity',b'\xc0'+bytes(47),'none'),('invalid_after_cancelling_chunk',rows[1][1]+bytes(48),'none')])
    return rows

if __name__ == '__main__':
    rows = cases()
    if len(sys.argv) == 2 and sys.argv[1] == '--self-test':
        print(f'{len(rows)} oracle cases prepared; five pinned hashes matched')
    else:
        exe, directory = sys.argv[1:]
        root = pathlib.Path(directory)
        root.mkdir(parents=True,exist_ok=True)
        for name, raw, expected in rows:
            f = root / (name+'.bin')
            f.write_bytes(raw)
            actual = subprocess.run([exe,str(f)],check=True,capture_output=True,text=True,timeout=180).stdout.strip()
            if actual != expected:
                raise AssertionError((name,expected,actual))
            print(name, 'PASS', hashlib.sha256(raw).hexdigest(), flush=True)
