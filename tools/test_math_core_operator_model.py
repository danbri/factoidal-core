from itertools import product
from random import Random
from collections import Counter

# Classes after inFlowKids and namespace selection, except foreignMo and foreignGroup
# retain their local name for the namespace mutation. Missing nodes are foreign.
KINDS = ('mo','space','script','group','other','foreignMo','foreignGroup')
CHILDREN = ((), (0,), (1,), (0,0), (0,1), (1,0), (1,1))

def node(g,i):
    return g[i] if 0 <= i < len(g) else ('other', ())

def space(g,f,i):
    if not f: return False
    k,cs=node(g,i)
    return k=='space' or (k=='group' and all(space(g,f-1,j) for j in cs))

def original(g,f,i):
    if not f: return None
    k,cs=node(g,i)
    if k=='mo': return i
    if k=='script': return original(g,f-1,cs[0]) if cs else None
    if k=='group':
        ops=[r for j in cs if (r:=original(g,f-1,j)) is not None]
        if len(ops)==1 and all(original(g,f-1,j) is not None or space(g,f-1,j) for j in cs):
            return ops[0]
    return None

def search(g,f,i,mut=None):
    while f:
        k,cs=node(g,i)
        if mut=='namespace': k={'foreignMo':'mo','foreignGroup':'group'}.get(k,k)
        if k=='mo': return i
        if k=='script':
            if not cs: return None
            i=cs[-1] if mut=='last' else cs[0]
        elif k=='group':
            keep=[j for j in cs if not space(g,f-1,j)]
            if mut=='dedup': keep=list(dict.fromkeys(keep))
            if mut=='ignore_side' and keep: keep=keep[:1]
            if mut=='ignore_space': keep=list(cs)
            if len(keep)!=1: return None
            i=keep[0]
        else: return None
        f-=1
    if mut=='zero' and node(g,i)[0]=='mo': return i
    return None

mutants=('namespace','last','dedup','ignore_side','ignore_space','zero')
counts=Counter(); mutations=Counter()
def check(g,f,i):
    old=original(g,f,i); new=search(g,f,i)
    assert old==new, (g,f,i,old,new)
    assert not space(g,f,i) or old is None, (g,f,i)
    counts['equivalence']+=1; counts['disjointness']+=1
    for m in mutants:
        mutations[m]+=search(g,f,i,m)!=old

for g in product(tuple(product(KINDS,CHILDREN)),repeat=2):
    for f in range(6):
        for i in range(3): check(g,f,i)
rng=Random(20261214)
for _ in range(2000):
    n=rng.randrange(1,13)
    g=tuple((rng.choice(KINDS),tuple(rng.randrange(n+1) for _ in range(rng.randrange(5)))) for _ in range(n))
    for f in range(8):
        for i in range(n+1): check(g,f,i)
# Wide group with exactly one operator, and duplicate occurrence of that operator.
for n in (0,1,10,10000):
    for tail in ((1,), (1,1), ()):
        g=(('group',(2,)*n+tail),('mo',()),('space',()))
        for f in range(4): check(g,f,0)
# Stack-only candidate can follow a long script chain; recursive oracle is not run here.
n=10000
g=tuple(('script',(i+1,)) for i in range(n))+(('mo',()),)
assert search(g,n+1,0)==n
assert search(g,n,0) is None
assert all(mutations[m]>0 for m in mutants),mutations
print(dict(counts)); print(dict(mutations)); print('wide max children=10002; deep script=10000 edges; two deep candidate-only checks')
