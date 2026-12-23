"""Exact certificate for claims 058-060. Python 3.9+, standard library."""
from itertools import combinations, combinations_with_replacement as multisets, permutations, product
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import prod
# https://github.com/muse-science-researcher/tensor-geometry-333/blob/main/radical_degree18_coefficients.json
# SHA256 d95e79461be5111d876fc968fabc359ed9815e34a77751afba7ec46863da8b0c
DATA={'description': 'Explicit degree-18 radical formula (claim-055): c_J cubic in 6-brackets, sector '
                '(a,b,eps)=(1,1,-1), 248 signed orbits under S3xS3 character equivariance as in '
                'verify_koszul_slice_radical_degree18.py; only nonzero orbit coefficients listed. Expanded: '
                '570 of 7741 balanced vars nonzero. Coefficients are exact rationals.',
 'nonzero_orbits': 19,
 'orbits_total': 248,
 'sector': {'a': 1, 'b': 1, 'eps': -1},
 'terms': [{'coefficient': '-1/3',
            'orbit': 0,
            'representative': {'J': [0, 0, 0],
                               'brackets': [[0, 1, 2, 3, 4, 5], [1, 2, 4, 6, 7, 8], [2, 4, 5, 6, 7, 8]],
                               'sign': 1}},
           {'coefficient': '-1/3',
            'orbit': 6,
            'representative': {'J': [0, 0, 0],
                               'brackets': [[0, 1, 2, 3, 4, 7], [1, 2, 5, 6, 7, 8], [2, 3, 4, 5, 7, 8]],
                               'sign': 1}},
           {'coefficient': '1/3',
            'orbit': 16,
            'representative': {'J': [0, 0, 0],
                               'brackets': [[0, 1, 2, 3, 4, 8], [1, 2, 4, 6, 7, 8], [2, 3, 4, 5, 7, 8]],
                               'sign': 1}},
           {'coefficient': '-1/3',
            'orbit': 18,
            'representative': {'J': [0, 0, 0],
                               'brackets': [[0, 1, 2, 3, 7, 8], [0, 1, 4, 5, 7, 8], [2, 3, 4, 5, 7, 8]],
                               'sign': 1}},
           {'coefficient': '1/3',
            'orbit': 20,
            'representative': {'J': [0, 0, 0],
                               'brackets': [[0, 1, 2, 3, 7, 8], [1, 2, 3, 4, 5, 7], [2, 4, 5, 6, 7, 8]],
                               'sign': 1}},
           {'coefficient': '1/3',
            'orbit': 21,
            'representative': {'J': [0, 0, 0],
                               'brackets': [[0, 1, 2, 3, 7, 8], [1, 2, 3, 4, 7, 8], [2, 3, 4, 5, 7, 8]],
                               'sign': 1}},
           {'coefficient': '1/3',
            'orbit': 24,
            'representative': {'J': [0, 0, 0],
                               'brackets': [[0, 1, 2, 4, 5, 7], [0, 1, 4, 5, 6, 8], [2, 4, 5, 6, 7, 8]],
                               'sign': 1}},
           {'coefficient': '-1/3',
            'orbit': 27,
            'representative': {'J': [0, 0, 0],
                               'brackets': [[0, 1, 2, 4, 5, 7], [0, 2, 4, 5, 6, 7], [2, 4, 5, 6, 7, 8]],
                               'sign': 1}},
           {'coefficient': '1',
            'orbit': 92,
            'representative': {'J': [0, 0, 1],
                               'brackets': [[0, 1, 2, 3, 5, 6], [0, 1, 4, 5, 7, 8], [2, 4, 5, 6, 7, 8]],
                               'sign': 1}},
           {'coefficient': '-1',
            'orbit': 97,
            'representative': {'J': [0, 0, 1],
                               'brackets': [[0, 1, 2, 3, 5, 6], [1, 2, 4, 5, 6, 7], [2, 4, 5, 6, 7, 8]],
                               'sign': 1}},
           {'coefficient': '1',
            'orbit': 98,
            'representative': {'J': [0, 0, 1],
                               'brackets': [[0, 1, 2, 3, 5, 6], [1, 2, 4, 5, 6, 8], [1, 4, 5, 6, 7, 8]],
                               'sign': 1}},
           {'coefficient': '-1',
            'orbit': 101,
            'representative': {'J': [0, 0, 1],
                               'brackets': [[0, 1, 2, 3, 5, 6], [1, 2, 5, 6, 7, 8], [1, 3, 4, 5, 7, 8]],
                               'sign': 1}},
           {'coefficient': '-2',
            'orbit': 153,
            'representative': {'J': [0, 0, 1],
                               'brackets': [[0, 1, 2, 4, 5, 7], [0, 2, 3, 5, 6, 8], [1, 4, 5, 6, 7, 8]],
                               'sign': 1}},
           {'coefficient': '1',
            'orbit': 168,
            'representative': {'J': [0, 0, 1],
                               'brackets': [[0, 1, 3, 5, 6, 8], [0, 1, 3, 5, 7, 8], [1, 2, 4, 5, 7, 8]],
                               'sign': 1}},
           {'coefficient': '-1',
            'orbit': 170,
            'representative': {'J': [0, 0, 1],
                               'brackets': [[0, 1, 3, 5, 6, 8], [0, 1, 4, 5, 7, 8], [1, 2, 3, 5, 7, 8]],
                               'sign': 1}},
           {'coefficient': '2/3',
            'orbit': 199,
            'representative': {'J': [0, 1, 2],
                               'brackets': [[0, 1, 2, 3, 4, 5], [0, 1, 3, 6, 7, 8], [2, 4, 5, 6, 7, 8]],
                               'sign': 1}},
           {'coefficient': '1',
            'orbit': 203,
            'representative': {'J': [0, 1, 2],
                               'brackets': [[0, 1, 2, 3, 4, 6], [0, 1, 4, 5, 7, 8], [2, 3, 5, 6, 7, 8]],
                               'sign': 1}},
           {'coefficient': '1',
            'orbit': 216,
            'representative': {'J': [0, 1, 2],
                               'brackets': [[0, 1, 2, 3, 4, 6], [1, 2, 3, 5, 6, 8], [1, 4, 5, 6, 7, 8]],
                               'sign': 1}},
           {'coefficient': '1',
            'orbit': 222,
            'representative': {'J': [0, 1, 2],
                               'brackets': [[0, 1, 2, 3, 4, 6], [1, 2, 4, 6, 7, 8], [2, 3, 4, 5, 6, 8]],
                               'sign': 1}}]}
def sign(a):
    return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])

def add(p,q,c=1):
    for k,v in q.items():
        p[k]+=c*v
        if not p[k]: del p[k]
    return p

def mul(*args):
    p=Counter({():1})
    for q in args:
        r=Counter()
        for a,x in p.items():
            for b,y in q.items(): r[tuple(sorted(a+b))]+=x*y
        p=r
    return p

@lru_cache(None)
def straight(M):
    for j,(a,b) in enumerate(zip(M,M[1:])):
        for i in range(6):
            if a[i]<=b[i]: continue
            s=a[i:]+b[:i+1]
            p=Counter()
            for I in combinations(range(7),6-i):
                if I==tuple(range(6-i)): continue
                J=tuple(k for k in range(7) if k not in I)
                u=a[:i]+tuple(s[k] for k in I)
                v=tuple(s[k] for k in J)+b[i+1:]
                if min(len(set(u)),len(set(v)))<6: continue
                N=tuple(sorted(M[:j]+M[j+2:]+(tuple(sorted(u)),tuple(sorted(v)))))
                assert N<M
                add(p,straight(N),-sign(I+J)*sign(u)*sign(v))
            return p
    return Counter({M:1})

def nf(p):
    r=Counter()
    for m,v in p.items():
        if v: add(r,straight(m),v)
    return r

R=range(3)
P=list(permutations(R))
cells=range(9)
def orbit(M,X=(),transpose=False):
    out={}
    for a,b,t in product(P,P,range(1+int(transpose))):
        def f(i):
            x,y=a[i//3],b[i%3]
            return 3*y+x if t else 3*x+y
        L=[tuple(map(f,m)) for m in M]
        k=tuple(sorted(b[i] for i in X)),tuple(sorted(tuple(sorted(m)) for m in L))
        v=prod(map(sign,L))*(sign(b) if X else 1)
        if out.setdefault(k,v)!=v: raise ValueError("inconsistent stabilizer")
    return out

def O(x,y):
    return Counter({m:v for (_,m),v in orbit([map0(x),map0(y)],transpose=True).items()})
def map0(x): return tuple(map(int,x))
o=[O(*s.split()) for s in ['012346 245678','012348 045678','012348 234678','013578 013578','013578 024567']]

def shear(p,d):
    # row or column 0 <- 0 + t*1
    r=Counter()
    for M,v in p.items():
        for i,m in enumerate(M):
            for j,x in enumerate(m):
                if (x//d)%3 or x+d in m: continue
                u=m[:j]+(x+d,)+m[j+1:]
                N=tuple(sorted(M[:i]+M[i+1:]+(tuple(sorted(u)),)))
                r[N]+=sign(u)*v
    return nf(r)

def rref(cols):
    rows=[]
    for k in sorted(set().union(*cols)):
        v=[Fraction(c[k]) for c in cols]
        for i,u in rows:
            z=v[i]
            v=[x-z*y for x,y in zip(v,u)]
        if not any(v): continue
        i=next(i for i,x in enumerate(v) if x)
        v=[x/v[i] for x in v]
        rows=[(j,[x-u[i]*y for x,y in zip(u,v)]) for j,u in rows]+[(i,v)]
    return [list(map(str,u)) for i,u in sorted(rows)]

pairs=set()
for M in multisets(combinations(cells,6),2):
    if all(sum((x//d)%3==i for m in M for x in m)==4 for i in R for d in (1,3)):
        pairs.add(M)
assert len(pairs)==93
for q in o:
    assert set(q)<=pairs
    pairs.difference_update(q)
assert len(pairs)==9
for m in pairs:
    try: orbit(m,transpose=True)
    except ValueError: continue
    raise AssertionError
print('orbit sizes' ,list(map(len,o)))
print('orbit sums',rref(list(map(nf,o))))
print('shear',rref([shear(q,3) for q in o]))
beta12=Counter()
for q,w in zip(o,[4,0,2,-1,-2]): add(beta12,q,w)
assert not shear(beta12,3)
c={J:Counter() for J in multisets(R,3)}
for a in product(R,repeat=3):
    m=tuple(i for i in cells if i%3!=a[i//3])
    c[tuple(sorted(a))][(m,)]=(-1)**sum(a)
D={J:Counter() for J in c}
for term in DATA['terms']:
    r=term['representative']
    for (J,m),v in orbit(r['brackets'],r['J']).items():
        assert m not in D[J]
        D[J][m]=v*Fraction(term['coefficient'])*24
assert sum(map(len,D.values()))==570
def hess():
    def entry(i,j):
        e=Counter()
        for J,q in c.items():
            if i not in J: continue
            l=list(J)
            l.remove(i)
            if j not in l: continue
            w=J.count(i)*l.count(j)
            l.remove(j)
            e[l[0]]=Counter({k:w*v for k,v in q.items()})
        return e
    H={J:Counter() for J in c}
    for a in P:
        E=[entry(i,a[i]) for i in R]
        for x in product(R,repeat=3):
            add(H[tuple(sorted(x))],mul(*(e[j] for e,j in zip(E,x))),sign(a))
    return H
H=hess()
for J in [(0,0,0),(0,0,1),(0,1,2)]:
    print("direct",rref([nf(D[J]),nf(H[J])]+[nf(mul(q,c[J])) for q in o]))
    cols=[nf(q) for q in (D[J],H[J],mul(beta12,c[J]))]
    print(J,list(map(len,cols)),rref(cols))
    assert not add(add(cols[0],cols[1],-1),cols[2],-2)
