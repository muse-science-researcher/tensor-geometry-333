#!/usr/bin/env python3
"""All-p canonical Koszul census for coordinate S, dims 1..8 (claim-027).

For V = A/S (dim d = 9 - dim S) and every p = 0..d-1, the canonical
Koszul flattening B* (x) Lambda^p V -> Lambda^{p+1} V (x) C (and the
transposed orientation) has per-rank-one-term contribution at most
C(d-1, p), so L(S) >= ceil(rank / C(d-1,p)).  Ranks mod 1000003
(lower-bounding characteristic-0 rank); max of the two orientations.

Positive controls: p=2 reproduces the known censuses (dim3 max
105/114/120/126, dim4 57/66/69, dim5 24/27/30, dim6 6/9).
Result: no p improves the dimension-only capacity table
m(S) <= r-14/r-12/r-10/r-8/r-6/r-6/r-3 (dim2..8; dim2/3 use the
stronger claim-022/023 arguments, canonical Koszul alone gives
13/11 there).  Minimizers: dim5 p=1,2 minimum 24 exactly when the
complement is a 2-row x 2-column subgrid (9 sets); dim6 p=2
minimum 6 exactly when the complement is an L-tromino in such a
subgrid (36 sets); dim4 p=1 minimum 36 exactly for S a 2-row x
2-column subgrid (9 sets), below the p=2 value 57/6.
Hand-proof status: the uniform bounds are claim-022..026; this
census only shows the canonical-Koszul + torus-degeneration method
cannot raise them.  Not Lean-formalised.
"""
import itertools
from math import comb,ceil
from collections import Counter
P=1000003
def rank_mod(mat):
    m=[row[:] for row in mat]; r=0; cols=len(m[0]) if m else 0
    for c in range(cols):
        piv=next((i for i in range(r,len(m)) if m[i][c]%P),None)
        if piv is None: continue
        m[r],m[piv]=m[piv],m[r]; inv=pow(m[r][c],P-2,P); m[r]=[x*inv%P for x in m[r]]
        for i in range(len(m)):
            if i!=r and m[i][c]:
                f=m[i][c]; m[i]=[(a-f*b)%P for a,b in zip(m[i],m[r])]
        r+=1
        if r==len(m): break
    return r
def koszul(cells,p,swap=False):
    d=len(cells); entries=[]
    for ai,(i,j) in enumerate(cells):
        for k in range(3):
            b=j*3+k; c=k*3+i
            entries.append((ai,c,b) if swap else (ai,b,c))
    dom=[(x,sub) for x in range(9) for sub in itertools.combinations(range(d),p)]
    cod=[(sub,y) for sub in itertools.combinations(range(d),p+1) for y in range(9)]
    ci={c:i for i,c in enumerate(cod)}; di={c:i for i,c in enumerate(dom)}
    mat=[[0]*len(dom) for _ in cod]
    for ai,b,c in entries:
        for sub in itertools.combinations(range(d),p):
            if ai in sub: continue
            Q=tuple(sorted(sub+(ai,))); sign=(-1)**sum(1 for s in sub if s>ai)
            mat[ci[(Q,c)]][di[(b,sub)]]=(mat[ci[(Q,c)]][di[(b,sub)]]+sign)%P
    return rank_mod(mat)
for dim in range(1,9):
    d=9-dim
    for p in range(0,d):
        vals=[]
        for S in itertools.combinations(range(9),dim):
            cells=[(c//3,c%3) for c in range(9) if c not in S]
            vals.append(max(koszul(cells,p),koszul(cells,p,True)))
        per=comb(d-1,p)
        print(f"dim{dim} d{d} p{p} per{per} minmax{min(vals)} dist{dict(sorted(Counter(vals).items()))} L>={ceil(min(vals)/per)}")
