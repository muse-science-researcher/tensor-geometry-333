# Independent check of 8336 >>313: (15,4,2) dropping-term bound.
from itertools import combinations
from collections import Counter

def rank_gf2(rows):
    rows=[r for r in rows if r]; r=0
    for c in (1,0):
        piv=[x for x in rows if (x>>c)&1]
        if piv:
            r+=1; p=piv[0]; rows=[x^p if (x>>c)&1 and x!=p else x for x in rows if x!=p]
    return r

cnt=Counter(); bad=[]
for mask in range(1<<16):
    V=[(mask>>(2*i))&3 for i in range(8)]  # rows as 2-bit vectors
    if rank_gf2(V)<2: continue
    terms=[V[0:2],V[2:4],V[4:6],V[6:8]]
    drop=[i for i in range(4) if rank_gf2([r for j,t in enumerate(terms) if j!=i for r in t])<2]
    cnt[len(drop)]+=1
    if len(drop)==2:
        rest=[j for j in range(4) if j not in drop]
        # remaining two terms zero; each dropping term rank exactly1; lines distinct
        if any(any(terms[j]) for j in rest): bad.append((mask,'rest-nonzero'))
        if any(rank_gf2(terms[i])!=1 for i in drop): bad.append((mask,'drop-rank'))
        lines=[next(r for r in terms[i] if r) for i in drop]
        if lines[0]==lines[1]: bad.append((mask,'same-line'))
    if len(drop)>2: bad.append((mask,'>2'))
print('GF(2) census dropping counts:',dict(sorted(cnt.items())),'total',sum(cnt.values()))
print('characterisation violations:',len(bad))
assert cnt==Counter({0:55998,1:8448,2:324}) and not bad
# complement warning: V drops {0,1}, U drops {2,3} => no 3-subset full on both sides
for dv in combinations(range(4),2):
    du=tuple(j for j in range(4) if j not in dv)
    full=[i for i in range(4) if i not in dv and i not in du]
    assert full==[]
print('complement-drop: no common full 3-subset, as claimed')
print('ALL PASS')
