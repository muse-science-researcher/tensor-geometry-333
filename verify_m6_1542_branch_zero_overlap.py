# Verify board >>325 + claim-202 additions, GF(2) pinned configs.
import itertools
from collections import Counter
mats=[(r0,r1) for r0 in range(4) for r1 in range(4)]
def rank_rows(rows):
    basis=[]
    for r in rows:
        x=r
        for b in basis:
            if x&(1<<(b.bit_length()-1)): x^=b
        if x: basis.append(x); basis.sort(reverse=True)
    return len(basis)
def br(m): return rank_rows(m)
def total(blocks): return rank_rows([r for m in blocks for r in m])
def dropping(blocks):
    return frozenset(i for i in range(4) if total([blocks[j] for j in range(4) if j!=i])<2)
def direction(m):
    rows=[r for r in m if r]
    return frozenset({0,rows[0]}) if rows and len(set(rows))==1 else None
def branch(c):
    ranks=[br(m) for m in c]; n2=ranks.count(2)
    if n2>=2: return 'A'
    if n2==1:
        dirs={direction(c[i]) for i in range(4) if ranks[i]==1}
        return 'B' if len(dirs)>=2 else None
    dirs=Counter(direction(c[i]) for i in range(4) if ranks[i]==1)
    if len(dirs)>=3: return 'C'
    if len(dirs)==2 and sorted(dirs.values())==[2,2]: return 'D'
    return None
L=frozenset({0,1})
def pinned(c):
    if total(c)!=2: return False
    for i in range(4):
        r=br(c[i])
        if i in (0,1):
            if r==0 or (r==1 and direction(c[i])==L): return False
        else:
            if r==2 or (r==1 and direction(c[i])!=L): return False
    return True
cfgs=[c for c in itertools.product(mats,repeat=4) if pinned(c)]
print("pinned",len(cfgs)); assert len(cfgs)==2286
bc=Counter(); dc=Counter(); bz=Counter(); b_out=Counter(); dsets=Counter()
for c in cfgs:
    ranks=[br(m) for m in c]; z=ranks.count(0); b=branch(c); D=dropping(c)
    dc[len(D)]+=1; dsets[D]+=1
    if b:
        bc[b]+=1; bz[(b,z)]+=1
        if b=='B': b_out[sum(1 for i in (2,3) if ranks[i]==1)]+=1
    # A & z=2 characterization
    assert (b=='A' and z==2)==(ranks[0]==ranks[1]==2 and ranks[2]==ranks[3]==0)
    if b in ('B','C'): assert z<=1
    if b=='D': assert z==0
print("branches",[bc[k] for k in 'ABCD']); assert [bc[k] for k in 'ABCD']==[576,1080,270,162]
print("|D|",dict(sorted(dc.items()))); assert dc=={0:2088,1:180,2:18}
print("D sets |D|=2:",{tuple(sorted(k)):v for k,v in dsets.items() if len(k)==2})
assert all(k==frozenset({0,1}) for k in dsets if len(k)==2)
print("branch x z:",dict(sorted(bz.items())))
assert bz[('A',2)]==36 and all(bz[(b,2)]==0 for b in 'BCD')
print("B outside rank1 count:",dict(sorted(b_out.items())))
# z=2 pinned configs by T-block ranks
z2=Counter()
for c in cfgs:
    ranks=[br(m) for m in c]
    if ranks.count(0)==2:
        assert ranks[2]==ranks[3]==0
        z2[(ranks[0],ranks[1],branch(c),len(dropping(c)))]+=1
print("z=2 by (rankT0,rankT1,branch,|D|):",dict(sorted(z2.items(),key=str)))
print("ALL PASS")
