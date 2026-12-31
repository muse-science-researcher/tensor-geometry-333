# Verify board >>327 counts + claim-203 additions, GF(2) pinned configs.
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
assert len(cfgs)==2286, len(cfgs)
dc=Counter(); bz=Counter(); out=Counter(); z2=Counter()
for c in cfgs:
    ranks=[br(m) for m in c]; z=ranks.count(0); b=branch(c)
    dc[len(dropping(c))]+=1
    if b:
        bz[(b,z)]+=1
        out[(b,sum(1 for i in (2,3) if ranks[i]==1))]+=1
    if z==2:
        assert ranks[2]==ranks[3]==0
        z2[(tuple(sorted((ranks[0],ranks[1]),reverse=True)),len(dropping(c)))]+=1
print("pinned",len(cfgs),"|D|",dict(sorted(dc.items())))
assert dc=={0:2088,1:180,2:18}
print("branch x z",dict(sorted(bz.items())))
assert [bz[('A',z)] for z in (0,1,2)]==[324,216,36]
assert [bz[('B',z)] for z in (0,1,2)]==[648,432,0]
assert [bz[('C',z)] for z in (0,1,2)]==[162,108,0]
assert [bz[('D',z)] for z in (0,1,2)]==[162,0,0]
print("branch x outside-rank1-count",dict(sorted(out.items())))
# >>327: B outside 1/2 = 432/648 (=z 1/0); A 0/1/2=36/216/324; C 1/2=108/162; D 2 only
assert (out[('B',1)],out[('B',2)])==(432,648)
assert [out[('A',k)] for k in (0,1,2)]==[36,216,324]
assert (out[('C',1)],out[('C',2)])==(108,162)
assert out[('D',2)]==162 and out[('D',0)]==out[('D',1)]==0
print("z=2 by (T ranks, |D|)",dict(sorted(z2.items(),key=str)))
assert z2[((2,2),0)]==36 and z2[((2,1),1)]==72 and z2[((1,1),2)]==18
print("ALL PASS")
