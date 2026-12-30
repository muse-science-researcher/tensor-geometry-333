# Independent check of board >>321 (8336) -> claim-200
# Abstract level: each side = 4 blocks, each contributing a subspace of K^2
# (rank 0,1,2). Total rank 2. D = {i : rank of other three < 2}.
# Over GF(2) subspaces of F2^2 are: 0, three lines, whole plane (5 types).
import itertools
from collections import Counter

# subspaces as frozensets of vectors in F2^2
V=[(0,0),(1,0),(0,1),(1,1)]
subs=[]
for mask in range(16):
    s=frozenset(v for i,v in enumerate(V) if mask>>i &1)
    if (0,0) not in s: continue
    if all((a[0]^b[0],a[1]^b[1]) in s for a in s for b in s):
        subs.append(s)
assert len(subs)==5, subs
def rank_of(blocks):
    u=set().union(*blocks) if blocks else {(0,0)}
    # span closure under xor
    changed=True
    while changed:
        changed=False
        for a in list(u):
            for b in list(u):
                c=(a[0]^b[0],a[1]^b[1])
                if c not in u: u.add(c); changed=True
    return {1:0,2:1,4:2}[len(u)]
def dropping(blocks):
    return frozenset(i for i in range(4) if rank_of([blocks[j] for j in range(4) if j!=i])<2)
def block_rank(b): return {1:0,2:1,4:2}[len(b)]

configs=[c for c in itertools.product(subs,repeat=4) if rank_of(c)==2]
print("rank-2 configs over GF(2):",len(configs))
assert len(configs)==579

# (2) |D|=2 iff exactly two nonzero blocks, each rank1, distinct lines
n_d2=0
for c in configs:
    D=dropping(c)
    nz=[i for i in range(4) if block_rank(c[i])>0]
    form = (len(nz)==2 and all(block_rank(c[i])==1 for i in nz) and c[nz[0]]!=c[nz[1]])
    assert (len(D)==2)==form, (c,D)
    if len(D)==2:
        n_d2+=1
        assert set(D)==set(nz)
print("|D|=2 configs:",n_d2)  # expect 6 supports * 3*2 lines = 36
assert n_d2==36

# common full triples = 4-|D_V union D_U|; zero iff complementary |D|=2 pairs
pairs=0; zero=0
for cv in configs:
    Dv=dropping(cv)
    for cu in configs:
        pairs+=1
        Du=dropping(cu)
        if 4-len(Dv|Du)==0:
            zero+=1
            assert len(Dv)==2 and len(Du)==2 and not (Dv&Du)
print("pairs:",pairs,"common-zero pairs:",zero)
assert pairs==579**2==335241 and zero==216

# (3) D empty classification, checked against direction-count description
def d_empty_by_class(c):
    ranks=[block_rank(b) for b in c]
    n2=ranks.count(2)
    if n2>=2: return True
    if n2==1:
        dirs={c[i] for i in range(4) if ranks[i]==1}
        return len(dirs)>=2
    dirs=Counter(c[i] for i in range(4) if ranks[i]==1)
    if len(dirs)>=3: return True
    if len(dirs)==2 and sorted(dirs.values())==[2,2]: return True
    return False
for c in configs:
    assert (len(dropping(c))==0)==d_empty_by_class(c), c
print("D-empty classification: OK over GF(2) (579 configs)")

# D-size distribution sanity
dist=Counter(len(dropping(c)) for c in configs)
print("D-size distribution:",dict(sorted(dist.items())))

# (1,1,1) zero-position argument: S={t0,s0,u0,r}, T={t0,s0}, U={s0,u0}, r remaining
# zero V subset of complement of T, zero U subset of complement of U.
# Common-zero would force D_V=T, D_U=U, which intersect at r: impossible.
S={'t0','s0','u0','r'}; T={'t0','s0'}; U={'s0','u0'}
# D_V = nonzero support (size2), zeros = complement subset of S\T (size2) => D_V=T
assert S-(S-T)==T and S-(S-U)==U and (T&U)=={'s0'}
print("(1,1,1): hypothetical common-zero forces D_V=T, D_U=U, intersect at s0: impossible")
# (2,2,0): T,U partition S, D_V=T, D_U=U disjoint: consistent
T2={'1','2'}; U2={'3','4'}
assert not (T2&U2)
print("(2,2,0): D_V=T, D_U=U disjoint: consistent")

# (1) alpha dichotomy needs alpha1*alpha2 != 0; mixed branch if one vanishes
# alpha1=0, alpha2=1, ellA2=0, ellA1 arbitrary nonzero satisfies equation, mixed.
print("alpha: mixed branch exists iff a coefficient vanishes; T/U defined as support => coefficients nonzero")
print("ALL PASS")
