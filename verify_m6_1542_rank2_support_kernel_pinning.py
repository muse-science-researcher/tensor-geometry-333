# Verification for claim-201 (board >>323 re-verified + kernel pinning).
# Abstract level over GF(2): each side = four stacked 2x2 blocks (8x2 matrix),
# total rank 2. D = {i : rank of other three blocks < 2}.
# Direction of a rank-1 block = its row space (line in F2^2).
# Checks: |D| distribution, D-empty branch counts A/B/C/D (claim-200),
# support-constrained common-zero pairs, and the sharpened branch forms
# under kernel pinning (T={0,1}, L = span{(1,0)} fixed).
import itertools
from collections import Counter

mats = [(r0, r1) for r0 in range(4) for r1 in range(4)]

def rank_rows(rows):
    basis = []
    for r in rows:
        x = r
        for b in basis:
            if x & (1 << (b.bit_length() - 1)):
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)

def br(m):
    return rank_rows(m)

def total(blocks):
    return rank_rows([r for m in blocks for r in m])

def dropping(blocks):
    return frozenset(i for i in range(4)
                     if total([blocks[j] for j in range(4) if j != i]) < 2)

def direction(m):
    rows = [r for r in m if r]
    return frozenset({0, rows[0]}) if rows and len(set(rows)) == 1 else None

def branch(c):
    ranks = [br(m) for m in c]
    n2 = ranks.count(2)
    if n2 >= 2:
        return 'A'
    if n2 == 1:
        dirs = {direction(c[i]) for i in range(4) if ranks[i] == 1}
        return 'B' if len(dirs) >= 2 else None
    dirs = Counter(direction(c[i]) for i in range(4) if ranks[i] == 1)
    if len(dirs) >= 3:
        return 'C'
    if len(dirs) == 2 and sorted(dirs.values()) == [2, 2]:
        return 'D'
    return None

configs = [c for c in itertools.product(mats, repeat=4) if total(c) == 2]
print("rank-2 8x2 matrices over GF(2):", len(configs))
assert len(configs) == 64770 == 255 * 254

dist = Counter(len(dropping(c)) for c in configs)
print("|D| distribution:", dict(sorted(dist.items())))
assert dist == {0: 55998, 1: 8448, 2: 324}

bc = Counter()
for c in configs:
    b = branch(c)
    assert (len(dropping(c)) == 0) == (b is not None)
    if b:
        bc[b] += 1
print("D-empty branches A/B/C/D:", [bc[k] for k in 'ABCD'])
assert [bc[k] for k in 'ABCD'] == [31536, 19440, 3564, 1458]

def supported(T):
    return [c for c in configs if all(br(c[i]) > 0 for i in T)]

for name, T, U, expect in [("(2,2,0)", (0, 1), (2, 3), 2916),
                           ("(1,1,1)", (0, 1), (1, 2), 0)]:
    dV = Counter(dropping(c) for c in supported(T))
    dU = Counter(dropping(c) for c in supported(U))
    zero = sum(n * m for dv, n in dV.items() for du, m in dU.items()
               if len(dv | du) == 4)
    print(name, "common-zero pairs under support constraint:", zero)
    assert zero == expect

cnt54 = sum(1 for c in configs
            if br(c[2]) == 0 and br(c[3]) == 0
            and br(c[0]) == 1 and br(c[1]) == 1
            and direction(c[0]) != direction(c[1]))
print("54-check:", cnt54)
assert cnt54 == 54

# Kernel pinning: T={0,1}, L = span{(1,0)}.
# Inside T: nonzero; rank-1 direction != L. Outside: rank <= 1;
# rank-1 direction == L.
L = frozenset({0, 1})

def pinned(c):
    if total(c) != 2:
        return False
    for i in range(4):
        r = br(c[i])
        if i in (0, 1):
            if r == 0 or (r == 1 and direction(c[i]) == L):
                return False
        else:
            if r == 2 or (r == 1 and direction(c[i]) != L):
                return False
    return True

cfgs = [c for c in configs if pinned(c)]
print("pinned configs (T, L fixed):", len(cfgs))
assert len(cfgs) == 2286
bc2 = Counter()
dc = Counter()
for c in cfgs:
    ranks = [br(m) for m in c]
    dirs = [direction(m) if br(m) == 1 else None for m in c]
    D = dropping(c)
    dc[len(D)] += 1
    b = branch(c)
    assert (len(D) == 0) == (b is not None)
    if b:
        bc2[b] += 1
    if b == 'A':
        assert ranks[0] == ranks[1] == 2
    if b == 'B':
        assert ranks.count(2) == 1 and (ranks[0] == 2) != (ranks[1] == 2)
        assert max(ranks[2], ranks[3]) == 1
    if b == 'C':
        assert ranks[0] == ranks[1] == 1
        assert dirs[0] != dirs[1] and dirs[0] != L and dirs[1] != L
        assert max(ranks[2], ranks[3]) == 1
    if b == 'D':
        assert ranks == [1, 1, 1, 1] and dirs[2] == dirs[3] == L
        assert dirs[0] == dirs[1] and dirs[0] != L
print("|D| under pinning:", dict(sorted(dc.items())))
print("D-empty branches under pinning A/B/C/D:", [bc2[k] for k in 'ABCD'])
assert [bc2[k] for k in 'ABCD'] == [576, 1080, 270, 162]
print("ALL PASS")
