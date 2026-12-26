#!/usr/bin/env python3
"""F_5 sanity check for claim-139 (docs/m6-f2-55-kernel-g-independence.md).

Six abstract models: ker pi nonzero/zero x g pure A / pure B / mixed,
all satisfying Delta=v0 g+v1' b rank 2, b Delta=b, b v0=0, b v1'=1,
im Delta cap ker b = span(v0), b1=b2=0, b3,b4!=0, g3=g4=0,
g_j=gamma_j l_P (j=5,6).  Blocks dims 2,2,2,2,3,3 (total 14).
Linear-algebra sanity check; the argument is field-independent.
"""
import itertools

P = 5
DIMS = [2, 2, 2, 2, 3, 3]
OFF = [0, 2, 4, 6, 8, 11]
N = 14


def vec(block, idx):
    v = [0] * N
    v[OFF[block] + idx] = 1
    return v


def cov(block, idx):
    return vec(block, idx)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % P


def matvec(M, x):
    return [dot(row, x) for row in M]


def rank(rows):
    rows = [r[:] for r in rows]
    r = 0
    for c in range(N):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] % P), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], -1, P)
        rows[r] = [(x * inv) % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


b = [0] * N
for blk in (2, 3, 4, 5):
    b[OFF[blk]] = 1
v1 = vec(2, 0)
assert dot(b, v1) == 1

v0s = {"ker_nonzero": vec(0, 0), "ker_zero": vec(2, 1)}
gs = {}
gA = cov(0, 0)
gB = cov(4, 2)
gs["pure_A"] = gA
gs["pure_B"] = gB
gs["mixed"] = [(x + y) % P for x, y in zip(gA, gB)]

for (kname, v0), (gname, g) in itertools.product(v0s.items(), gs.items()):
    assert dot(b, v0) == 0 and any(v0)
    # Delta = v0 g^T + v1 b^T
    D = [[(v0[i] * g[j] + v1[i] * b[j]) % P for j in range(N)] for i in range(N)]
    assert rank(D) == 2, (kname, gname)
    # b Delta = b
    assert [sum(b[i] * D[i][j] for i in range(N)) % P for j in range(N)] == b
    # im Delta cap ker b = span(v0): Delta x = g(x) v0 + b(x) v1
    for x in ([1 if i == j else 0 for i in range(N)] for j in range(N)):
        y = matvec(D, x)
        if dot(b, y) == 0:
            assert y == [(dot(g, x) * v) % P for v in v0]
    # ker pi: v0 blocks 3..6 vanish iff ker_nonzero
    rest = v0[OFF[2]:]
    assert (not any(rest)) == (kname == "ker_nonzero")
    # g type
    g12 = any(g[:OFF[2]])
    gamma = (g[OFF[4] + 2], g[OFF[5] + 2])
    assert g[OFF[2]:OFF[4]] == [0] * 4  # g3=g4=0
    typ = ("mixed" if g12 and any(gamma) else
           "pure_A" if g12 else "pure_B")
    assert typ == gname, (kname, gname, typ)
    gv0 = dot(g, v0)
    expect = 1 if (kname == "ker_nonzero" and gname != "pure_B") else 0
    assert gv0 == expect, (kname, gname, gv0)
    print(kname, gname, "g(v0)=", gv0, "OK")

print("6 combinations realised in abstract model; PASS")
