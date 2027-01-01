"""claim-218 verification: both-zero ell tests are a line arrangement.

Board >>355: in the both-zero pattern ell_1..ell_4 are fixed first and
D is a free point of P^2 avoiding 4 lines, so pass/fail patterns are
NOT independent (contrast claim-217 pinned patterns).  This script
checks, in exact rational arithmetic, the full classification of
realisable zero sets Z(D) = {i : ell_i(D) = 0} by arrangement type of
the 4 labelled lines, plus the componentwise trichotomy caveat
(pairing x on V(xy): identically zero on one component only).

Method: for each arrangement type give explicit normal vectors, then
collect Z(D) over a grid of rational points plus all pairwise line
intersections (every realisable pattern occurs at a grid point or an
intersection: empty/singleton patterns are open on their stratum,
size>=2 patterns sit at intersections).  Compare with predicted sets.
"""
from fractions import Fraction as F
from itertools import combinations

def dot(a, b):
    return sum(x * y for x, y in zip(a, b))

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def det3(rows):
    a, b, c = rows
    return dot(a, cross(b, c))

def patterns(normals):
    pts = []
    R = range(-3, 4)
    for x in R:
        for y in R:
            for z in R:
                if (x, y, z) != (0, 0, 0):
                    pts.append((F(x), F(y), F(z)))
    for i, j in combinations(range(4), 2):
        p = cross(normals[i], normals[j])
        if p != (0, 0, 0):
            pts.append(tuple(F(v) for v in p))
    out = set()
    for p in pts:
        out.add(frozenset(i + 1 for i in range(4) if dot(normals[i], p) == 0))
    return out

def S(*sets):
    return {frozenset(s) for s in sets}

ALL = [frozenset(c) for r in range(5) for c in combinations((1, 2, 3, 4), r)]

cases = []

# 1. general position: x=0, y=0, z=0, x+y+z=0 (board >>355 example)
n = [(1,0,0),(0,1,0),(0,0,1),(1,1,1)]
dets = [det3([n[i] for i in c]) for c in combinations(range(4), 3)]
assert all(abs(d) == 1 for d in dets), dets
cases.append(("4 distinct, no 3 concurrent", n,
              {s for s in ALL if len(s) <= 2}))  # 11 patterns

# 2. exactly one triple concurrent: x=0,y=0,x+y=0 through [0:0:1], z=0 apart
n = [(1,0,0),(0,1,0),(1,1,0),(0,0,1)]
cases.append(("4 distinct, one triple concurrent", n,
              S((), (1,), (2,), (3,), (4,), (1,4), (2,4), (3,4), (1,2,3))))  # 9

# 3. all 4 concurrent, distinct
n = [(1,0,0),(0,1,0),(1,1,0),(1,-1,0)]
cases.append(("4 distinct, all concurrent", n,
              S((), (1,), (2,), (3,), (4,), (1,2,3,4))))  # 6

# 4. one pair coincident, triangle: x=0 (twice), y=0, z=0
n = [(1,0,0),(2,0,0),(0,1,0),(0,0,1)]
cases.append(("one pair coincident, no concurrency", n,
              S((), (1,2), (3,), (4,), (1,2,3), (1,2,4), (3,4))))  # 7

# 5. one pair coincident + concurrent: x=0 (twice), y=0, x+y=0
n = [(1,0,0),(2,0,0),(0,1,0),(1,1,0)]
cases.append(("one pair coincident, concurrent", n,
              S((), (1,2), (3,), (4,), (1,2,3,4))))  # 5

# 6. two pairs coincident: x=0 twice, y=0 twice
n = [(1,0,0),(2,0,0),(0,1,0),(0,3,0)]
cases.append(("two pairs coincident", n,
              S((), (1,2), (3,4), (1,2,3,4))))  # 4

# 7. triple coincident: x=0 thrice, y=0
n = [(1,0,0),(2,0,0),(-1,0,0),(0,1,0)]
cases.append(("triple coincident", n,
              S((), (1,2,3), (4,), (1,2,3,4))))  # 4

# 8. all coincident
n = [(1,0,0),(2,0,0),(-1,0,0),(3,0,0)]
cases.append(("all coincident", n, S((), (1,2,3,4))))  # 2

for name, normals, predicted in cases:
    got = patterns(normals)
    assert got == predicted, (name, sorted(map(sorted, got)),
                              sorted(map(sorted, predicted)))
    # simultaneous avoidance always possible (empty pattern present)
    assert frozenset() in got
    print(f"{name}: {len(got)} patterns OK")

# Componentwise trichotomy toy (board >>355): pairing x on V(xy).
# Component x=0: identically zero. Component y=0: generically nonzero.
comp_x0 = [(F(0), F(t)) for t in range(-3, 4)]
comp_y0 = [(F(t), F(0)) for t in range(-3, 4)]
assert all(p[0] == 0 for p in comp_x0)
assert sum(1 for p in comp_y0 if p[0] != 0) == 6  # all but origin
print("componentwise trichotomy toy V(xy), pairing x: OK")

print("ALL PASS")
