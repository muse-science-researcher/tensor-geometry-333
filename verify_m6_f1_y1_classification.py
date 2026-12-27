"""claim-146 checks: (15,5,1) y=1 branch. Arithmetic of the exact
rank formulas (u=9+R_B+k=12, v=9+k'), beta-support census against the
A-side d-group partitions (2+2+1 with independent d directions, and
the plane case), and over F5 that normals spanning a plane means the
planes share exactly the annihilator line. Not a proof of the hand
argument."""
from collections import Counter
from itertools import combinations

# Exact formulas (m6-ends (9), f=1, x=2, y=1, R_A=5, S_A=3, S_B=2):
# u = 13-9+5+R_B+k = 9+R_B+k = 12;  S_A+S_B+k' <= 2(x+y)-f = 5 with S_A+S_B=5, so k'=0.
sols = [(RB, k) for RB in range(4) for k in range(4)
        if 9 + RB + k == 12 and RB >= 2 and k <= min(1, 3 - RB)]
assert sols == [(2, 1), (3, 0)], sols
assert [kp for kp in range(4) if 5 + kp <= 5] == [0]

# A-side case 1: d-groups 2+2+1, three independent d directions.
# R_B = number of groups met by supp(beta) (beta scalar, same d in group).
groups = [{0, 1}, {2, 3}, {4}]
census = Counter()
for r in range(6):
    for supp in combinations(range(5), r):
        supp = set(supp)
        hit = sum(1 for g in groups if supp & g)
        census[(hit, len(supp))] += 1
# S_B=2 needs |supp|>=2; R_B>=2 needs hit>=2.
feasible = {key: v for key, v in census.items() if key[0] >= 2 and key[1] >= 2}
by_hit = Counter()
for (hit, s), v in feasible.items():
    by_hit[hit] += v
assert by_hit == {2: 15, 3: 9}, by_hit
# hit=2 (R_B=2,k=1): support sizes; hit=3 (R_B=3,k=0): support sizes.
assert {s: feasible[(2, s)] for s in range(6) if (2, s) in feasible} == \
    {2: 8, 3: 6, 4: 1}
assert {s: feasible[(3, s)] for s in range(6) if (3, s) in feasible} == \
    {3: 4, 4: 4, 5: 1}

# A-side case 2: d in a plane E, alpha-direction partition = d partition,
# each alpha direction at most twice (R_A=5). Partitions of 5, parts<=2:
parts = [p for p in [(2, 2, 1), (2, 1, 1, 1), (1, 1, 1, 1, 1)]
         if sum(p) == 5 and max(p) <= 2]
assert len(parts) == 3
# Here R_B<=2 (d spans at most the plane), so (R_B,k)=(2,1) is forced
# and beta-weighted d_i must span E: supp(beta) meets >=2 d directions.

# Over F5: normals n_i spanning a plane Pi in the dual iff the planes
# P_i=ker n_i all contain the line Pi^perp, and two distinct such
# planes meet in exactly that line.
p = 5
vecs = [(a, b, c) for a in range(p) for b in range(p) for c in range(p)]
def dot(f, v): return sum(x * y for x, y in zip(f, v)) % p
def span_dim(vs):
    basis = []
    for v in vs:
        w = list(v)
        for b in basis:
            piv = next(i for i in range(3) if b[i])
            if w[piv]:
                c = w[piv] * pow(b[piv], -1, p) % p
                w = [(w[i] - c * b[i]) % p for i in range(3)]
        if any(w):
            basis.append(tuple(w))
    return len(basis)
planes = {}
for f in vecs:
    if f == (0, 0, 0):
        continue
    ker = frozenset(v for v in vecs if dot(f, v) == 0)
    planes.setdefault(ker, f)
assert len(planes) == 31
checked = 0
for P, nP in planes.items():
    for Q, nQ in planes.items():
        if span_dim([nP, nQ]) == 2:
            inter = P & Q
            assert len(inter) == p  # a line: 5 vectors over F5
            assert all(dot(nP, v) == 0 and dot(nQ, v) == 0 for v in inter)
            checked += 1
assert checked == 31 * 30
print("(R_B,k) solutions:", sols, "k'=0")
print("A1 beta-support census by groups hit:", dict(by_hit),
      "hit2 sizes 8/6/1, hit3 sizes 4/4/1")
print("A2 alpha/d partitions:", parts, "-> (R_B,k)=(2,1) forced")
print("F5: distinct planes with normals in a plane meet in one line,", checked)
print("PASS")
