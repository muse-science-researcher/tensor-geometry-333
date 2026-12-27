"""claim-145 checks: support counts 13/11, 14^2=196, delta=0/1 type
tables, and over F5 that a nonzero functional restricts to zero on a
plane iff the plane equals its kernel. Not a proof of the hand argument."""
from itertools import combinations

# support patterns of a relation c=(cp,cq,c5,c6), Hp,Hq != 0
idx = ["p", "q", "5", "6"]
supports = [set(s) for r in range(1, 5) for s in combinations(idx, r)]
assert len(supports) == 15
remain = [s for s in supports if s not in ({"p"}, {"q"})]
assert len(remain) == 13
def cls(s):
    k = len(s & {"5", "6"})
    return "ABC"[k] if not (k == 1 and s <= {"5", "6"} and len(s) == 1) else "B"
from collections import Counter
# (A) c5=c6=0; (B) exactly one of c5,c6 nonzero; (C) both nonzero
cnt = Counter("A" if not s & {"5", "6"} else "B" if len(s & {"5", "6"}) == 1 else "C"
              for s in remain)
assert cnt == {"A": 1, "B": 8, "C": 4}, cnt
# H5,H6 != 0 removes {5},{6}
remain11 = [s for s in remain if s not in ({"5"}, {"6"})]
cnt11 = Counter("A" if not s & {"5", "6"} else "B" if len(s & {"5", "6"}) == 1 else "C"
                for s in remain11)
assert len(remain11) == 11 and cnt11 == {"A": 1, "B": 6, "C": 4}, cnt11
assert (13 + 1) ** 2 == 196  # 13 patterns + (D), both sides

# r=22 types by defect delta = n2+2*n3-5
types = [(22 - n2 - n3, n2, n3) for n2 in range(23) for n3 in range(23)
         if n2 + n3 <= 22]
d0 = sorted(t for t in types if t[1] + 2 * t[2] - 5 == 0)
d1 = sorted(t for t in types if t[1] + 2 * t[2] - 5 == 1)
assert d0 == [(17, 5, 0), (18, 3, 1), (19, 1, 2)], d0
assert d1 == [(16, 6, 0), (17, 4, 1), (18, 2, 2), (19, 0, 3)], d1
table = [(t, t[1] + t[2], 2 * t[1] + 3 * t[2], t[0]) for t in d0]
assert table == [((17, 5, 0), 5, 10, 17), ((18, 3, 1), 4, 9, 18),
                 ((19, 1, 2), 3, 8, 19)], table

# over F5: nonzero functional f on F5^3 restricts to 0 on plane P
# iff P = ker f. Planes = kernels of nonzero functionals up to scale.
p = 5
vecs = [(a, b, c) for a in range(p) for b in range(p) for c in range(p)]
def dot(f, v): return sum(x * y for x, y in zip(f, v)) % p
planes = {}
for f in vecs:
    if f == (0, 0, 0): continue
    ker = frozenset(v for v in vecs if dot(f, v) == 0)
    planes.setdefault(ker, []).append(f)
assert len(planes) == 31  # (5^3-1)/(5-1)
for f in vecs:
    if f == (0, 0, 0): continue
    ker_f = frozenset(v for v in vecs if dot(f, v) == 0)
    for P in planes:
        vanishes = all(dot(f, v) == 0 for v in P)
        assert vanishes == (P == ker_f)
print("supports 13 (A1/B8/C4), H5H6!=0 -> 11 (A1/B6/C4), states 14^2=196")
print("delta=0:", d0, "delta=1:", d1)
print("local table (type,m,width,n1):", table)
print("F5 alignment: restriction vanishes iff plane = kernel, 31 planes")
print("PASS")
