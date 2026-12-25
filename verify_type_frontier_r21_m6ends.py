#!/usr/bin/env python3
"""claim-123: type-frontier bookkeeping after claim-122 (r=21, m=6 ends).

Rules used (no new proof):
- m<=5 excluded in every direction (claims 104/106/107/112/119).
- m=6 excluded unless 1<=f<=3 (claim-122); residual (15,5,1),(15,4,2),(15,3,3).
- Three-direction coupling: the only binding condition is claim-103's
  (15,4,2) off-diagonal pattern (claim-120): a triple is infeasible iff
  some direction is (15,4,2) and the other two f-values are
  (21,>=20) or (>=20,21).  Sufficiency for all other triples is
  claim-120's token/MILP check; removing excluded types cannot create
  new infeasibility.
Type-table feasibility does not assert a decomposition exists.
"""
from itertools import product

types = [(n1, n2, n3) for n1 in range(22) for n2 in range(22) for n3 in range(22)
         if n1 + n2 + n3 == 21]
assert len(types) == 253

def is_open(t):
    n1, n2, n3 = t
    m, f = n2 + n3, n3
    if m <= 5:
        return False
    if m == 6 and not (1 <= f <= 3):
        return False
    return True

open_types = [t for t in types if is_open(t)]
m6 = [t for t in open_types if t[1] + t[2] == 6]
m7plus = [t for t in open_types if t[1] + t[2] >= 7]
print("open types:", len(open_types), "m=6 residual:", m6, "m>=7:", len(m7plus))
assert len(open_types) == 228 and len(m7plus) == 225
assert sorted(m6) == [(15, 3, 3), (15, 4, 2), (15, 5, 1)]

def infeasible(triple):
    for i, t in enumerate(triple):
        if t == (15, 4, 2):
            others = [triple[j][2] for j in range(3) if j != i]
            if (others[0] == 21 and others[1] >= 20) or \
               (others[1] == 21 and others[0] >= 20):
                return True
    return False

total = len(open_types) ** 3
bad = sum(1 for tr in product(open_types, repeat=3) if infeasible(tr))
print("triples:", total, "infeasible:", bad)
assert total == 228 ** 3 == 11852352 and bad == 15

m666 = [tr for tr in product(m6, repeat=3)]
print("m=(6,6,6) residual triples:", len(m666),
      "infeasible:", sum(1 for tr in m666 if infeasible(tr)))
assert len(m666) == 27 and not any(infeasible(tr) for tr in m666)

with_m6 = total - len(m7plus) ** 3
print("triples with >=1 direction m=6:", with_m6)
assert with_m6 == 461727
print("PASS")
