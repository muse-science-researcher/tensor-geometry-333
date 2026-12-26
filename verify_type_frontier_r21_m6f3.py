#!/usr/bin/env python3
"""claim-126: type-frontier bookkeeping after claims 124/125 (r=21).

Rules used (no new proof):
- m<=5 excluded (claims 104/106/107/112/119); m=6 forces 1<=f<=3
  (claim-122); f=3 excluded (claim-124). Residual m=6: (15,5,1),
  (15,4,2) -- the latter only partially excluded (claim-125).
- Coupling: only binding condition is claim-103's (15,4,2)
  off-diagonal pattern (claim-120). Removing (15,3,3) cannot create
  infeasibility; (15,4,2) survives, so the 15 large-f-corner triples
  remain. Claim-125's same-kernel pair lies among the four rank-2
  terms of the (15,4,2) direction (invertible terms have zero kernel);
  it imposes no condition on the other directions' types by itself,
  so it does not enlarge the infeasible set at type level.
Type-table feasibility does not assert a decomposition exists.
"""
from itertools import product

types = [(n1, n2, n3) for n1 in range(22) for n2 in range(22)
         for n3 in range(22) if n1 + n2 + n3 == 21]
assert len(types) == 253

def is_open(t):
    n1, n2, n3 = t
    m, f = n2 + n3, n3
    if m <= 5:
        return False
    if m == 6 and f not in (1, 2):
        return False
    return True

open_types = [t for t in types if is_open(t)]
m6 = [t for t in open_types if t[1] + t[2] == 6]
m7plus = [t for t in open_types if t[1] + t[2] >= 7]
print("open types:", len(open_types), "m=6 residual:", sorted(m6),
      "m>=7:", len(m7plus))
assert len(open_types) == 227 and len(m7plus) == 225
assert sorted(m6) == [(15, 4, 2), (15, 5, 1)]

def infeasible(triple):
    for i, t in enumerate(triple):
        if t == (15, 4, 2):
            others = [triple[j][2] for j in range(3) if j != i]
            if (others[0] == 21 and others[1] >= 20) or \
               (others[1] == 21 and others[0] >= 20):
                return True
    return False

total = len(open_types) ** 3
bad = [tr for tr in product(open_types, repeat=3) if infeasible(tr)]
print("triples:", total, "infeasible:", len(bad))
assert total == 227 ** 3 == 11697083 and len(bad) == 15
partners = sorted({t for tr in bad for t in tr if t != (15, 4, 2)})
print("large-f partners:", partners)
assert partners == [(0, 1, 20), (1, 0, 20), (0, 0, 21)] or \
       set(partners) == {(0, 0, 21), (0, 1, 20), (1, 0, 20)}

m666 = list(product(m6, repeat=3))
print("m=(6,6,6) residual triples:", len(m666),
      "infeasible:", sum(1 for tr in m666 if infeasible(tr)))
assert len(m666) == 8 and not any(infeasible(tr) for tr in m666)
print("PASS")
