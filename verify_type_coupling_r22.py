#!/usr/bin/env python3
"""r=22 three-direction type coupling (claim-117).

Bookkeeping synthesis of claims 103/104/106/107/108/112, the r=22
analogue of claims 110/114; no new proof.  Type (n1,n2,n3) counts terms
whose factor on one chosen side has rank 1,2,3.  delta=n1+2*n2+3*n3-27,
m=n2+n3, f=n3.

One-direction exclusion rules (each a cited claim, applied cyclically;
claim-104's m<=4 => r>=22 does not exclude anything at r=22):
  delta<0                       defect identity (claim-103/104)
  delta=0 and f>=1              claim-103/104
  delta=1, f>=2, n2>=2          claim-106
  delta=2 and f>=4              claim-104 lemma (f<=3)
  delta=2, f=3, n2>=2           claim-107
  delta=3 and f>=5              claim-108 (f<=4)
  delta=3, f=4, n2>=1           claim-112
Coupling: 27 rank-triple cells, m<=7 per direction (24 types), the
delta=0 diagonal constraint (other sides rank >= this side) and the
delta=1 constraint (other sides rank >= this side - 1), feasibility by
integer linear programming (scipy milp).  The (15,4,2) off-diagonal
pattern constraint of claim-110 is r=21-specific (delta=2 there; its
r=22 namesake (16,4,2) has delta=3) and is NOT applied.

Result: 264 of 276 one-direction types unexcluded (matches claim-116);
m=5 layer is all six types (17,5,0)..(17,0,5), m<=4 open types are
(19,0,3),(18,1,3),(18,0,4).  Of 24^3=13824 ordered triples, infeasible
are exactly the 396 containing both the delta=0 type (17,5,0) and an
m<=4 type: hand argument -- a delta=0 direction's 5 rank-2 terms have
rank >=2 on both other sides, forcing m>=5 in each other direction.
In particular every m=(5,5,5) triple (216) is feasible as a type table,
so coupling does not touch the r=22 m=5 layer either; a new rule there
must come from geometry, not counting.  Feasible type tables are NOT
asserted to come from actual decompositions.
"""
import itertools

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

R = 22
CELLS = [(a, b, c) for a in (1, 2, 3) for b in (1, 2, 3) for c in (1, 2, 3)]


def excluded(n1, n2, n3):
    delta = n1 + 2 * n2 + 3 * n3 - 27
    f = n3
    if delta < 0:
        return True
    if delta == 0 and f >= 1:
        return True
    if delta == 1 and f >= 2 and n2 >= 2:
        return True
    if delta == 2 and f >= 4:
        return True
    if delta == 2 and f == 3 and n2 >= 2:
        return True
    if delta == 3 and f >= 5:
        return True
    if delta == 3 and f == 4 and n2 >= 1:
        return True
    return False


ALL_TYPES = [(R - n2 - n3, n2, n3) for n3 in range(R + 1)
             for n2 in range(R + 1 - n3)]
OPEN_TYPES = [t for t in ALL_TYPES if not excluded(*t)]
TYPES = [t for t in OPEN_TYPES if t[1] + t[2] <= 7]


def feasible(types):
    rows, lo, hi = [], [], []
    for d, t in enumerate(types):
        for rank in (1, 2, 3):
            rows.append([1.0 if cell[d] == rank else 0.0 for cell in CELLS])
            lo.append(t[rank - 1])
            hi.append(t[rank - 1])
    ub = np.full(27, float(R))
    for d, t in enumerate(types):
        delta = t[1] + 2 * t[2] - 5  # m + f - 5 at r=22
        others = [i for i in range(3) if i != d]
        for i, cell in enumerate(CELLS):
            if delta == 0 and any(cell[o] < cell[d] for o in others):
                ub[i] = 0
            if delta == 1 and any(cell[o] < cell[d] - 1 for o in others):
                ub[i] = 0
    res = milp(c=np.zeros(27), integrality=np.ones(27),
               bounds=Bounds(0, ub),
               constraints=LinearConstraint(np.array(rows), lo, hi))
    return res.success


def main():
    print(f"r={R}: {len(ALL_TYPES)} types, {len(OPEN_TYPES)} not excluded "
          "by claims 103/104/106/107/108/112")
    assert len(ALL_TYPES) == 276 and len(OPEN_TYPES) == 264  # claim-116
    m5 = [t for t in OPEN_TYPES if t[1] + t[2] == 5]
    mle4 = [t for t in OPEN_TYPES if t[1] + t[2] <= 4]
    print(f"m=5 open types: {m5}")
    print(f"m<=4 open types: {mle4}")
    assert m5 == [(17, 5, 0), (17, 4, 1), (17, 3, 2),
                  (17, 2, 3), (17, 1, 4), (17, 0, 5)]
    assert sorted(mle4) == [(18, 0, 4), (18, 1, 3), (19, 0, 3)]
    assert len(TYPES) == 24
    infeasible = [ts for ts in itertools.product(TYPES, repeat=3)
                  if not feasible(ts)]
    total = len(TYPES) ** 3
    print(f"ordered triples {total}, feasible {total - len(infeasible)}, "
          f"infeasible {len(infeasible)}")
    expected = {ts for ts in itertools.product(TYPES, repeat=3)
                if (17, 5, 0) in ts and any(t in mle4 for t in ts)}
    assert set(infeasible) == expected
    assert len(infeasible) == 396
    print("infeasible set is exactly: a (17,5,0) (delta=0) direction "
          "and an m<=4 direction")
    assert all(feasible(ts) for ts in itertools.product(m5, repeat=3))
    print("all 216 m=(5,5,5) type tables feasible; coupling does not "
          "touch the r=22 m=5 layer")
    print("PASS: r=22 type coupling; feasible tables not asserted to occur")


if __name__ == "__main__":
    main()
