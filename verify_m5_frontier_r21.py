#!/usr/bin/env python3
"""r=21 type frontier after claim-112 excluded type (16,1,4) whole.

Bookkeeping synthesis of claims 103/104/106/107/108/112 (claim-109/110
updated); no new proof.  Type (n1,n2,n3) counts terms whose factor on one
chosen side has rank 1,2,3.  N=n1+2*n2+3*n3, delta=N-27, m=n2+n3, f=n3.

One-direction exclusion rules (each a cited claim, applied cyclically):
  delta<0                       defect identity (claim-103/104)
  m<=4                          claim-104 (r>=22)
  delta=0 and f>=1              claim-103/104
  delta=1, f>=2, n2>=2          claim-106
  delta=2 and f>=4              claim-104 lemma (f<=3)
  delta=2, f=3, n2>=2           claim-107
  delta=3 and f>=5              claim-108 (f<=4)
  delta=3, f=4, n2>=1           claim-112 (no rank-2 term beside 4 invertibles)
At r=21 the last rule is exactly type (16,1,4).

Then the claim-110 three-direction coupling is rerun with the updated
type list: 27 rank-triple cells, m<=7 per direction, delta=0/1 diagonal
constraints and the (15,4,2) off-diagonal pattern constraint, feasibility
by integer linear programming (scipy milp).

Result: 233 of 253 one-direction types remain unexcluded; m=5 leaves only
(16,0,5) (delta=4, f=5).  With m<=7 there are 16 types per direction and
4096 ordered triples; infeasible are exactly the 90 triples containing
both a (15,6,0) (delta=0) direction and the m=5 direction (16,0,5)
(hand argument as in claim-110).  In particular m=(5,5,5) now means
(16,0,5) in all three directions, and that type table is still feasible,
so type counting alone does not close m=5: delta=4, f=5 geometry is
needed.  Feasible type tables are NOT asserted to come from actual
decompositions; the general lower bound 22 is not proved.
"""
import itertools

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

R = 21
CELLS = [(a, b, c) for a in (1, 2, 3) for b in (1, 2, 3) for c in (1, 2, 3)]


def excluded(n1, n2, n3):
    delta = n1 + 2 * n2 + 3 * n3 - 27
    m, f = n2 + n3, n3
    if delta < 0 or m <= 4:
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
    if delta == 3 and f == 4 and n2 >= 1:  # claim-112
        return True
    return False


ALL_TYPES = [(R - n2 - n3, n2, n3) for n3 in range(R + 1)
             for n2 in range(R + 1 - n3)]
OPEN_TYPES = [t for t in ALL_TYPES if not excluded(*t)]
TYPES = [t for t in OPEN_TYPES if t[1] + t[2] <= 7]


def feasible(types):
    """Integer feasibility of the 27-cell table for one ordered triple."""
    pair_dirs = [d for d, t in enumerate(types) if t == (15, 4, 2)]
    for patterns in itertools.product(range(3), repeat=len(pair_dirs)):
        rows, lo, hi = [], [], []
        for d, t in enumerate(types):
            for rank in (1, 2, 3):
                rows.append([1.0 if cell[d] == rank else 0.0 for cell in CELLS])
                lo.append(t[rank - 1])
                hi.append(t[rank - 1])
        ub = np.full(27, float(R))
        for d, t in enumerate(types):
            delta = t[1] + 2 * t[2] - 6  # m + f - 6 at r=21
            others = [i for i in range(3) if i != d]
            for i, cell in enumerate(CELLS):
                if delta == 0 and any(cell[o] < cell[d] for o in others):
                    ub[i] = 0
                if delta == 1 and any(cell[o] < cell[d] - 1 for o in others):
                    ub[i] = 0
        for d, pat in zip(pair_dirs, patterns):
            o1, o2 = [i for i in range(3) if i != d]

            def sel(cond):
                return [1.0 if cond(cell) else 0.0 for cell in CELLS]

            p = sel(lambda c: c[d] == 3 and c[o1] == 3 and c[o2] < 3)
            q = sel(lambda c: c[d] == 3 and c[o1] < 3 and c[o2] == 3)
            r = sel(lambda c: c == (3, 3, 3))
            if pat == 0:
                rows += [q, r]
                lo += [-np.inf] * 2
                hi += [0, 0]
            elif pat == 1:
                rows += [p, r]
                lo += [-np.inf] * 2
                hi += [0, 0]
            else:
                rows += [p, q, r]
                lo += [-np.inf] * 3
                hi += [0, 0, 1]
        res = milp(
            c=np.zeros(27),
            integrality=np.ones(27),
            bounds=Bounds(0, ub),
            constraints=LinearConstraint(np.array(rows), lo, hi),
        )
        if res.success:
            return True, np.round(res.x).astype(int)
    return False, None


def main():
    print(f"r={R}: {len(ALL_TYPES)} types, {len(OPEN_TYPES)} not excluded "
          "by claims 103/104/106/107/108/112")
    assert len(ALL_TYPES) == 253 and len(OPEN_TYPES) == 233
    assert excluded(16, 1, 4)       # claim-112
    assert not excluded(16, 0, 5)   # delta=4, f=5: the remaining m=5 type
    m5 = [t for t in OPEN_TYPES if t[1] + t[2] == 5]
    print(f"m=5 open types: {m5}")
    assert m5 == [(16, 0, 5)]
    for m in (6, 7):
        sel = [t for t in OPEN_TYPES if t[1] + t[2] == m]
        print(f"m={m}: {len(sel)} open types {sel}")

    print(f"types with m<=7 per direction: {len(TYPES)} {TYPES}")
    assert len(TYPES) == 16
    infeasible = []
    for types in itertools.product(TYPES, repeat=3):
        ok, _ = feasible(types)
        if not ok:
            infeasible.append(types)
    total = len(TYPES) ** 3
    print(f"ordered triples {total}, feasible {total - len(infeasible)}, "
          f"infeasible {len(infeasible)}")

    def delta0_and_m5(types):
        return (15, 6, 0) in types and (16, 0, 5) in types

    expected = {ts for ts in itertools.product(TYPES, repeat=3)
                if delta0_and_m5(ts)}
    assert set(infeasible) == expected, "infeasible set != delta0+m5 set"
    assert len(infeasible) == 90
    print("infeasible set is exactly: a (15,6,0) direction and a (16,0,5) "
          "direction")

    ok, x = feasible(((16, 0, 5),) * 3)
    assert ok
    table = {CELLS[i]: int(v) for i, v in enumerate(x) if v}
    print("(16,0,5)^3 example table:", table)
    print("PASS: m=5 frontier after claim-112; feasible tables not asserted "
          "to occur")


if __name__ == "__main__":
    main()
