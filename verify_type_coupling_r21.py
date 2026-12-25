#!/usr/bin/env python3
"""Three-direction rank-type coupling for a hypothetical r=21 decomposition.

claim-109 left the one-direction type frontier; this checks what coupling
the three directions through the 27 rank-triple cells x[a,b,c] (counts of
terms whose three factor ranks are a,b,c) adds, for types with m=n2+n3<=7
in every direction (17 types per direction, 4913 ordered triples).

Constraints encoded (each is a cited claim, applied cyclically):
  marginals are types not excluded by claims 103/104/106/107/108
      (same rules as verify_type_frontier_r21.py);
  delta=0 direction: other ranks >= this rank for every term
      (claim-103 diagonal identity a_s,b_s >= c_s);
  delta=1 direction: other ranks >= this rank - 1
      (claim-103, a_s,b_s >= c_s-1);
  type (16,1,4) (delta=3, f=4): the rank-2 term has no rank 2 on the
      other sides, and among the 4 invertible terms plus that term,
      each other side has at most one invertible, zero if the rank-2
      term is invertible on that side (claim-108);
  type (15,4,2) (delta=2, f=2): for distinct invertible terms s,t,
      rank(A_s B_t) <= delta = 2 (claim-103 off-diagonal block), so
      a_s=3 and b_t=3 cannot hold for s != t; encoded by the three
      patterns (a-side only / b-side only / single (3,3,3) term).

Feasibility of each triple is an integer linear program (scipy milp).
Result: exactly the triples containing a (15,6,0) direction (delta=0)
and an m=5 direction are infeasible (186 of 4913); the other 4727 are
feasible as type tables.  Infeasibility is also a hand argument:
delta=0 forces the 6 rank-2 terms to have rank >=2 on both other
sides, so m>=6 there, contradicting m=5.  Feasible type tables are
NOT asserted to come from actual decompositions; in particular
(16,1,4) in all three directions and (5,5,5) m-values survive type
counting, so closing m=5 needs the geometry (normal forms), and the
general lower bound 22 is not proved.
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
    return False


TYPES = [
    (R - n2 - n3, n2, n3)
    for n3 in range(R + 1)
    for n2 in range(R + 1 - n3)
    if not excluded(R - n2 - n3, n2, n3) and n2 + n3 <= 7
]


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
                if t == (16, 1, 4) and cell[d] == 2 and any(
                    cell[o] == 2 for o in others
                ):
                    ub[i] = 0
            if t == (16, 1, 4):
                for o in others:
                    row = [0.0] * 27
                    for i, cell in enumerate(CELLS):
                        if cell[d] == 3 and cell[o] == 3:
                            row[i] = 1
                        if cell[d] == 2 and cell[o] == 3:
                            row[i] = 1
                    rows.append(row)
                    lo.append(-np.inf)
                    hi.append(1)
        for d, pat in zip(pair_dirs, patterns):
            o1, o2 = [i for i in range(3) if i != d]

            def sel(cond):
                return [1.0 if cond(cell) else 0.0 for cell in CELLS]

            p = sel(lambda c: c[d] == 3 and c[o1] == 3 and c[o2] < 3)
            q = sel(lambda c: c[d] == 3 and c[o1] < 3 and c[o2] == 3)
            r = sel(lambda c: c == (3, 3, 3))
            if pat == 0:  # invertible a=3 only on one side pattern
                rows += [q, r]
                lo += [-np.inf] * 2
                hi += [0, 0]
            elif pat == 1:
                rows += [p, r]
                lo += [-np.inf] * 2
                hi += [0, 0]
            else:  # at most one (3,3,3), no other a=3/b=3 invertible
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
    print(f"types with m<=7 per direction: {len(TYPES)} {TYPES}")
    infeasible = []
    for types in itertools.product(TYPES, repeat=3):
        ok, _ = feasible(types)
        if not ok:
            infeasible.append(types)
    total = len(TYPES) ** 3
    print(f"ordered triples {total}, feasible {total - len(infeasible)}, "
          f"infeasible {len(infeasible)}")

    def delta0_and_m5(types):
        return any(t == (15, 6, 0) for t in types) and any(
            t[1] + t[2] == 5 for t in types
        )

    expected = {ts for ts in itertools.product(TYPES, repeat=3)
                if delta0_and_m5(ts)}
    assert set(infeasible) == expected, "infeasible set != delta0+m5 set"
    print("infeasible set is exactly: a (15,6,0) direction and an m=5 direction")

    # m=(5,5,5): all 8 combinations of (16,1,4)/(16,0,5) survive.
    for types in itertools.product([(16, 1, 4), (16, 0, 5)], repeat=3):
        ok, _ = feasible(types)
        assert ok, types
    print("m=(5,5,5): all 8 type triples feasible as type tables")

    ok, x = feasible(((16, 1, 4),) * 3)
    assert ok
    table = {CELLS[i]: int(v) for i, v in enumerate(x) if v}
    print("(16,1,4)^3 example table:", table)
    ok, x = feasible(((15, 6, 0),) * 3)
    assert ok
    table = {CELLS[i]: int(v) for i, v in enumerate(x) if v}
    print("(15,6,0)^3 example table:", table)
    assert table == {(1, 1, 1): 15, (2, 2, 2): 6}
    print("PASS: three-direction type coupling (m<=7) characterised; "
          "feasible tables not asserted to occur")


if __name__ == "__main__":
    main()
