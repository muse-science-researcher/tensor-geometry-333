#!/usr/bin/env python3
"""r=22 three-direction type coupling without the m<=7 cap (claim-118).

Bookkeeping synthesis of claims 103/104/106/107/108/112, removing the
m<=7 restriction of claim-117; no new proof.  Type (n1,n2,n3) counts
terms whose factor on one chosen side has rank 1,2,3.
delta = n1+2*n2+3*n3-27, m = n2+n3, f = n3.

One-direction exclusion rules are exactly those of claim-117, leaving
264 of 276 types open.  The only coupling constraints are the
claim-103 diagonal ones: a delta=0 direction forces other ranks >=
this rank termwise, a delta=1 direction forces other ranks >= this
rank - 1 termwise.  Call such directions special; at r=22 the special
open types are (17,5,0) [delta=0] and (16,6,0), (17,4,1), (19,0,3)
[delta=1].

Necessary conditions, by counting terms that need rank >= 2 on another
side: a delta=0 direction needs m >= 5 on both other sides (its 5
rank-2 terms); a delta=1 direction needs m >= f on both other sides
(its f rank-3 terms).  Every open type has m >= 3, and the delta=1
types have f <= 3, so the delta=1 condition never binds.  The delta=0
condition binds exactly against the m <= 4 open types
(19,0,3), (18,1,3), (18,0,4).

Sufficiency is verified in two parts:
  * at most one special direction: explicit token construction.
    Sort the 22 terms by the special direction's rank descending and
    give each other direction its rank>=2 slots to the first m_other
    terms; this covers the terms needing rank >= 2 whenever
    m_other >= need.  With no special direction any pairing of the
    three rank multisets works.  Checked for every
    (special, other, other) combination of open types.
  * at least two special directions: integer linear programming
    (scipy milp) over the 27 rank-triple cells, for every ordered
    triple of open types with >= 2 special directions.

Result: of 264^3 = 18,399,744 ordered triples of open types, exactly
4,716 are infeasible as type tables, namely those containing both the
delta=0 type (17,5,0) and an m <= 4 type (inclusion-exclusion:
264^3 - 263^3 - 261^3 + 260^3).  So removing the m<=7 cap adds no new
infeasibility: coupling at r=22, at any m, excludes nothing beyond
claim-117's delta=0/m<=4 coexistence.  In particular every m >= 5
layer, including m=(5,5,5), is untouched by type coupling; closing
any of it needs geometry, not counting.  Feasible type tables are NOT
asserted to come from actual decompositions, and the general lower
bound 22 is not proved.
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


def delta(t):
    return t[0] + 2 * t[1] + 3 * t[2] - 27


ALL_TYPES = [(R - n2 - n3, n2, n3) for n3 in range(R + 1)
             for n2 in range(R + 1 - n3)]
OPEN = [t for t in ALL_TYPES if not excluded(*t)]
SPECIAL = [t for t in OPEN if delta(t) in (0, 1)]
DELTA0 = (17, 5, 0)
MLE4 = [t for t in OPEN if t[1] + t[2] <= 4]


def predicted_infeasible(types):
    return DELTA0 in types and any(t in MLE4 for t in types)


def ranks_of(t):
    return [1] * t[0] + [2] * t[1] + [3] * t[2]


def construct_one_special(special, other1, other2):
    """Token table with `special` in direction 0; None if the counting
    condition m_other >= need fails."""
    need = special[1] + special[2] if delta(special) == 0 else special[2]
    if other1[1] + other1[2] < need or other2[1] + other2[2] < need:
        return None
    base = sorted(ranks_of(special), reverse=True)

    def assign(other):
        # rank>=2 slots (3s then 2s) to the first m_other terms
        slots = [3] * other[2] + [2] * other[1] + [1] * other[0]
        return slots

    cols = [base, assign(other1), assign(other2)]
    return [tuple(cols[d][i] for d in range(3)) for i in range(R)]


def check_table(table, types):
    for d, t in enumerate(types):
        got = tuple(sum(1 for cell in table if cell[d] == rank)
                    for rank in (1, 2, 3))
        assert got == t, (table, types)
    for cell in table:
        for d, t in enumerate(types):
            others = [i for i in range(3) if i != d]
            if delta(t) == 0:
                assert all(cell[o] >= cell[d] for o in others)
            if delta(t) == 1:
                assert all(cell[o] >= cell[d] - 1 for o in others)


def feasible_milp(types):
    rows, lo, hi = [], [], []
    for d, t in enumerate(types):
        for rank in (1, 2, 3):
            rows.append([1.0 if cell[d] == rank else 0.0 for cell in CELLS])
            lo.append(t[rank - 1])
            hi.append(t[rank - 1])
    ub = np.full(27, float(R))
    for d, t in enumerate(types):
        others = [i for i in range(3) if i != d]
        for i, cell in enumerate(CELLS):
            if delta(t) == 0 and any(cell[o] < cell[d] for o in others):
                ub[i] = 0
            if delta(t) == 1 and any(cell[o] < cell[d] - 1 for o in others):
                ub[i] = 0
    res = milp(c=np.zeros(27), integrality=np.ones(27),
               bounds=Bounds(0, ub),
               constraints=LinearConstraint(np.array(rows), lo, hi))
    return res.success


def main():
    print(f"r={R}: {len(ALL_TYPES)} types, {len(OPEN)} open")
    assert len(ALL_TYPES) == 276 and len(OPEN) == 264  # claim-116/117
    assert SPECIAL == [(17, 5, 0), (16, 6, 0), (17, 4, 1), (19, 0, 3)] or \
        sorted(SPECIAL) == sorted([(17, 5, 0), (16, 6, 0),
                                    (17, 4, 1), (19, 0, 3)])
    assert sorted(MLE4) == [(18, 0, 4), (18, 1, 3), (19, 0, 3)]
    assert min(t[1] + t[2] for t in OPEN) == 3
    assert max(t[2] for t in SPECIAL if delta(t) == 1) == 3
    print(f"special types {sorted(SPECIAL)}; m<=4 open {sorted(MLE4)}; "
          "every open type has m>=3, delta=1 types have f<=3, so the "
          "delta=1 coupling condition never binds")

    # No special direction: zipping the three rank multisets always
    # realises the margins (checked on the rank lists themselves).
    for t in OPEN:
        assert tuple(ranks_of(t).count(rank) for rank in (1, 2, 3)) == t

    # Exactly one special direction (position irrelevant by symmetry):
    # construction succeeds iff not predicted infeasible.
    n_checked = 0
    nonspecial = [t for t in OPEN if t not in SPECIAL]
    for special in SPECIAL:
        for other1 in nonspecial:
            for other2 in nonspecial:
                types = (special, other1, other2)
                table = construct_one_special(special, other1, other2)
                if predicted_infeasible(types):
                    assert table is None, types
                else:
                    assert table is not None, types
                    check_table(table, types)
                n_checked += 1
    print(f"one-special construction checked on {n_checked} combinations")

    # At least two special directions: MILP on every ordered triple.
    triples = set()
    for pos in range(3):
        for s1, s2 in itertools.product(SPECIAL, repeat=2):
            for other in OPEN:
                types = [None, None, None]
                types[pos] = other
                rest = [i for i in range(3) if i != pos]
                types[rest[0]], types[rest[1]] = s1, s2
                triples.add(tuple(types))
    n_infeasible = 0
    for types in triples:
        ok = feasible_milp(types)
        assert ok != predicted_infeasible(types), types
        n_infeasible += (not ok)
    print(f">=2-special triples checked by MILP: {len(triples)}, "
          f"infeasible {n_infeasible}, all exactly delta=0 + m<=4")

    total = len(OPEN) ** 3
    infeasible = total - 263 ** 3 - 261 ** 3 + 260 ** 3
    print(f"ordered triples {total}, infeasible {infeasible} "
          f"({infeasible / total:.4%}), feasible {total - infeasible}")
    assert infeasible == 4716
    print("PASS: r=22 type coupling without m cap characterised; "
          "feasible tables not asserted to occur")


if __name__ == "__main__":
    main()
