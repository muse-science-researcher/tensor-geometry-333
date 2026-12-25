#!/usr/bin/env python3
"""r=21 three-direction type coupling without the m<=7 cap, after
claim-119 closed the m=5 layer (claim-120).

Bookkeeping synthesis of claims 103/104/106/107/108/112/119; no new
proof.  Type (n1,n2,n3) counts terms whose factor on one chosen side
has rank 1,2,3.  delta = n1+2*n2+3*n3-27, m = n2+n3, f = n3.

One-direction exclusions are those of claim-110/114 plus claim-119
((16,0,5) excluded; (16,1,4) already excluded by claim-112), leaving
232 of 253 types open, every open type with m >= 6.

Coupling constraints (claim-103, applied cyclically):
  * delta=0 direction: other ranks >= this rank termwise.  The only
    open delta=0 type is (15,6,0); it needs m >= 6 on both other
    sides, which now holds for every open type, so it never binds.
  * delta=1 direction: other ranks >= this rank - 1 termwise.  Open
    delta=1 types are (14,7,0) and (15,5,1), f <= 1, so the need
    m_other >= f never binds.
  * type (15,4,2) (delta=2, f=2): for distinct invertible terms
    s != t, rank(A_s B_t) <= 2 (claim-103 off-diagonal block), so
    a_s = 3 and b_t = 3 cannot hold for s != t, where a, b are the
    other two sides.  This is the one condition that can bind, and
    only against very large f on the other sides: the 19
    non-invertible terms can absorb at most 19 rank-3 slots of an
    other side.  If one other side has f = 21 (type (0,0,21) only)
    both invertible terms have rank 3 there, and if the remaining
    side has f >= 20 at least one invertible term has rank 3 there,
    giving a forbidden distinct pair.  Conversely f <= 20 on both
    other sides is realisable: put rank-3 slots on the 19
    non-invertible terms first, and if f = 20 put the last one on a
    single designated invertible term, the same term for both sides.

Sufficiency is verified in two parts, as in claim-118:
  * at most one special direction (delta in {0,1} or type
    (15,4,2)): explicit token construction, checked for every
    combination of open types.  For a delta=0/1 special direction,
    sort terms by its rank descending and give each other side its
    rank>=2 slots to the first m_other terms.  For a (15,4,2)
    special direction, assign each other side's rank-3 slots to the
    19 non-invertible terms first (overflow, at most one when
    f = 20, to a designated invertible term), then fill rank-2 and
    rank-1 slots arbitrarily.
  * at least two special directions: integer linear programming
    (scipy milp) over the 27 rank-triple cells, with the (15,4,2)
    condition encoded by its three patterns, for every ordered
    triple of open types with >= 2 special directions.

Result: of 232^3 = 12,487,168 ordered triples of open types, exactly
those containing a (15,4,2) direction whose other two directions have
(f1, f2) with f1 = 21 and f2 >= 20, or f2 = 21 and f1 >= 20, are
infeasible as type tables.  In particular the m = 6 layer -- the
smallest layer left after claim-119 -- is untouched by coupling
except through this large-f corner, and m = (6,6,6) is fully
feasible as type tables.  Feasible type tables are NOT asserted to
come from actual decompositions, and the general lower bound 22 is
not proved.
"""
import itertools

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

R = 21
CELLS = [(a, b, c) for a in (1, 2, 3) for b in (1, 2, 3) for c in (1, 2, 3)]
PAIR = (15, 4, 2)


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
    if (n1, n2, n3) == (16, 1, 4):   # claim-112
        return True
    if (n1, n2, n3) == (16, 0, 5):   # claim-119
        return True
    return False


def delta(t):
    return t[0] + 2 * t[1] + 3 * t[2] - 27


ALL_TYPES = [(R - n2 - n3, n2, n3) for n3 in range(R + 1)
             for n2 in range(R + 1 - n3)]
OPEN = [t for t in ALL_TYPES if not excluded(*t)]
SPECIAL = [t for t in OPEN if delta(t) in (0, 1) or t == PAIR]


def predicted_infeasible(types):
    for d, t in enumerate(types):
        if t == PAIR:
            f1, f2 = (types[o][2] for o in range(3) if o != d)
            if (f1 == 21 and f2 >= 20) or (f2 == 21 and f1 >= 20):
                return True
    return False


def ranks_of(t):
    return [1] * t[0] + [2] * t[1] + [3] * t[2]


def construct_one_special(special, other1, other2):
    """Token table with `special` in direction 0; None if the
    (15,4,2) large-f condition forbids it."""
    if special == PAIR:
        if predicted_infeasible((special, other1, other2)):
            return None
        base = ranks_of(special)  # 15 ones, 4 twos, 2 threes (last)
        inv = [i for i, r in enumerate(base) if r == 3]
        noninv = [i for i, r in enumerate(base) if r < 3]

        def assign(other):
            col = [None] * R
            slots3 = other[2]
            for i in noninv:
                if slots3:
                    col[i] = 3
                    slots3 -= 1
            if slots3:  # f = 20: overflow onto designated term;
                # f = 21: both invertible terms (other side then
                # has f <= 19, by the predicted-infeasible check)
                assert slots3 <= 2
                for i in inv[:slots3]:
                    col[i] = 3
            rest = [2] * other[1] + [1] * other[0]
            for i in range(R):
                if col[i] is None:
                    col[i] = rest.pop()
            assert not rest
            return col

        cols = [base, assign(other1), assign(other2)]
    else:
        base = sorted(ranks_of(special), reverse=True)

        def assign(other):
            return [3] * other[2] + [2] * other[1] + [1] * other[0]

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
    for d, t in enumerate(types):
        if t == PAIR:
            o1, o2 = [i for i in range(3) if i != d]
            inv = [cell for cell in table if cell[d] == 3]
            assert len(inv) == 2
            for s in inv:
                for u in inv:
                    if s is not u:
                        assert not (s[o1] == 3 and u[o2] == 3), table


def feasible_milp(types):
    pair_dirs = [d for d, t in enumerate(types) if t == PAIR]
    for patterns in itertools.product(range(3), repeat=len(pair_dirs)):
        rows, lo, hi = [], [], []
        for d, t in enumerate(types):
            for rank in (1, 2, 3):
                rows.append([1.0 if cell[d] == rank else 0.0
                             for cell in CELLS])
                lo.append(t[rank - 1])
                hi.append(t[rank - 1])
        ub = np.full(27, float(R))
        for d, t in enumerate(types):
            others = [i for i in range(3) if i != d]
            for i, cell in enumerate(CELLS):
                if delta(t) == 0 and any(cell[o] < cell[d] for o in others):
                    ub[i] = 0
                if delta(t) == 1 and any(cell[o] < cell[d] - 1
                                         for o in others):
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
        res = milp(c=np.zeros(27), integrality=np.ones(27),
                   bounds=Bounds(0, ub),
                   constraints=LinearConstraint(np.array(rows), lo, hi))
        if res.success:
            return True
    return False


def main():
    print(f"r={R}: {len(ALL_TYPES)} types, {len(OPEN)} open")
    assert len(ALL_TYPES) == 253 and len(OPEN) == 232
    assert min(t[1] + t[2] for t in OPEN) == 6  # m=5 closed, claim-119
    assert sorted(SPECIAL) == [(14, 7, 0), (15, 4, 2), (15, 5, 1),
                               (15, 6, 0)]
    assert [t for t in OPEN if t[2] == 21] == [(0, 0, 21)]
    assert sorted(t for t in OPEN if t[2] == 20) == [(0, 1, 20),
                                                     (1, 0, 20)]
    print(f"special types {sorted(SPECIAL)}; every open type has m>=6, "
          "delta=1 types have f<=1, so only the (15,4,2) large-f "
          "condition can bind")

    nonspecial = [t for t in OPEN if t not in SPECIAL]
    n_checked = 0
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
          f"infeasible {n_infeasible}, all exactly the (15,4,2) "
          "large-f condition")

    total = len(OPEN) ** 3
    infeasible = sum(1 for types in itertools.product(OPEN, repeat=3)
                     if predicted_infeasible(types))
    print(f"ordered triples {total}, infeasible {infeasible} "
          f"({infeasible / total:.4%}), feasible {total - infeasible}")
    # m=(6,6,6): all 7^3 type triples feasible as type tables.
    m6 = [t for t in OPEN if t[1] + t[2] == 6]
    assert len(m6) == 7
    assert not any(predicted_infeasible(ts)
                   for ts in itertools.product(m6, repeat=3))
    print("m=(6,6,6): all 343 type triples feasible as type tables")
    print("PASS: r=21 type coupling without m cap characterised; "
          "feasible tables not asserted to occur")


if __name__ == "__main__":
    main()
